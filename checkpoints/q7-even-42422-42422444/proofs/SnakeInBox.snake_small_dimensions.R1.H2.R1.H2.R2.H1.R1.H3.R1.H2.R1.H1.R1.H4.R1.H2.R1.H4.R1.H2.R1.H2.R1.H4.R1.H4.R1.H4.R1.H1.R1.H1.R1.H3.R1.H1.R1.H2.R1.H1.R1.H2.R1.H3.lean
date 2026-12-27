import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 1564831) (lf 8486511165991677591580) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 125358957035610) (lf 4765294659) (lf 4765294659)) (node (lf 15369789605) (lf 7969876226739257507860) (lf 15369789605) (lf 15369789605))) (node (node (lf 352267) (lf 1035922481624170540) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 109963243077704) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490512069) (lf 104462731952136) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574827) (lf 7969849211738563002400) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 16644866183) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 1117015865104793654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 6272568599774962565128) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 118760409858116) (lf 2105581) (lf 2105581))) (node (node (lf 119307280507017) (lf 8633977029991542095896) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161174) (lf 1035953271506518080) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622493385) (lf 7453160222693544607756) (lf 123709622493385) (lf 123709622493385)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3342703) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 136351522848812) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 1144042962440667242) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870067985174806694) (lf 6494019608349008805910) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 918834388870463542) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 131953475846230) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 114359276273686) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 118758262374436) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 99516071190675) (lf 7379472332187444281368) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 1116998273186922554) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 8781370829800298774536) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249067257) (lf 7969885257028256448574) (lf 17249067257) (lf 17249067257))) (node (node (lf 87421711769747) (lf 125354526818328) (lf 87421711769747) (lf 87421711769747)) (node (lf 102816283967642) (lf 1008922878186094664) (lf 102816283967642) (lf 102816283967642)) (node (lf 23220412490) (lf 93467883945996) (lf 23220412490) (lf 23220412490)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 8265060173910305767468) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8412634141899923931268) (lf 136354744451162) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1974473) (lf 7969876227838769135638) (lf 1974473) (lf 1974473))) (node (node (lf 1302667) (lf 136351925231674) (lf 1302667) (lf 1302667)) (node (lf 129204361732267) (lf 1144040761269928038) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 130853293113386) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194349) (lf 7969786166841337839658) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822122132367603810436) (lf 1035926880543096856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686381) (lf 1144039662160953402) (lf 16174686381) (lf 16174686381)) (node (lf 123709085524113) (lf 107761266884616) (lf 123709085524113) (lf 123709085524113)) (lf 3449251)) (node (node (lf 18143888236557) (lf 8855473066865280729112) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117047) (lf 136354744303688) (lf 140200686117047) (lf 140200686117047)) (node (lf 123159933730974) (lf 7969885229540465754124) (lf 123159933730974) (lf 123159933730974)) (lf 3195205))) (node (node (node (lf 1122439) (lf 1035911486239457304) (lf 1122439) (lf 1122439)) (node (lf 1315075282931302404) (lf 864791196093382710) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1035941177349128326) (lf 1144040764491153510) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458493610) (lf 114359544709146) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 119860995645530) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 8486367065097252634678) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 114362765934666) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 108863462883376) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 8855274908481676066840) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 99517816152213) (lf 125358554218560) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 7969885227341442498568) (lf 117112149942421) (lf 117112149942421)) (lf 3244303)) (node (node (lf 2214846491) (lf 8855301932278463594524) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 1026940575498846284) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 7010483405318030360596) (lf 141302345441489) (lf 141302345441489)) (lf 3539277)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 1080989265364385820) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 136354475966560) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 84672461881366) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 1144008872681259052) (lf 1400971) (lf 1400971)) (node (lf 10846928735012479320070) (lf 1080973873812209736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119311039013061) (lf 87970325725196) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324327) (lf 8781532972581023940640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013707411) (lf 136355146457194) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 1144039661892517942) (lf 7449485359) (lf 7449485359)) (node (lf 1712335) (lf 7305586267904576503816) (lf 1712335) (lf 1712335)) (node (lf 210015244632126) (lf 118760544075846) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 119307817394313) (lf 8265060162915189489688) (lf 119307817394313) (lf 119307817394313)) (node (lf 1531963) (lf 1144039662563606592) (lf 1531963) (lf 1531963)) (node (lf 119311307448473) (lf 84671790792716) (lf 119311307448473) (lf 119311307448473)) (lf 3162407))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 8486322023603420708908) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 136354475016278) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892581) (lf 104463671476246) (lf 1892581) (lf 1892581))) (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450151) (lf 1035947773143072858) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385788735498) (lf 96767761055776) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452463) (lf 7969885242734605287460) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 1026915283241369624) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 1117002671233499194) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 7010501413119470108680) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018097) (lf 8781587032269226901566) (lf 17249018097) (lf 17249018097))) (node (node (lf 120407060603027) (lf 1026940572009185304) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 136353670561864) (lf 69823350956091) (lf 69823350956091)) (node (lf 14698569883) (lf 7969759128750899150860) (lf 14698569883) (lf 14698569883)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 83571943604235) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 136353670332460) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 1080989269927788640) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 7969930271034297679894) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433735) (lf 116561655423048) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 139654621200510) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 1622086) (lf 1679437) (lf 1679437)) (node (lf 141303419363537) (lf 111062083518506) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230220957885309060) (lf 6863008534118911098904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174817457) (lf 1144050657277231162) (lf 16174817457) (lf 16174817457)) (node (lf 8855378520966094717072) (lf 118756383326216) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3178761)) (node (node (lf 1279039888305635340) (lf 1117024659184680984) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911309471) (lf 1117019164847685704) (lf 105015911309471) (lf 105015911309471)) (node (lf 139652608147614) (lf 5903633724897170210836) (lf 139652608147614) (lf 139652608147614)) (lf 3227975))) (node (node (node (lf 1122313) (lf 1143997877296545816) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 900822192135667770) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 136355549839472) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 6494019613846566944800) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 131955623551088) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 8633977046484216512566) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130306155323533) (lf 6272523563778688778248) (lf 130306155323533) (lf 130306155323533)) (node (lf 135255098540210) (lf 7674701315354766327856) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 48929945346069) (lf 954868684319883288) (lf 48929945346069) (lf 48929945346069)) (node (lf 99517749035156) (lf 125357211172928) (lf 99517749035156) (lf 99517749035156)) (node (lf 972894631594852500) (lf 8781587002582412951560) (lf 972894631594852500) (lf 972894631594852500)) (lf 3195157)) (node (node (lf 4228112411) (lf 8265042150715703230492) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 1035953272311824460) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214162190496) (lf 90169885884436) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3424615) (lf 1138821) (lf 1138821)) (node (lf 87045020344130017658339344) (lf 1144050655263965212) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 16644866260) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 7231844335302459260950) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 42334217805837) (lf 14228553867) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952352403462) (lf 1035940076561678412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 108861046964236) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 91270471270436) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14161207443) (lf 7379400274593406222360) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 1117021362663014454) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 84671522357256) (lf 16040714443) (lf 16040714443)) (node (lf 141304358953151) (lf 118761215164496) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 972861642219094152) (lf 116558433796120) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 172627285327898) (lf 1117021363334103104) (lf 172627285327898) (lf 172627285327898)) (node (lf 136903761928345) (lf 6272613637970259607564) (lf 136903761928345) (lf 136903761928345)) (lf 3309863))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 123705863905425) (lf 1026922981165056044) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377215173) (lf 139653278580822) (lf 125908377215173) (lf 125908377215173)) (node (lf 2040039) (lf 114359276273686) (lf 2040039) (lf 2040039))) (node (node (lf 7527046286980976582794) (lf 900822189115768890) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351817) (lf 136354475704416) (lf 1351817) (lf 1351817)) (node (lf 120410282221763) (lf 114359947362336) (lf 120410282221763) (lf 120410282221763)) (node (lf 9372026984762365821102) (lf 108862791794726) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516071190661) (lf 9371720692151699734552) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 125358554169402) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132505178595533) (lf 6494019600652427411464) (lf 132505178595533) (lf 132505178595533)) (node (lf 17248952513) (lf 7969930296323065118788) (lf 17248952513) (lf 17248952513))) (node (node (lf 120409073868947) (lf 8634085116382599184408) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705567) (lf 1080973869248593992) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101288655) (lf 107761535320076) (lf 15101288655) (lf 15101288655)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 819738704125280280) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 1026943871886295084) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 9371981940512506298464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407546245323) (lf 87971265249306) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 125357748478024) (lf 1695919) (lf 1695919)) (node (lf 6862972516324592599178) (lf 1026922981836144694) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 1949806) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057660081) (lf 7674701312056231444522) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517438318590189256710) (lf 1026920780799590424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 1026930679088742464) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 7453340364479616499720) (lf 14698586323) (lf 14698586323)) (lf 3326217)) (node (node (lf 86322065875085) (lf 1080962877085319196) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833775) (lf 9371999941716876279880) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556703776) (lf 7969669061156398088212) (lf 193520556703776) (lf 193520556703776)) (lf 3162443))) (node (node (node (lf 10268778629) (lf 85771235803164) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 105565196566592) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 1117024664419172454) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177933) (lf 8781442900588476366880) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 131950455947350) (lf 14026940557) (lf 14026940557)) (node (lf 130303739125901) (lf 1117004869988352054) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697804) (lf 7969624018563054534664) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783975) (lf 108864402407486) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619751945) (lf 1116998270905221144) (lf 18143619751945) (lf 18143619751945)) (node (lf 170428463505430) (lf 1026940574693539904) (lf 170428463505430) (lf 170428463505430)) (node (lf 188022394642502) (lf 7010429357724455305228) (lf 188022394642502) (lf 188022394642502)) (lf 3277079)) (node (node (lf 10805829783) (lf 1026932875696111644) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 1144050658485190732) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 104463537258516) (lf 15369789603) (lf 15369789603)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 106113677910173) (lf 98967589929004) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 136354878619750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 6272631657866327261206) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720901) (lf 16644472843) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282355879) (lf 15302557876) (lf 12282355879) (lf 12282355879)) (node (lf 14027399305) (lf 114359142055956) (lf 14027399305) (lf 14027399305)) (node (lf 140203907735783) (lf 104464611000356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 8633778871607937433624) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 954868686601584698) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 7231844327605877866504) (lf 1712209) (lf 1712209)) (node (lf 140204310388927) (lf 7674728344649111994430) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 32437673631771) (lf 1053958871238656024) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 1026932878648901704) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117012018828214424) (lf 7674566187574735667212) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 8264866511433774596240) (lf 954873083708637228) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311429) (lf 139654620758102) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711983305) (lf 7453340372176197894166) (lf 16711983305) (lf 16711983305))) (node (node (lf 1187975) (lf 1008908580441292858) (lf 1187975) (lf 1187975)) (node (lf 32438613270563) (lf 16644866228) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206509461699) (lf 108863060230186) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 130853024677926) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525670533) (lf 116560313384984) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460911) (lf 136351924797498) (lf 12953460911) (lf 12953460911)) (node (lf 114912724066449) (lf 7969759126551875895304) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 8781623065464292442182) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 1035953268822163480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 8855446071655795523656) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114603679) (lf 118756651761676) (lf 17114603679) (lf 17114603679)) (lf 3473729))) (node (node (node (lf 73735) (lf 116558434230296) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 8855473077860397006892) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 1144050659827368032) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411962027) (lf 90170288537626) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214731789) (lf 1008918476045942860) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695749628042) (lf 7379562420672666271798) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 130854635290686) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303419117745) (lf 7674737340853250474026) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6715326495144419672198) (lf 7084387477402337886232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388627) (lf 9371846814931498893376) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7305793433487435923464) (lf 14698569875) (lf 14698569875)) (lf 3293453)) (node (node (lf 87971467575436) (lf 7379562406379015110684) (lf 87971467575436) (lf 87971467575436)) (node (lf 9371810785588751548574) (lf 125358554316876) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101272225) (lf 7010456383720266088468) (lf 15101272225) (lf 15101272225)) (lf 3375437))) (node (node (node (lf 13490135177) (lf 1144000076588236828) (lf 13490135177) (lf 13490135177)) (node (lf 15369412773) (lf 136352328220736) (lf 15369412773) (lf 15369412773)) (node (lf 12101460473106039095364) (lf 1144050660901109872) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906480301) (lf 111061412429856) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879587985) (lf 1144034161448697946) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 1080980471016194102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 7969660047360073564168) (lf 5436465227) (lf 5436465227)) (node (lf 141303956299993) (lf 130854635290686) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88520954929301) (lf 900803494129762328) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505322663) (lf 8634085138372831739968) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348809) (lf 6272568601973985820684) (lf 53332287348809) (lf 53332287348809)) (lf 3391773)) (node (node (lf 12819095707) (lf 1080980469271363612) (lf 12819095707) (lf 12819095707)) (node (lf 140750441922720) (lf 128657088397398) (lf 140750441922720) (lf 140750441922720)) (node (lf 15772442819) (lf 114359142055956) (lf 15772442819) (lf 15772442819)) (lf 3473755))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 286725) (lf 286725)) (node (lf 1318945) (lf 8634085118581622439964) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1080983771564343386) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 7969885233938512265236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 614411) (lf 1053936880133685292) (lf 614411) (lf 614411)) (node (lf 125906229436549) (lf 981894682009878600) (lf 125906229436549) (lf 125906229436549)) (node (lf 119311039013063) (lf 108860778528776) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574823) (lf 8781505950983259668512) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 16644866059) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 1035953270835429430) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 6493929528659879837704) (lf 7449731143) (lf 7449731143)) (node (lf 2097388) (lf 130855037943876) (lf 2097388) (lf 2097388))) (node (node (lf 88520954912905) (lf 8855337958876459368472) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107986125593821334) (lf 1053967670016032832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 7674521151578461880332) (lf 136904298930389) (lf 136904298930389)) (lf 3277089))) (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 88521223381137) (lf 1144013272942362668) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111478853827) (lf 136355549708400) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175128805) (lf 93468555034646) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293049477) (lf 116560447496246) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879637157) (lf 16644472918) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 93468823470106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 7305766427282834440228) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117108257235091) (lf 7527046284777389129752) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 8265042167208377647162) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192777) (lf 6272631650169745866760) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249067249) (lf 8781541996272953114686) (lf 17249067249) (lf 17249067249))) (node (node (lf 102815008792731) (lf 1035911484024733720) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 125358554284104) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 23220412442) (lf 7305676342096147333132) (lf 23220412442) (lf 23220412442)) (lf 3309873))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 8855355984270085161004) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 1117024663613866074) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040009) (lf 7453376400973216923670) (lf 2040009) (lf 2040009))) (node (node (lf 1433739) (lf 1144016569262653498) (lf 1433739) (lf 1433739)) (node (lf 102815948431523) (lf 1080992565509881962) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058124478226456714) (lf 1441840) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 17248952559) (lf 104465013653546) (lf 17248952559) (lf 17248952559))) (node (node (lf 7822230220957885309074) (lf 1080962876816883736) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766673) (lf 8855473085556978401338) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353681) (lf 108860778528776) (lf 132506252353681) (lf 132506252353681)) (lf 3482023)) (node (node (lf 15944730714125) (lf 1117019161626460184) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117039) (lf 1144039663100477512) (lf 140200686117039) (lf 140200686117039)) (node (lf 139653010899102) (lf 7969930265536739541004) (lf 139653010899102) (lf 139653010899102)) (lf 3227973))) (node (node (node (lf 1237127) (lf 1080947482513244184) (lf 1237127) (lf 1237127)) (node (lf 1315075282931302404) (lf 125356540854326) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1646665) (lf 1080992568731107434) (lf 1646665) (lf 1646665)) (node (lf 1062978719843958954) (lf 118757591285786) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5435957257) (lf 123159530528864) (lf 5435957257) (lf 5435957257)) (node (lf 26941055082509) (lf 8855301946572114755638) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 118761215164496) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 114361021104176) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 1116994972370288664) (lf 1253401) (lf 1253401)) (node (lf 12148162724) (lf 1035944475413495872) (lf 12148162724) (lf 12148162724)) (node (lf 119311307415701) (lf 8781541966586139164680) (lf 119311307415701) (lf 119311307415701)) (lf 3260687)) (node (node (lf 2214846487) (lf 1116998271173656604) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 1117012568046256204) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709622460577) (lf 7305631310497920057364) (lf 123709622460577) (lf 123709622460577)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 136354743943196) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 126459139752038) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 7010456384819777716246) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1663115) (lf 102266662117434) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 136352865091656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399365) (lf 96766418878476) (lf 14027399365) (lf 14027399365)) (node (lf 69826438291535) (lf 7674737335355692335136) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 136355549077616) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8855473083357955145782) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7453160220494521352200) (lf 16040730831) (lf 16040730831)) (node (lf 25636626494) (lf 130855172161606) (lf 25636626494) (lf 25636626494))) (node (node (lf 720660063086346376) (lf 1026932875427676184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 8634112159970596012096) (lf 34638576050203) (lf 34638576050203)) (node (lf 136903762026649) (lf 7010456379322219577356) (lf 136903762026649) (lf 136903762026649)) (lf 3211559))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 8855256905078282829868) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747322053) (lf 126459138850902) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081639) (lf 107762206408726) (lf 16712081639) (lf 16712081639))) (node (node (lf 6346382602072256233604) (lf 1053942377691824182) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1368201) (lf 1080983769416859738) (lf 1368201) (lf 1368201)) (node (lf 113813212455107) (lf 1310752) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762366017742) (lf 7969930278730879074340) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86321931657349) (lf 8486276976612030644248) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 9371846811632964010042) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 7969732104954111623176) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018081) (lf 8781623061066245931070) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 1117012564556595224) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956087) (lf 1144030867007455304) (lf 69823350956087) (lf 69823350956087)) (node (lf 14698504347) (lf 96766418878476) (lf 14698504347) (lf 14698504347)) (lf 3391803))) (node (node (node (lf 11074117765) (lf 702645113813434392) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 136350985273388) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 136354744500320) (lf 47834058006599) (lf 47834058006599)) (node (lf 199018987479114) (lf 8781587010278994346006) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 1695879) (lf 116561655455816) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 7379535399074901999670) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921925) (lf 1654858) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 114360618450986) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47832447000599) (lf 7084369463003828371480) (lf 47832447000599) (lf 47832447000599)) (node (lf 8855301943827497320592) (lf 7527172407557188288576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609906966672) (lf 130851011411976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3211529)) (node (node (lf 1279038238836817932) (lf 1144050654995529752) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866551) (lf 9371981927318366765128) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 6051207677487115059220) (lf 1843297) (lf 1843297)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 98966516621340) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499043) (lf 116560716267578) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 1144046262049292400) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726093) (lf 96767761055776) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940489) (lf 16644735115) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 8855337975369133785142) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 6493884492663606050824) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114800375) (lf 7969885249331675054128) (lf 17114800375) (lf 17114800375))) (node (node (lf 18143619768329) (lf 1026926278357811224) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148048020) (lf 1080969471202082880) (lf 12148048020) (lf 12148048020)) (node (lf 117112082825364) (lf 8781623031379431981064) (lf 117112082825364) (lf 117112082825364)) (lf 3293461)) (node (node (lf 4228112407) (lf 1026930676672823324) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 136354744336460) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 7969741118750436147220) (lf 15504023779) (lf 15504023779)) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 87046200935750735069642768) (lf 900818893063913516) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 139653279285374) (lf 15235342531) (lf 15235342531)) (node (lf 196819964190790) (lf 7305631311597431685142) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 80999653353768227677749252) (lf 15302295563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745419427) (lf 1080976072835465292) (lf 11745419427) (lf 11745419427)) (node (lf 13490495625) (lf 114358605185036) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 93469494558756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 954848893110288408) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 1117024661197946934) (lf 7449468967) (lf 7449468967)) (node (lf 1695943) (lf 7969687068957837836296) (lf 1695943) (lf 1695943)) (node (lf 141304358887615) (lf 130855843250256) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972865490711134344) (lf 1008922874964869144) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276715) (lf 1117024661869035584) (lf 105015911276715) (lf 105015911276715)) (node (lf 1117015867454554312) (lf 87970325725196) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162411))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454617) (lf 1116994973712465964) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111478853765) (lf 1080992560946430038) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892553) (lf 118757322850326) (lf 1892553) (lf 1892553))) (node (node (lf 7527046286980775231620) (lf 900822189384204346) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450121) (lf 126459139489894) (lf 1450121) (lf 1450121)) (node (lf 129206375243971) (lf 118757993938976) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762097385646) (lf 111061815083046) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235077) (lf 864790094702706712) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161333678096) (lf 1080980471284629562) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085573321) (lf 93467615510536) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248821441) (lf 8781560015069509140550) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 8855446045267516456984) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 136352864321608) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114603739) (lf 108861046964236) (lf 17114603739) (lf 17114603739)) (lf 3277119))) (node (node (node (lf 13221798021) (lf 837753102903230488) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 8855446056262632734764) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 1117021365481586784) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407546245291) (lf 7010483408616565243930) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7600842271574581133446) (lf 136352864723016) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8633859947400709554314) (lf 8486340043499488362550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104516) (lf 107764890763326) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17248952529) (lf 7969849217236121141290) (lf 17248952529) (lf 17248952529))) (node (node (lf 84023517546408279781031942) (lf 8486322012608304431128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8486403099391829803072) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 7674701293364533772296) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 88521223348365) (lf 136351522717724) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200551833759) (lf 1117024662405906504) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401054597152) (lf 6125012668180596998164) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195211))) (node (node (node (lf 13490004101) (lf 125354795687964) (lf 13490004101) (lf 13490004101)) (node (lf 11611185285) (lf 125357211942976) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1144050660230021222) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177901) (lf 104464342564896) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 16644104278) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 116560447062070) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062962225558880396) (lf 5534689829625983565832) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783927) (lf 111063425695806) (lf 17114783927) (lf 17114783927))) (node (node (lf 48930482233365) (lf 9371810764144247308312) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841255) (lf 8486484164185122619456) (lf 105015642841255) (lf 105015642841255)) (node (lf 188022394642454) (lf 7305577262904345001996) (lf 188022394642454) (lf 188022394642454)) (lf 3293463)) (node (node (lf 12819112095) (lf 8486421093999130017820) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 123159530176598) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 107762072190996) (lf 15772475619) (lf 15772475619)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 125356406571052) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1144040763417411686) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 6493992586751244533782) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 16644472971) (lf 112709673787525) (lf 112709673787525)) (node (lf 15503581351) (lf 16644735156) (lf 15503581351) (lf 15503581351)) (node (lf 14564270217) (lf 93468555034646) (lf 14564270217) (lf 14564270217)) (node (lf 132507192058031) (lf 107763145932836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182728842672787832836) (lf 8855139800492854706200) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040468655) (lf 864793388808405050) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 7305631303900850290696) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114783935) (lf 7969876249829001691198) (lf 17114783935) (lf 17114783935))) (node (node (lf 32437539397651) (lf 1080980469002928152) (lf 32437539397651) (lf 32437539397651)) (node (lf 104466155454634) (lf 8486421118188385828936) (lf 104466155454634) (lf 104466155454634)) (node (lf 1117015867454455960) (lf 7969714092754625363980) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3522861))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773784) (lf 1026930677746565164) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377182341) (lf 1035953273251348570) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040037) (lf 8781505945485701529622) (lf 2040037) (lf 2040037))) (node (node (lf 1302673) (lf 1035930178205564986) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 139653279023230) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 111062083518506) (lf 129207314800843) (lf 129207314800843)) (node (lf 202317723713616) (lf 7969885243834116915238) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 117110136348821) (lf 98966247751704) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686383) (lf 1144016568389910586) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 96766150443016) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227907) (lf 8781623070961850581072) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 1053967667331678232) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117051) (lf 1117015866312753224) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114554575) (lf 130851279847436) (lf 17114554575) (lf 17114554575)) (lf 3506497))) (node (node (node (lf 188423) (lf 83571944112152) (lf 188423) (lf 188423)) (node (lf 15235113123) (lf 1117021361991925804) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 1053968771943579750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 93468823470106) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288473613) (lf 1080976070084001868) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 954868686333149238) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 130855037943876) (lf 130306155323595) (lf 130306155323595)) (node (lf 9445818464107209818288) (lf 7969930282029413957674) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 711652314142883974) (lf 954865385784950808) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12550824099) (lf 8486421113790339317824) (lf 12550824099) (lf 12550824099)) (node (lf 981901281160872082) (lf 7674728314962298044424) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326221)) (node (node (lf 86321998758028) (lf 1026926278626246684) (lf 86321998758028) (lf 86321998758028)) (node (lf 9371810785588751483038) (lf 136353670594636) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17248821457) (lf 7305604288900155785236) (lf 17248821457) (lf 17248821457)) (lf 3391821))) (node (node (node (lf 7379382255801213173892) (lf 819749699509993516) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15369281669) (lf 1144019870549000256) (lf 15369281669) (lf 15369281669)) (node (lf 12101460473106039095304) (lf 81372987424776) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8855504637150434525356) (lf 114359947362336) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14027071633) (lf 136354475335776) (lf 14027071633) (lf 14027071633)) (node (lf 1062946280693907620) (lf 136353670414390) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 5903633718300100444168) (lf 5436465223) (lf 5436465223)) (node (lf 16712130777) (lf 108864805060676) (lf 16712130777) (lf 16712130777))) (node (node (lf 119307280507029) (lf 8265042148516679974936) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 8855446067257749012544) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348761) (lf 6493929530858903093260) (lf 53332287348761) (lf 53332287348761)) (lf 3473693)) (node (node (lf 1302683) (lf 136353670201372) (lf 1302683) (lf 1302683)) (node (lf 1153027620231053472) (lf 131955623329878) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442787) (lf 118757188632596) (lf 15772442787) (lf 15772442787)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 548869) (lf 548869)) (node (lf 53328528793629) (lf 1117015863359963164) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033746499) (lf 136354073313370) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 5903651740395191353366) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155211) (lf 136350984929287) (lf 1155211) (lf 1155211)) (node (lf 8412526040113556504708) (lf 125357748813896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 114358336749576) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574799) (lf 7305793446681575456800) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10134659219) (lf 16644866187) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 1080989267109216310) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 82472499068936) (lf 14027448523) (lf 14027448523)) (node (lf 2089087) (lf 111063962566726) (lf 2089087) (lf 2089087))) (node (node (lf 119307817394325) (lf 1117002668951797784) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220062870) (lf 1080989267780304960) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622493337) (lf 6125012663782550487052) (lf 123709622493337) (lf 123709622493337)) (lf 3195173))) (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 106113677893785) (lf 7084369473998944649260) (lf 106113677893785) (lf 106113677893785)) (node (lf 117111747289283) (lf 1144046260975550576) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711999717) (lf 7010528442413815775254) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479093893) (lf 981884783653765174) (lf 112710479093893) (lf 112710479093893)) (node (lf 11208532105) (lf 139650057355350) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 108861986488346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 7674701308757696561188) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626131) (lf 954857689203441688) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 1026930678686089274) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 6493992579054663139336) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249067233) (lf 7969903271426765963326) (lf 17249067233) (lf 17249067233))) (node (node (lf 120407194837147) (lf 1080947480969527320) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 1053958874459881544) (lf 1564735) (lf 1564735)) (node (lf 190221619118106) (lf 7453250294686092181516) (lf 190221619118106) (lf 190221619118106)) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 116559775973420) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1035953273654001760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664420122824) (lf 7969885235038023893014) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1695883) (lf 136352327884864) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 136355146793066) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058123378647646346) (lf 114361021104176) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194321) (lf 107763548586026) (lf 16175194321) (lf 16175194321))) (node (node (lf 7822230218758660702340) (lf 136351522684952) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 9371981919621785370682) (lf 132504104607917) (lf 132504104607917)) (node (lf 8855446076609906966728) (lf 111059801817096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3514795)) (node (node (lf 18143888187405) (lf 8855491081263790243864) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 8634112164368642523208) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465285836958) (lf 8781623033578455236620) (lf 1144037465285836958) (lf 1144037465285836958)) (lf 3342661))) (node (node (node (lf 1368199) (lf 136349643497496) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 1080963978207559734) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 136355147186282) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 90170691190816) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 3288604689) (lf 15302557835) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458404) (lf 1116998272918487094) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323589) (lf 130855843250256) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 118759067680816) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 9371783742546483036184) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148162708) (lf 136353670496320) (lf 12148162708) (lf 12148162708)) (node (lf 118761551708356) (lf 7969903241739952013320) (lf 118761551708356) (lf 118761551708356)) (lf 3293455)) (node (node (lf 4228128799) (lf 9371810766343270563868) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 1026943874033778764) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345441441) (lf 7674566191972782178324) (lf 141302345441441) (lf 141302345441441)) (lf 3211601)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1117021360918183964) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 128658163007594) (lf 15235326147) (lf 15235326147)) (node (lf 1062975421309026468) (lf 87970996813846) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1155085) (lf 109963242962955) (lf 1155085) (lf 1155085)) (node (lf 10847144912192639614982) (lf 1144024268595511368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 1146892) (lf 114912455598217) (lf 114912455598217)) (node (lf 110620845065368920025317422) (lf 8781541979780278698016) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 136355549110384) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 9371981917422762115126) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7969669054559328321544) (lf 13893198023) (lf 13893198023)) (node (lf 141304358953199) (lf 114362765934666) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7969714099905612644488) (lf 8855355973274968883224) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 172627486793770) (lf 9371981922920320254016) (lf 172627486793770) (lf 172627486793770)) (node (lf 123709622395033) (lf 7305604284502109274124) (lf 123709622395033) (lf 123709622395033)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 1116992774689177644) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 131956697071702) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974503) (lf 108861718052886) (lf 1974503) (lf 1974503))) (node (node (lf 7526974222789667537028) (lf 1080963975187660854) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879620745) (lf 136354073051226) (lf 11879620745) (lf 11879620745)) (node (lf 120410416455883) (lf 104464342564896) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762366017710) (lf 93469628776486) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 8855211858086892765208) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 1117004870256787514) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 91268592222216) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018049) (lf 7674737355146901635140) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407194820755) (lf 1026943870544117784) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148511) (lf 125357748043848) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 7969786150348663422988) (lf 120410684874907) (lf 120410684874907)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 702645114081869848) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 1026940573351362604) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1144039664711090272) (lf 56630687899719) (lf 56630687899719)) (node (lf 199018987479082) (lf 6125039693076896153626) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 1433759) (lf 109960223178824) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 954865387798216758) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388921869) (lf 1704016) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177937) (lf 118758665027626) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447049751) (lf 7379517368183718068248) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282405043) (lf 954873085050814528) (lf 12282405043) (lf 12282405043)) (node (lf 8855446076609906933904) (lf 7231979435594699227144) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3227913)) (node (node (lf 88521223397525) (lf 1026915283509805084) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866543) (lf 8855491107652069310536) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556769360) (lf 82473304375316) (lf 193520556769360) (lf 193520556769360)) (lf 3424585))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 136351925567546) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 139654621593726) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 7453277327278972731424) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 139652204945534) (lf 10805715085) (lf 10805715085)) (node (lf 95119232770189) (lf 1117002670965063734) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697860) (lf 76974940848136) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130791) (lf 7969930285327948841008) (lf 16712130791) (lf 16712130791))) (node (node (lf 48930482233367) (lf 8633941001194523066392) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 136352327450688) (lf 1499191) (lf 1499191)) (node (lf 118761551593620) (lf 6272559594774731063308) (lf 118761551593620) (lf 118761551593620)) (lf 3162391)) (node (node (lf 10551816850933027127318) (lf 8855337961075482624028) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115691323553) (lf 1117019165116121164) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 93468420816916) (lf 15772459235) (lf 15772459235)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 918833291573428268) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 1053968770869837926) (lf 14161633475) (lf 14161633475)) (node (lf 16040911075) (lf 7674566193072293806102) (lf 16040911075) (lf 16040911075))) (node (node (lf 81000833945388945089052676) (lf 128654940913675) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282290339) (lf 136353133527116) (lf 12282290339) (lf 12282290339)) (node (lf 14564335817) (lf 118756651761676) (lf 14564335817) (lf 14564335817)) (node (lf 132507192090831) (lf 7969759141945038684196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161240211) (lf 1026906487148216344) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 1144050657008795702) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 87970057289736) (lf 16040714439) (lf 16040714439)) (node (lf 17249067199) (lf 130856380121176) (lf 17249067199) (lf 17249067199))) (node (node (lf 972865490711117960) (lf 125358553890840) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276699) (lf 1144050657679884352) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627771322520) (lf 7010483400919983849484) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195179))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 7379562415175108132908) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 136355146186838) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081637) (lf 130851950936086) (lf 16712081637) (lf 16712081637))) (node (node (lf 81605370723245044590002182) (lf 116560715931706) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 128658162745450) (lf 96768164659336) (lf 96768164659336)) (node (lf 129207314784459) (lf 1359910) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372022478413690945710) (lf 114360350015526) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 900818891721736216) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 136353670447162) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353743) (lf 7010528434717234380808) (lf 132506252353743) (lf 132506252353743)) (node (lf 9482770504547611443392) (lf 7969930297422576746566) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 8043492070650799079562) (lf 1117015863091527704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 1026940575230410824) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101288607) (lf 111060070252556) (lf 15101288607) (lf 15101288607)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 900803497418096664) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 1117015864433705004) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 1117024664016519264) (lf 127007083520195) (lf 127007083520195)) (node (lf 130307900334251) (lf 7305631313796454940698) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1187857) (lf 136352864755784) (lf 1187857) (lf 1187857)) (node (lf 8633913991695816810634) (lf 8855274924974350483510) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495239061920104460) (lf 114361960628286) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17248952497) (lf 8781505956480817807402) (lf 17248952497) (lf 17248952497))) (node (node (lf 100615582834835) (lf 1116992773347000344) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550856883) (lf 8633977051981774651456) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 7969849198544423469064) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 720662262378037388) (lf 1116992773615435804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7084410014100092207262) (lf 9372026963314640552008) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101272273) (lf 6272586620770541846548) (lf 15101272273) (lf 15101272273)) (lf 3244363))) (node (node (node (lf 10268844169) (lf 1053928084040663068) (lf 10268844169) (lf 10268844169)) (node (lf 15369347237) (lf 1035933479491911744) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 1117024664687607914) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 107762877497376) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456905) (lf 1053962168901124186) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 125358554136630) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 5903624711100845686792) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577781943) (lf 114361960628286) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 7527172385566955733016) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841239) (lf 1117012567240949824) (lf 105015642841239) (lf 105015642841239)) (node (lf 1540279456911376406) (lf 5682272791614206427148) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3195163)) (node (node (lf 1319071) (lf 1117004868243521564) (lf 1319071) (lf 1319071)) (node (lf 106115624206496) (lf 15302557782) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 108861583835156) (lf 15504007363) (lf 15504007363)) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 1035926881885274156) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459208065542299714) (lf 1080992567657365610) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16577781959) (lf 90170020102166) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 837769595577647158) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503646887) (lf 123157382692950) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 1228822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735727) (lf 108862657576996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243006692703223812) (lf 1116978479695626264) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11745452199) (lf 1026926280639512634) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 7674566185375712411656) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718399) (lf 8781532989073698357310) (lf 17114718399) (lf 17114718399))) (node (node (lf 50031738724379) (lf 136353670168600) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454618) (lf 1117004871196311624) (lf 104466155454618) (lf 104466155454618)) (node (lf 9150593986187708924056) (lf 7969732107153134878732) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 8265006124671624773776) (lf 1117002670293975084) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670172896167502018) (lf 1053967671760863322) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876169) (lf 7453367393773962166294) (lf 1876169) (lf 1876169))) (node (node (lf 1433745) (lf 1053944576715079738) (lf 1433745) (lf 1433745)) (node (lf 90068884478223274941366282) (lf 1080990366486626406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768067) (lf 114360618450986) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713584) (lf 7969930279830390702118) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117110136283269) (lf 1008905282778824728) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460909) (lf 1080989267377651770) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 7969786148149640167432) (lf 123709085556881) (lf 123709085556881)) (lf 3293443)) (node (node (lf 1286173) (lf 1080989265095950360) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 1053967670552903752) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114554527) (lf 7674701295563557027852) (lf 17114554527) (lf 17114554527)) (lf 3522881))) (node (node (node (lf 319495) (lf 1008889888475185176) (lf 319495) (lf 319495)) (node (lf 8338730055520019054755) (lf 1117024660526858284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 1080990369707851878) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458690250) (lf 7453250302382673575962) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957261) (lf 136353133191244) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 864791189785149494) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 114362497499206) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 104465416306736) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 837753099346460696) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824083) (lf 1117004870659440704) (lf 12550824083) (lf 12550824083)) (node (lf 119311307530437) (lf 7969876220142187741192) (lf 119311307530437) (lf 119311307530437)) (lf 3162383)) (node (node (lf 87971467526284) (lf 8486367050803601473564) (lf 87971467526284) (lf 87971467526284)) (node (lf 9371810785588483047582) (lf 125358016479308) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101206689) (lf 6272613642368306118676) (lf 15101206689) (lf 15101206689)) (lf 3440973))) (node (node (node (lf 106507) (lf 837764098019508268) (lf 106507) (lf 106507)) (node (lf 99517413499013) (lf 918844287226576968) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039078920) (lf 93467615510536) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 118757993938976) (lf 1957999) (lf 1957999))) (node (node (lf 14027202705) (lf 126459138850827) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907596) (lf 1144030865799495734) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 6051207670890045292552) (lf 7449747535) (lf 7449747535)) (node (lf 17249018073) (lf 111063828348996) (lf 17249018073) (lf 17249018073))) (node (node (lf 88520954929289) (lf 1026930676404387864) (lf 88520954929289) (lf 88520954929289)) (node (lf 855784546461073558) (lf 1117015865775882304) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106505241) (lf 82472767504396) (lf 48934106505241) (lf 48934106505241)) (lf 3522847)) (node (node (lf 12819095703) (lf 136349911531548) (lf 12819095703) (lf 12819095703)) (node (lf 140750441808032) (lf 16644735062) (lf 140750441808032) (lf 140750441808032)) (node (lf 8634112179769926238370) (lf 130851816718356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539291))))) (node (node (node (node (node (lf 286731) (lf 3473761) (lf 286731) (lf 286731)) (node (lf 35736342732825) (lf 9371954881531346681884) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 125359359688800) (lf 13356277955) (lf 13356277955)) (node (lf 15906676901) (lf 6272586621870053474326) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269899) (lf 136350985707564) (lf 1269899) (lf 1269899)) (node (lf 30239724199971) (lf 1035937877538422856) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 81373255860236) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574767) (lf 7674728328156437577760) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403094675) (lf 136354877718539) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 136354744156214) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 7231799291609604079624) (lf 14027448519) (lf 14027448519)) (node (lf 25636626542) (lf 114362497499206) (lf 25636626542) (lf 25636626542))) (node (node (lf 119307280490633) (lf 9371846792941266337816) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 136354744238144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762026697) (lf 6272586616372495335436) (lf 136903762026697) (lf 136903762026697)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 954863188103839788) (lf 123705863938201) (lf 123705863938201)) (node (lf 125907840311491) (lf 139654621462654) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023753) (lf 96767089967126) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552835717) (lf 1008906381149601846) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368229) (lf 125358956773466) (lf 1368229) (lf 1368229)) (node (lf 99740291233317385855918090) (lf 114359544709146) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485231) (lf 8781505953182282924068) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670547) (lf 774702704563159064) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 8855337977568157040698) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 90169080578056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249067201) (lf 7969930293024530235454) (lf 17249067201) (lf 17249067201))) (node (node (lf 102814874558611) (lf 136349643096088) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244535) (lf 1080980472224153672) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569931) (lf 7674611223571009454092) (lf 14698569931) (lf 14698569931)) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 2885984291) (lf 125358554054700) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172896167501956) (lf 1053967672163516512) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1925227) (lf 7674755344256643710998) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 918844284475113544) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 136355549446256) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478159274122) (lf 1605700) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194289) (lf 108863060230186) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230220957683957892) (lf 1144013271600185368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460881) (lf 1117024661466382394) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 114358336749576) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 1117021360649748504) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309487) (lf 8855473093253559795784) (lf 105015911309487) (lf 105015911309487)) (node (lf 139653010800798) (lf 5682272796012252938260) (lf 139653010800798) (lf 139653010800798)) (lf 3162439))) (node (node (node (lf 1630343) (lf 136349643530264) (lf 1630343) (lf 1630343)) (node (lf 12148056227) (lf 136351657132086) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 1144042963514409066) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177963) (lf 91270202834976) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 128657088667754) (lf 5436088337) (lf 5436088337)) (node (lf 1351104630041640972) (lf 1026930678417653814) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724033677) (lf 6051162634893771505672) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 130853695766576) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 7379562404179991855128) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517749035156) (lf 1144030866470584384) (lf 99517749035156) (lf 99517749035156)) (node (lf 118761551708308) (lf 7969930263337716285448) (lf 118761551708308) (lf 118761551708308)) (lf 3326223)) (node (node (lf 2080595991) (lf 7527172387765978988572) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1117015866581188684) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345375905) (lf 7969714097152671875092) (lf 141302345375905) (lf 141302345375905)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 53330676293657) (lf 1117024659453116444) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 131956697890928) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7010483406417541988374) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 112162266251275) (lf 42333143965709) (lf 42333143965709)) (node (lf 10847144912193109417990) (lf 125358017249356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270277) (lf 104463000387596) (lf 14564270277) (lf 14564270277)) (node (lf 110621361578709332299202606) (lf 7969930276531855818784) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013723795) (lf 139654620864638) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 8855491097756464660534) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 8781325793804024987656) (lf 1695947) (lf 1695947)) (node (lf 17249067255) (lf 118760812511306) (lf 17249067255) (lf 17249067255))) (node (node (lf 972865490711134356) (lf 1117004867975086104) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 172627486793754) (lf 8855491103254022799424) (lf 172627486793754) (lf 172627486793754)) (node (lf 136904298930329) (lf 7453178237092054122508) (lf 136904298930329) (lf 136904298930329)) (lf 3260711))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 106113677861009) (lf 7379535393577343860780) (lf 106113677861009) (lf 106113677861009)) (node (lf 112713432342661) (lf 16644866134) (lf 112713432342661) (lf 112713432342661)) (node (lf 16711999689) (lf 111060741341206) (lf 16711999689) (lf 16711999689))) (node (node (lf 7527046280383705464964) (lf 136351656796214) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450149) (lf 125359359426656) (lf 1450149) (lf 1450149)) (node (lf 129206509478091) (lf 108862389141536) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 107763280150566) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 1116987275788779544) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215908654132681342992) (lf 116560715497530) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573325) (lf 7969741112153366380552) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248952545) (lf 7969885260326791331908) (lf 17248952545) (lf 17248952545))) (node (node (lf 120409073901723) (lf 8486511163792654336024) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 1053952271081717832) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410617757850) (lf 104463000387596) (lf 120410617757850) (lf 120410617757850)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 98966248185880) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 1117012565898772524) (lf 12013838499) (lf 12013838499)) (node (lf 56630687883331) (lf 8855473106447699329120) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245347) (lf 6272613645666841002010) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695903) (lf 125357748445256) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 837769592020877366) (lf 129205167022243) (lf 129205167022243)) (node (lf 42336231399437) (lf 1769560) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177905) (lf 130853293113386) (lf 16175177905) (lf 16175177905))) (node (node (lf 84022336846697872777953286) (lf 954863186761662488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550840499) (lf 8043681241621995257920) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609772716176) (lf 7305766411889671651336) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3293449)) (node (node (lf 88521223397517) (lf 1116987276057215004) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866527) (lf 1117021363870974024) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556769312) (lf 7231799298206673846292) (lf 193520556769312) (lf 193520556769312)) (lf 3457353))) (node (node (node (lf 9731907717) (lf 116558702665756) (lf 9731907717) (lf 9731907717)) (node (lf 125906229436579) (lf 900825490670551104) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 1117021365884239974) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 7969786161343779700768) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 123154362794070) (lf 11879456909) (lf 11879456909)) (node (lf 130303739125925) (lf 9371846809433940754486) (lf 130303739125925) (lf 130303739125925)) (node (lf 936861435992506508) (lf 7010393326728413020168) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130743) (lf 107764890763326) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 8855301930079440338968) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638307581975) (lf 1144019866924793920) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106488855) (lf 81373255860236) (lf 48934106488855) (lf 48934106488855)) (lf 3227927)) (node (node (lf 10805829787) (lf 1117002669220233244) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744817) (lf 1117024662674341964) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 96766955749396) (lf 15369789635) (lf 15369789635)) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 116560313548844) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 1080990368634110054) (lf 15235375299) (lf 15235375299)) (node (lf 16577847527) (lf 7969714098252183502870) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 131953475846155) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503515811) (lf 119860995981402) (lf 15503515811) (lf 15503515811)) (node (lf 119311039013001) (lf 1212436) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090799) (lf 7969786163542802956324) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 8486204919017992585240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 7379562422871689527354) (lf 11879702699) (lf 11879702699)) (node (lf 1958095) (lf 7010483398720960593928) (lf 1958095) (lf 1958095)) (node (lf 17114783983) (lf 7305793463174249873470) (lf 17114783983) (lf 17114783983))) (node (node (lf 1269787) (lf 1035944472729141272) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 954875284610973768) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454554264) (lf 7305631306099873546252) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 7084274890716363292816) (lf 1116998272247398444) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289221) (lf 136355548889174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974501) (lf 7305766419586253045782) (lf 1974501) (lf 1974501))) (node (node (lf 1187979) (lf 102263910219834) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 131956697628784) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 104465013653546) (lf 120410416439491) (lf 120410416439491)) (node (lf 1974385) (lf 118758396592166) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626117) (lf 918833290231250968) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751783085) (lf 1144030866067931194) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 7674611221371986198536) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 8781587036667273412678) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 9371954879332323426328) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 1026943873765343304) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114603727) (lf 114358605185036) (lf 17114603727) (lf 17114603727)) (lf 3375425))) (node (node (node (lf 1105927) (lf 116558434197528) (lf 1105927) (lf 1105927)) (node (lf 15235080355) (lf 136354744074284) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 9372026976508780085344) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307900137643) (lf 7674566195271317061658) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1140957193) (lf 116561923891276) (lf 1140957193) (lf 1140957193)) (node (lf 8633913990596238000266) (lf 1116994974383554614) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 118760007204926) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16174948529) (lf 7674728333653995716650) (lf 16174948529) (lf 16174948529))) (node (node (lf 100615985504407) (lf 9371765728147973521432) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388643) (lf 1117002671636152384) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 8781505937789120135176) (lf 14698569923) (lf 14698569923)) (lf 3244301)) (node (node (lf 87971467575444) (lf 1116994972638724124) (lf 87971467575444) (lf 87971467575444)) (node (lf 9371810785588751548590) (lf 1144050658216755272) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17248821465) (lf 84672327663636) (lf 17248821465) (lf 17248821465)) (lf 3342667))) (node (node (node (lf 13490069641) (lf 136349911965724) (lf 13490069641) (lf 13490069641)) (node (lf 12148056197) (lf 1080969475765698624) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 1144050660498456682) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 108862389141536) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 136354072715354) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 1035944474742407222) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 81372987424776) (lf 1695823) (lf 1695823)) (node (lf 1144050661371723958) (lf 118760007204926) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 48930482233353) (lf 954873082366459928) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 1026943873228472384) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 6051207673089068548108) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 10671579287) (lf 125358553923612) (lf 10671579287) (lf 10671579287)) (node (lf 140750441922736) (lf 126458065109078) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007331) (lf 111060607123476) (lf 15504007331) (lf 15504007331)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1080962878159061036) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953832472922519257092) (lf 136355147055210) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15503777959) (lf 91269531746326) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479126669) (lf 900819990092513334) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875298467) (lf 15302295638) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 111060741341206) (lf 1663051) (lf 1663051)) (node (lf 140203773485287) (lf 114360215797796) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 86321931657363) (lf 9371648634557661675544) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 8486367067296275890234) (lf 12819226795) (lf 12819226795)) (node (lf 62127843418185) (lf 7969714090555602108424) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153061708850118846) (lf 7674737351848366751806) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 85232590831888008332066826) (lf 1144030863786229784) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 116561655021640) (lf 104466155389082) (lf 104466155389082)) (node (lf 1794139) (lf 91268860657676) (lf 1794139) (lf 1794139)) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624741008) (lf 9371846803936382615596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7822338331541218279556) (lf 1080989269525135450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040049) (lf 7674728322658879438870) (lf 2040049) (lf 2040049))) (node (node (lf 1695889) (lf 1080966174479351866) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 136354878357606) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 118758665027626) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 202317723467824) (lf 96768432144426) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6641530511650192507012) (lf 125356406407192) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879686289) (lf 136354744188986) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 104462731952136) (lf 132505178579089) (lf 132505178579089)) (lf 3318163)) (node (node (lf 18143888236565) (lf 136354743910424) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 1080989268317175880) (lf 106115691372703) (lf 106115691372703)) (node (lf 139653010899150) (lf 8781505939988143390732) (lf 139653010899150) (lf 139653010899150)) (lf 3547567))) (node (node (node (lf 581639) (lf 125354527252504) (lf 581639) (lf 581639)) (node (lf 1351717) (lf 1144050656337707052) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 136354878750822) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071986469458690218) (lf 108861986488346) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 2214731785) (lf 14228217942) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 1026926280371077174) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 130855172161606) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023635) (lf 107763951239216) (lf 2023635) (lf 2023635))) (node (node (lf 819742003801809030) (lf 1026922979822878744) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 6863008549520194945170) (lf 116561118150720) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530389) (lf 7674737322161552801800) (lf 119311307530389) (lf 119311307530389)) (lf 3211535)) (node (node (lf 1302559) (lf 8633941003393546321948) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 136353132757068) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17248821409) (lf 87970862596116) (lf 17248821409) (lf 17248821409)) (lf 3457357))) (node (node (node (lf 221195) (lf 116559776407596) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 116561655791688) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614661) (lf 1114120) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929895) (lf 130852622024736) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7674638256168252833928) (lf 16644866055) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062944631225090188) (lf 1144014369366655030) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 6124994647185017716744) (lf 5302214727) (lf 5302214727)) (node (lf 140754200477912) (lf 114362363281476) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 119307817394327) (lf 8486403077401597247512) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220161190) (lf 9371954901322555981888) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 7231799293808627335180) (lf 53332287234073) (lf 53332287234073)) (lf 3178785)) (node (node (lf 1302679) (lf 1026943870812553244) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 139652204838998) (lf 1597507) (lf 1597507)) (node (lf 15369789637) (lf 7969849205141493235732) (lf 15369789637) (lf 15369789637)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p35376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b604280ac8157021405540b1810a02c20adc06302b53d1e0438f46836b021c0da41b3810e06ca0dcc08703711176033845c88bf019c22f4f7b881e3dea7b7c0471edd3cfe0328f3ea0fb1c9438147938f260af283dc6750e0541e62f784188423084403550778bf200b283ac10502bb018c0ae479990561e62839c4e91eb141c60f8815f80c6057a837c0ed010a02b4055823920d608da836c67905f541ae3998540a0d31794381506783ea176411c446180ce1182832c1f50b91418e2ec906183ea171a82fcf830b8d417633682fc9fc703ec2a4400983d600223ebc7b50fad1d6618380db1fc60b7c3ac479180fa036c171803b01251cf6006873d0f21416e0808165029d41660148444a0af021c0fd904e9ea302247a8448d808e12327efc3210d6902d605a86b91fbd4156289862085170174145449980c212623b1c7630169414e2c685e8a0a303f428380d2a09f03f480647538ea6025a826c33901a51f1e3e38748905f20bc3df87bd07d540fe02c903ea07b101481e504b86163f8a3e9c8370fa54126044831701a5130e04584c2a08f03e411c504586ee0f7a263c08b098d410e28485c8a08300c404b503f86663e2c7f147678ece02d23aec0b50eba20d43a4806ca07b1924254503b884e183281cc75d01693f7e7ef83328ecb1d94145475981261d643c84fed80b23fb281bc74d0f41400e2e585be9fdb00d4035477382d6037c183800980b21dcc3ff8791051200240018fec8ee701643a7877320051ece40f87b28ebf003405a875f0e7140d6068854ca067018c0ff815a8f8720c43e147538ea602d2108cff704211d5e3a68756a0630c641ed502f87520f923d5c8390f551e5e3cb87598ffe1d62808c08501de0bcc808502d846617a239ec7ff0e7940ae41f87f590721fd2814c4850a913e263f8880b10891e4e3c98f89065d1ea61f287478e8e1ea2813c2a306fd409611683faa04707e41ef5021855e0fda80fc3fd1feb03b47fa501d87be07cc1fe501b8a16034a80cc5170d61405e28b85c48e7f03ac39f4fdb817603047ed478d90621e327fbc7810e9b20c43a6415380b602d47fb8152a02b20f43d4501381f6178c11f4ffd819e0f7a3cac7951ffa0cc27c0c0431f011d5641b87549fc33f841985011809602aa804c08100ba092480482bd0f1620dc3ca500f845a0ff23e5c05d20111d4e3ae88350ea51e2606d82e306611cfe042804101551cde020804303b500163c487910e6e1cfc3a487cb0009403628480d28ec31d8405a4005800a01b23e4c8310f91402e3c887ff0f954026124828a8933126403d4b4385762d0a803c20107b540160818770a00701ac000814ea003024c1978fff8eaa3ff641b879e9ff7022c7fcc50501a51dc63b880b48edf20c43b74ff78ede20c43b047718ec61dc40a747a38e7e1e8a002c00508a13fd604281d31fb51db641a876c9fe7079c0a74ff1906a1e223bac8370ee91f1e41a87c68ebf20dc3af4fef87da0f6a3bfc77f042506de04381b69fdb053c0358feb8eda20d43a44769906e1da27f2c0891fc93fa606885c89ef3022c7bc4fe7907e205e41c88168ecb1e4405a873f0ec93f9618f82d48377021c0dd4fe384920a220ddc10d03753f8605a8fdf8f3a20d43ae4fdd855e0ff27edc04901553f6605e83de9053210c35e87438e8620a27ebc27906c50f6604381ba87af0f6406683d68d331c8c34c871e84af10ac2b2425584aa095c3744fd5845e3f4e1a383fc9fa308242e74fcf813e13d27e6c19d038d3f2e22685709f930d341b24fc784020f6c7e2c0d10b8d3f0e3778fb08f6f094401647478e8e1eda3a2c8090e8a1eec1f34fc1825a3efa1b8c3e706e21e963db883d0f493efe1a783649f7b088c7ddc12f03ad3ee61a78fb7826a0d927dac683089a3cda7d9c14b06e13ec639686fe8ff71bac38f47af8ff6202c3d747f3907a1fca3d3c22d0bd11d063a087a706e11fa641e87e89f5f0e741cf835b05a53eb67d486e89f571b043814fa9804e00a42fe4fa7813e08ac0ec4fa584b60c841694fa38af6052c2b94fa1863e0b427cfc31d05a53e7633a843509d93e6e33584b509d920ee38386bb0a9f20ec41e88228a8b151405f854e9f33004c014843e849f093c12683a09f2f0e741d08f958112093418f82d29f27144c7b94f9187760e727c7c361021204fa7c6c08b0a1a103c2634f8b8f123e2641a879c9f0f02ec05f85c09f0b1c9c3814f83817e033c11c445980ce11627c0c06101e6060c03d4771903e1dc27bfc34f06c53df606280cb0059094612782510dd13dee033850d08b13de628784c69eef1bac2df4f758a2e034a2adc10b0ab53dce0fa85c08a5713e42954f718052102c206814706c21ba27b7c0f300c20624248807a9edb06142ce4f6b82f23da60828140848302e4063823c8477090405d823a9ecf1bac37f4f658bba3d8e284854c9ec303e41a54f5f824209ac0164f5d8dd61bc43224f5b86361aca7acc5e70e053d5e2ed87029eab1ccc38145c3811610247aa45bf8b86033c2df448d80c203dc246807a9eab136428284be9ea70a0c137802c9ea30c8416a4f4f84a60b422a0c6790e0514ce299854101a53d3641e883a9e971cac7a4c58f0dfd3d1e08a81b49e8b154c2aa802c9e870cb435f4f41874e0e3279fc253063a0a82172c32d05c93cf628f852317cd) (ReplayFast.packedGroup 6 0x3c428d4c51508bd469e36b85070a91469612682d0a34707cc18c83ed07a9468601491871e8a05028cfc04500f546768c880d3010e0e82815d02b0b45466e332866b097d0af632482bc9c8311dc2398e40a333013c0a251978c921e5a8cac6490949464e3ab80928db3035c01890c10bba151c0de86d8a323022418f80d2a31f19ac32f4dcf81c201aa6e5c035006e372c81c8dcea31b044c1ec518b80a600b28c4c0f3031201ea8c3c5f5230b1bd43745183868619e405082fca3033ffc198517f83ee04340b051438a1a450a8bec1f9072e0c7c1ea517b872e3e823bdc6ef0dfd072e04884d70ef6072a8bcc3a5056e0e6a8bbc7f90ffe1a04325517587b60e5485d517385ea45c607780aea2df0aec3408ed4a2db0ed41aa839aa2d702a40ee516986320f7a8b0d16107f9459e28b8f5aa2cb3d3438351638566064a483c233120d458685a85e8905320a4384515f8b9e45764048844a2b70cf41fe5159825a0d928abc27106c5455639687028293041c0d941438292004c0a151538ef2200a8a8c42b0ad9453e2a88256a29b0c7c1ee514b8aa215928a4c5832275451e3338702a28b145c3595143881e116a483c5e907fa42d41fc48fd920e23f2223c7290e0510f621e8017088d450607880ae920f18ec483513f8dca183289ec3ab0e1544ee2a88566a2730d3c1d051378aa215aa89ac34f06d144ce13c8366a26310c42b6512f84f20daa896c72f0e0544ae03c8194a25309a40165127869a0d9a892c4350c19448e16383a0a24317b432e511f845a0fe288ec8030b99446e398834907f9446618f83daa22f1cc43815115841e174a889c1390ad544462f885ef0059443e115821b01a5443609d8368a21704bc2b35109858e197a883c2c70735441612682d2a203020c03e9100a2070cf41fb51018a421352811c20d03911f3e18f839720451dee3e7877a800f001c14550ff8106140440550fd810a03b406950fb809a02b2860c0fb21811f1e22887c700d940360fa80fb201943e62f9865ca1ef010405650f586361b2c28586aea1e7021c2db85b301a6006c0da50f183ee04340d950ef8cf213ca876c5a91e8d43ae089834f036543a61f181e50421439e0f5836f029d43963048441088a123c2b350e3820e07bc0e681b2a14b19a485242bd85ba091c15e50e181a2152286fc515083143760fe815aa0ef17ec83b50db8b3e170286cc5090b8d435e2fe86e8a1ab0c641a550d383e608da868c41308221ba21f9c3f30e051ece28484970a990c363d9830ca19f0d341b150cd8bba08fa865c66b0cc5432633390c78d26198236cc4c901291b4636c86d10e05431606b803100d5430e07c85470a921b447ac50c18bba08f285fc6710e0542f610083d4a1770f6c1ee90b986aa0e8285bc3b901a542d618c8201209d3dd61008f74a16705040a4810906c542c635986b10be6198a857c69501a542b60828160a15740f4221509f8a2e427a854c51308c13dd61938f74a14f144c22f50a58bda198a851c6670cc53fde7fb8212a143144c22c509f8e3a424a3cbc2e10f2d425e2839096a13b110c33a84f0a137141c22c4837a13203b441b50998da61b343815097880e116284ac02b0881046e0de811a8eff202c3bf5093864e1aca848c0270509423e09282670059423610085c0a11707f40af508984a20a12843c74d00d94216203845aa10703441ea508183fa1e560828158857b0c143ca82bca0ff19ac38150738e3a0c9c1ee506f804e043c1b28284a0b71d34035505181e2139c05747978076091c04987970579410607d8238a07f1ef41f3503d881a102c374503980960bdc27580aea01701ac7f58ff28e270c9c38983dca0131c847b350018e961da408d4f71901217327afc3071063036c01d82e3106120f607d8546907304140ad48378a9a41cc2a443858092074c837437d86fa1b841c24835851e20ce80584508f270c143c9483180fa40023acc07d0eb11d4e03e87528ecb01743b2482b80a23dc2410c307207d001602f8004903f04c47af481b810640f240cc1e320b5205603390508ee7078c3b9481380fa4102408c30b201101b602c806c80d70164035428980ba0a2204bc07d012d0af604082bc833f01fc0cf445180be1142049c07d0125129604184a4851b0174146429180ba0a42147c05d051d054602d8150829f016c0a744a38106128a253c083094d025603e809489a7148426944a9810612a2406c83310211fb641987ec8f9b20cc3e647db90721f6a3bcc8390ef10036418800c901720d481c47d1906a206a3dfc8350fa107b63df81ec8f7b1efc3de47b18f7e1ec23cdc7bf0f35202640588088fe3202c3f847ff905620623efc82b10251f3e41587de8f8b20ac3e747c1907a20523dac83d10191e1e3da88208f0b1ed43e247838ffe1e1a3bec81f0f050ece41b83b28e7720dc3e04739906e1e120f6c77d03d9003639d800c87671ce4006421181be0164108430d871607a418683b2a09701748254ff38206016c7f94fa581123e927cfc0891f3d3e860448fa09f2717647c94f8f809e3e3a7b2c0fb1ec912fe04584be8167021405940af810a02ba260c08b0981131604584c48543019415042d981120b62168c08905a10b4e04482d285ab022416a4f4f81123d3a16bc08905ad116e033845a82b3018c0ac416180c6058203dc06100f5)) (q (ReplayFast.packedGroup 6 0x37328f9cddf02ce3832366c0cb01721b328f8c0b9019647be84c854ca2cb459440051ed8e163dc67b88844a3d70f948f4c7bd108d1fa63f48fa2a2ef190c8bb485186de21428f3c06700c601847168d4302d639da8efc86110aa113442d51d78cee09fc8ded13f06c545de31f80cb0172153466651638c76110a3f4c7e9100122ae06580b911554276032806307820df2002c0050515421e37186e704b94166189828aa08b15940a245278a4e1f9e84387e6a04b0104075807a9ecf005c00f802500563d142b44ec98a2a116a761c5f30cc93ae606780bf02fe08fa759c32320893a0e2708e5b881212fa71fc0f907da08f411b85d903213756379871e9b4f16a41ec4d91882e1ba26c1c0b9016e1024028802c82f305e40ad429186160a426b6c11102c1328e21d804f0c1923e60ec81dd020e0f6247ac7ff0ff123b60ce8e4e91cf154c22048c38e02409245fd1770b4122ee0ec81d7009202ba45cc4b509e522de2f682c10cbd22d638084af09e122ce38084f50bc2159244ec35302520da2445c67f0c95222633c80a905f9220e009905891030134059487f9e06352c2348f0a90fb3ab475986491d7121e61c5887904e2222a43cc38b010a0224741487190e20e2a43ac085011219dc13f82fe90e30214044833d10df09c417c486d84e20daa429c72d0b161bfa1c5c38b11820e2c429863f10fa22fc45c80c5016e190c459854d0a4602140448db71d960b7c1708ee3055e3a7a429c8530b0622d2429c72d116e22748e680c50186030437f86ed0dd6238445d86b507be230c45e86891c6a052c429823322c60fd21c5c86d10de1ccc651838b10ea1bfc4708871110521d62c1887e90e3191c06280c301821bb437588810d6a0f7c4448689075e3be21c5c7331bba473406180c101120e2c43888e710ea0aec47686ff0dd60f7c43c83af1d8523b6044858f109a052c71148e781160224852887287171ccc6ee80c501820e2c2cf819d11ce1bfc37585c891cf008400885830b1e05042ec91d69147022c042802500224274277438b8e66228c6ee88ed1ada0aec47388e10dfe160c1c548e1818a030c04580890dba1bb43758dd687170084008858f028223848e680c3018216cc1ef85d90715239e47a8d8511cd23b639983af11f2360c2d988ec91f336142c18f6711f1360e1d2873311f21bac46585d90dfd35b606180c101123b0c1ef86eb0b661bfc2c188e0994721bc6ee886d018a030c0608089110e21dc6518d91121a35b447b8d850b6635d41ef890f0d62477c4844d6d910e377443b819d1ada37544844d6d9b22022c0428089214a19ac27886630a6e17cc3224ca38116022446e809119460aec6b68908994702140448da090df022c044886f110e360c6c288f7194623746d38ec91211369e437808b011235b685289049947031405b808b010a328c484866b09e635b42784ca39b0a23dc4438085010e0aec651819d10ee226c09d81da9b0721bc47546998de21a626bfc2e31b41239628f86ba91c7238c6c184cb1afd238e26684cf1c7d21be43780c50182235c37585c10e5a1bfc04280871b0a076411288a091af031406085c690df0314060886f0b81232e39683f891571b142a648a38186008c31882a090df3614451887f0e5a1bfc45280c5016e022c04280890c86151c43788e311ae232c048851d1b4e0aec47248a5811602144528495091e13ba452c0c5016e022c04280250022229422184ef09e61b36366854c914b031405b808b010a19d431a91d291470314060887b8dd6171a436c86d10f622946c288a29143190c2ca487b8b3e031406085c090db22bc455872d1bba21b40ce88a110f522ae39680c5018603040458087114a16cc2d783df0dbe1bfc8de83f89143021404480871cb6362415d8091115641fc45051e58466063a72ccd8905c239628f1c23307f947867a687089aeb022c04490a5010a0094008866b1ae9477e1d7916e9bc3199c6f04ec98576128476451dd8cde1c0a472c8e7214a23926ebc6630cca199c3594d6f9bbe375c0e08d6e9b2319c46c84d7589e613c429b84429adb10ac38187310a990e2e6b68d71071635d28edc5810ac9431e0428089068a431a8ecc085010e076a6eec085010e47626bac085010e35d46b84dd58576328a6c8c08b010a14ec2784d6d811237546b681c1038637726b6cdd5010a02246b681bf1b21476611681d89b0b022c0438d849b8f021404381d89b0b15442d74d759b0a0dbc6e38e05038a35d2741c33d05f1393642288090ba1185630a86e89ba708347414d85810a021c7268dd3038a3612651c089010e328a863c67305f9393e15d83910c9a1eb63ff87ac9bab021404480871b0e393c0e28dd491f323e41d788a49bc3022c04490c69b1709c417f4d71810a021c420cd8b1ae237840e18d948e831d044204d8b9b16394a8ebc085010e39446c481c51bad475615683fca3a7153427851d1844a0fe28e7c085010e089c0ec51cd804203040b04dd98d261b6a6c5cdd9038a362a6b8c1bf038235c28e5cdfb1cc6070c6dc51c99fd6053a8e3c04d015d096612c825b0dd147161ad91c38dd2096c1d051c18fea200c2e751bf8b8e02ec2a551bd8bb2171a8ddc0fd0a9546e6098836aa36f07e41cb81b2a36b191c16951b383e6034a8d8c4df0e0546be07c91ad83ea034a8d5cf0108e6) (q (ReplayFast.packedGroup 6 0x1e8c19983e10db10e1e6418067031a118c1c38caf8bba47c208dc0b9001e046c0564c91803e003c26c85c3227610fa41bc0cb106d23ce19683ea831b06340338cae90af1c84381418d90ae320c06f80070066019c031818d0a4a37fc71645258b961492108c1e3042106360c680671e0d215e00381bd038a019c648818d0172003c05680ab0cf2176c47988569eaf16ac0da4dff83c63fda42bc18d1906001c0b8811900ce018c0308f070316149442e484b83c6037c7fb418d80c6320c003817100c20464231917b1eae175442b818d1bfe0774425517b819602e423191eea0b7416c3c0485780ce001c6418857038a36ca42bc1bd02e202e400780ad09ce0464231806300c245ec0c6856d10ad34760e280d90129346e338912c91f71b8c2b547c78f8e149447d4d199a3234742328d1aa36f46dc688517b8bc21c0c6ffc701019602e42748dff0a913fde0b58ff700d5025e1718096a1ff178c73a4e8787561c22742c5e10e05214667b88511be938067008d4308ea3bea700c46f08ce3502430c4691e011a3e7ac81928bb7019c74383879c0221a47844007800e0e1c742886108da11bc788846308d211bc2ed868f1e011d9612487649c0311bc431c46d1e2121861c38e8500ce2184431886988ee3c1a431c0671e1121861c380671e12001c1c38e850bba176c23180cb0192019c031806108ea3bec0c991e71c0214ec43188650dfe1bb437586b310c221a43418f0a90f7032c05c84e510f615222edc06721fe11b423785db1e2143fe78484770bb63c1a742c3871d0a3a1e03380611a8635242358d469d0b001c1c3806700c601842ee8d431a0a352468a81930da51ce639c879e9c0302e40658549003e003c8ff4dff801e450463dc6730e051a3e06580b921321c0c2728548870f001c2ea8387000e37fc70084630bae1a3c2328061003e003c63d8d408d1f37fc3474e01990637fe0038dff08e6106c2ea80671c7d37fe00383870bae17542318067003e003c63d92051dfd37ae73d846d1ced3266742846d1d0d31ee2b1844320f610fa479c5d70e05216e2ea8efe870f0e1c0338df4800f001c366c7c711f50e1e3668463070e47c4428c46d1bf10e1e23186cd08d211bc2368c990196031c033806500c601842ea85dd1c0237ac6e88de7031a05ac8ef885b2276159c2e486df0dc61b9c310871d1bfe0e1c428485b803e003c3148442903b139438146d382da15bc42d46cd80c231ea003c5cb019602e423180070d9a1494347c0611909001e2928463019602e400391ef1bf1001e29280070da6061434746d38a4a118c06580b9103a3c44366c54d0d9a1b4c381481d8f8e23ca347c4630f8e019c2ce856323e238fa003c4630f8e018c00381630afe479c234868f0b3a158c3c3ce2b02d639d2347ce3302d639f2003c7c700c60184003819310c9001e23187c70b26158c030806708c6149471f88ab10fe032c05c854d0dae1adc2a380c700ca018c02b90ff1df63abc7158e750a0618442e3831301be078c382868f103a1e1c3c680070ecd43fe264806700ca018c02b8469006e3ac47168e771dc20c4c06f81e300d61d243a5874f21fe1d543d18f050666137410680951b6538fe78388c988d23bfa292c4630f8e019c03088a91a8611dc9028f090a4a37d42b185928a4b019c45480611a86018c71680651d6214742928523018e04640b380330202481c3a4874b0e9e1db43aa87690f46439c778917b1b664824464818b023638fa464c8a900c2019c6a1847711923c22904c06300ce38b408080611a8600cc0b380651d6202e40078ee1060e0cc416d811b015545ee03080671a8600cc08c80c700c6007404a8813037a07140e182db1cee397c8bd8e3f1d8e0b7c770520780c2019c6a1803300c638b40b3806a9b1b363472a81c31b2d36360e281bf1b1947fe31b8440a3eb18143815163896a1972479c57911e5320e03080671905242e39187029193118c46448ef8cf202a427a48a98a461f1c454890a919b15442e048c98f8e166a454c8a90e4647f2454c46508da01844548d40915b101425148a988c61c0c43dc01f001e19c430284408f8f031c05c806122ee21ec45687c708c622a42c5823f119211b42328d410ac622848ff862b23bd23262c591e711dd22a6231806700c2007c00788a91a86458c90248a988c6018400f800f08da11944664855a40a350a3e3c87b1152190c42a858b1191002e00580030f8d22b644f887b22ee22b42c588ee91e30d141fe48ad90f622b4478859122ee019c00f800f0c76110c90288c8a13b40841b548f1913e45dc477c6430c7e47fc42a48ad8c862324030801f001e22b4466d1631a8122b68bb806700c211946a148a180c601848fa489f913e42748fe489f90f645dc450889f115211b4239806700c638b477d81670ac637d2454c87b1142161c31d88ce914f0824706489f90f622842c388a7113e481c46648a7a2ee019c03088a70a4623bc90388ad0c5622a42268d4291df18fc47848a7914e23bc903c06300c2052c682520588da11cc77d48a190f6058c45052038cee3e12900c6770e0547fe42e852310c547f606580c70b8d47ee341883a90f7032c063887b0e42171a43dc0cb018e21ec37f51f99a9205b468251f5a3e647d467b806300c247de0b28d04a3eb018c8f980611a2947ce8f9816b02e2) (ReplayFast.packedGroup 6 0x4862916c0ed015548ae1aa916d076a1bbc292837ea4531bbc1bf52278d123fda912c34907ed488e37a8382a443033411b521f809602ca6c8c4151b214876344864aa4370d541da839ca4331bd43dd5217809602b290ac4170bf9484e28285110db540fe81f8846a42309d417d4da78812369a907c39b03f206d2906c6410b25482e26c85050aca154c2a884c6a413271c2be8bcea40f125447751ff8c4219128f8c5050a9947be05f84c6a3cf083410389aca3bf1bf438151bf8c623ea28dbc4c70a0a13d28dac6410b350c7618e89daa357033c1ee4919841a24628d3c4372225234e083813e8f5f001c46943918f5e0e42876c0cd019e43b288ec7f52239466e01480170289464e01383d8a24310b447745398a72034a00fc01f224145ee1a08300a0e741cc5635177842e034a890c0cb098d43fe2a680fb03b143de47a85a4a1e71bc431050ed85b200ac26350e7870243960fb810d0369430607d854ca11f14443585073955a22fc564506f902e209435d4d37867a34da60ec6830e0d305660a8c1c971f2e3c3418b8a982b1a0c60a4bc78d021a245e34c4f8d021a246274c178d021a2460b50698d021a2455e5059a35635223f9c7f31001177629885110bb91d8e3b181928193007406482d8983719fc60d4ff7889a184a7d2c3a9167d3e7e126860c979b0cf418046d38da62f327abc0c900593d3e3ff8ed990861c2276bc4391d930a043064eb395363abe31d8a989c7f1a0c3844dff83de034a6e7c3450bb9372e21c84f49b4f09d43064d3784ea0c0218ec20912d5071e10685d322a6071a129c253063a0b6268ec1ef047932be19f830099230c84358452781c6149a641c0331b952f2e02990e4978b07fc0b048fd84ee423a478c10520dd1d6602e87588f2702043c948a59b0a2292410c509237d09060708820812f19b4120403b8076025a45bc0fd234d206e27f881a876707ec1d948ab83f63d5a0a8c0ef02a122a601c8d1c91431cc4478489f8cda22da0bcc1f102f1225e0fe8eb2912b0804839488f83ea4302409c0d710251df6393877c911b0d3c1cd488b8cd24482366c1fb0d9921ee0968fc890cb07ec876485d8cb23e923fdc7210ff5216e18e8f4e90333b6476b84691a6d1f663ec8819015d21260258284906f130c2608551081215aa40cc015002e0b4c06884c0800b184400247d9817a02fc169802b09811f4628b87cb8642034a3e0c5210b991eee1aa837e89ab1354447867511251e8e2c186fe89ab224c041807d0f7622343d188970a3e13543ec87c10cd22254445862911f91f1e36f86fe8f7718f444947a38cde224a3c0c3bb0e3d1df61e08dd48edb466c32f476b8dce0e0a3b4c34f07391d8e0af90ad0329002e07880b0800b002c00242918a2e080438e85c48493092414846d98dea117236ac6d3179619fc5e846d38d061a045e243eb80620faa366c1151b4d0a26122831105111ab607590f68d5707ec0a4468d8bee00b22eec7310db5176e30c8ec8893303dc24c452584a63e7a1f5c0d7232601aa1d9c50f0b5617121c3c66b0bf212cc32e43318e5e31ea175c0331b9d0a1e35580d10d59090616382fa842708940c6c72707f10546175811d809a02aa08dc57b181102e6023849300f50196308905880af1cac381401b839e02b2007c3eb0ba620243dd4007800e0184007801b00ae059c0b48d4880af006c0c6806300c234142378e328037001c08c800f1142058c23180c70172176411f889f0b35003e00d800f00c2063408d8d470bb6176445486cc8037003c030811b1a8e063427d800700c6341408080651a5a046406480c70172015c0c58d151092078c073852510ba006c3b790e71032054469f836d089204743b1877d042a084c1f081bd037e0f748798d10823b212403080631a0a04040328d2d00ae0c1c1438d3b001a00fc1578d26803701840318d0503c60194696805700361e043b0821306220c2c0de81bf1a7e46dc699411b88c6032c05c91ef0bba0184031800f1a0a063400381190316345436985d51a91003e08e80df01c2035c0c6846d08c6003c7718dab106e39aa007c11d01be035c0c6846908de118c06580b9001e1b5c2a4854d0236139c87f8f008237364c2f18db8801f003c36786d50e05003e2ed8067031a11b471f811d01ae36dc00380631c62040406f8deb00ca3ad401980c901720abc74f8245001e13ac1f9834b015241a4120400f8172003c057811b05b61dac3c18262823b001c019806b0662001c0c6846d00c638c4080874b0ed200cc08e433186620e1c2318cae870f1d243b6874b000e00cc0c6846f0232118c032806300c2015c0c5884907661a3473e8e331d6e324440c81e302023c3c27f8405070d0ece03080070232018c0c588490e921db43a5818d08da00cc03280571cf638c475a881903c604040a8844908960e1e1c383b28d1b0184003811900c6062c231818d08da21ec742917710c90e1e143880a86630634236846908de3c0442d818d08d20194757846d1dfe1d3c3d187490fa23fc423180cb019202e40338061003a153445586b70dae21fc76f85030c220c2419887cb0d1a0b6c8da8ec4831b06341c385d900ce118c6418007006606340318e2d02ce0e1c36c87c71e0d1b6603380cb018e02e42f188370a9a22ac6d986b70dae3c2c06b806b1dc20c243a5874f0eaa)))) (q (q (ReplayFast.packedGroup 6 0x214c36f91c2a38315ec8e085a0a58f056c946c2a70705459634091650b9d24ce00789330b7d470e0978eb98b16159a223c671088d24ce0078933035649ec36f86e70ab249441d080150a4a4a7493f85c7229a02fc057838302f20762555d1c324a124ce32181ab001e007c49986df0dce15442ab9251074200542928443251a49fc2e3914d24fa2aac1c18eb902f6075a946c1ab001e24cc3739251002a3e5c2ac85511efe4a3293dc1ab0b5e49fc7cf4aab8dbe1c0437f4933835616bc256927f0b8d003e55592dd0e421c0c00f8643001e3f043388ab7150a148c54c92670b162a7c272857919c5003e32192dd0e421c0c338927b003e4bbc55b8933150a286c49f8523065a15fc107800e905f20bc35f493394de298453b89330a4615fc9638a70a5df4ba4976c34f25d704ec1b252cf865a3d0c96783e4a5d3190c973c7210dd6165437f52e58a2e1fea1b8c14b06e149be0a585a324de15ca971c50f0b8114e6296853891eb23d432552e1879a1fec190888ca5bf15e494352dd803e4b6639092d8a5b740f422052d98c7e4b5e33d870295574a8c0d58aaaa5ab2bd44ca814b17e91fde3fb85a2a5a7434423052bd869e4af25cfc1d703b22646024814492ef26445cf857b12ed4b467cf85aea59f1d0c3dc52cd819e151a8ddd1bb01fa03441a552cb82220572964c82d0b994b1e3f485cca58b1bc438f52c3819e152a960c50f0985007e31d801f257f0d3c7eb52bd9f2e0d8a4c8c5790afe2642416c80910594aee94e92b9809a076a8a6c3a1229a0e7295bc67f24e149ee1e5927a8f6b1ed44114c518cfe314295ac70107f94ace05f85c6a5631a0438352a387764a8a953c50f09814a760eb81db01da02ba94bc015005610fa8c2c5eb2309372e33a80a51b954a3e33a8017014a10e48db528d828a4a6a93fc0c124fd49f628484ad09d9474e042808b016e03148e9401f803e2a6a8fac08700324aba7decfbd18114716952839a8237267408d8bfca23b03ec7e740099c663adc6a48ee51bf63bdc188836f02ce03840044fbd97fa15e45d44ac382b60df2387c5f104d2183200fc70f003e47d400f8fbd0b7d1c3e00f843b086210a4387834f027647641b4826f0f5e4a9a387c01f086a10c47de85bf12162ac45618a950e1e3ebc562929915593ef62a881ab0b5e143c9464faf8a42148c53e4e4b825e3ef48e381da95872a2c2bc8aa295570eec3fd85170b82030494b470f95262aac5618a8909421474943401f8c76007a065d11d0b45007e00f834f027644ca00fc01f1216032c2a88d85035616ec2de85650ad616bc93a90ad024e04bc09c859b0e1e130401592510dc247147d7871d156212543138ac514ce2b1c54a8aa3128a2afc33f85210296392a065c0cb003e242c947927d15614a3e2bb856d025e2ac4551857b128949f65628aad158e4a7454a52618cfe1932065c63d019641ce9308564819719d400f86e30dce4acc892856d0b36032c7cb401fa51e007a7cfc50f0b8d24ee49d89350af62a0249dc57f0af224ea00fc63b0c6e3e7c09d801f20e53e7e2b68f9f24f94a6e94f839d252307cc0eb4f9f8c6e007c2b586e30dce4a6c7cf860706d241ce5628aad152a12848394f9f8e06183439a822503ba012c7cf80af22fe03ac0c5401f8c6e41ec39a92b1003e4a44959c6750dc61b9c2a991251f2e07448db401f8cea15b42b5859b23b21b8c2a98555224a1254276849f003e3d4c8398ac4a56319d409782250ad607740eb86e3224a0ac47cf917f03154abe1ce839f01124a92956c08701120e7a955c5171ee547d639091f4a55302dc060823f1b8d4a9e952802d034e4942952c35b06ba00b27d7cfaf073e02f43ec823f03b14a8e1cf839d01121b848e2525f8aca15ac31e925ea5430eec1fc529f83ae076c076823ea53b148494c529b825e076c9288fbd002a02ba94cc4a1250d46de8db84f2819719d42a9890b2506032c2638f9d24db13cc894c0f10a99032e04386e30cea4494065912909e60294936529783f649fa8e2c72707763ebc1cf8f5786421c7a387c1ab20f612c43878715238a3d5c7d752958e021c7a949c0d10b8121761cd885d0dd14a4693e8564a253021c33a812f0ad61b8c89285550aa6131c28292552251242e337890aa51f15446c281ab0b5e143c93f85c6a51b10d4945c40909814a261ad85f10dd122fe25088bea50f44742d0500580b64012942c2af0c194a0e09785890ad94a0609792329f3f486c8b683b5039e3e7c18b83f4a4ff03341008fae9f6b147c7da527d8c7a166a93dc6ef24f30d541cd85250f75499e2c59266a4ef0b943cc87b907c949d61aa83cb073949ce1aa83cb073549c619686bc8fef1fdc3f68fa2a4df1fb43fb43a386ee0e8a936c2691e8949ae0e681b4a4d308342e75267825e15b2932c33b0569498e31f9242a4c315ac92fc12f0b35497637a925b8bee1ba292cc04924af03bc0555255814a10dc27a525383a215aa928c3a1073a0c7c169524f8ce2445a926c6e50735492e20d856aa49315442b2913b248f1024922c0510881490e31b8ab8a4830d541e3839aa47f16242b3523d8aa248ee029921d809e15aa7a7c6891e9e487291cc3550dde1ba27cfcf9f05a5373e3398dcea46f0f741cd5235a43a3f9c9175233844a07727cfc5f11f3d48c60298442a45f1a243835219853a) (ReplayFast.packedGroup 6 0x1c8c6ea53b38cee23ec30651098cda442239ec43122950a26122873d05114a8639392a09d83199c76051a1815243ba76bc6791dad449633a91248077036c01d48b98cd622e245bc485116d05e60828178920f1bbc7a54833805646823b8c05b0ee10a2e399890680cb18444198064800701ac001828a808b01143db4343a67a456219bc343066e034a9d8c0511f3205029d7c04300f54eb637886a90e3d3d2639286eb1e914eae028843ea75305849d3c35306c94e9607d901a9eaf1c7c1908f57073e044c0da53a3846a4e6a9d0c5850acd4e7e1fb939d863646ba9cdc3c50786034a9ccc72507861c7c18d88c2a72f08d41fd53959bf635240b38e32a72702f405f86b0a723033406786b0a71f197c42d86209ebf3b947508db91ebe3ada9c6c085011613ca9c5c087011616ba8fac155070542ee04380890182030c85d91f4a71303ac0575189a31207729c3c22d22354e166d685ae94d30ea453453838be209a414a835704b94e0637286dd07014dfe2f8826926fb0a5412e403980721d629bdc22d03b925261d489488d374a9434d533388764cca9bcc5510aaa0f629bbc1f903b14a6e8ec812f25511a6e7a2929b00591a46348869b05b14dd60f783d8a6e701440a253718352047c0ed4b9586b20f625a4cb4917294dbe0f981d4a69f00b40d392aea3ef0a0c9a74ebf83ba07640928ebea30f0d348c351f3a3e634548fb8cf69e9f12847a7536d886a13d28c9c4290aa615aa760c6910cbd3afe043802c9d2f4d1411f4e93810e02241d04d7f9d7e35fc7494e95a3260b426f3cecd1dca0b7c6dc4dad8116379a6d4c201073936766ce8ec11b5a0b8474b4d9d9b3a0b741718da89b3b367416f8e94a6d704b411f5369862e0c6c32f5367862e0b429b2c2bb0719393e3448e4ea59b02ec966536383ee056a74ccedd1b5e0b8c74c5361849a0b5a9afc1f7021a056270bc1f907b1379e204802c9ba303441684cf99c2e379c67c816b1ba14d761a283009c2f347c68681711c2d347e0b281671a3d4d6e18f82d8a6874d0c5105359882a12fa9abc56b0ada1b7c37385551e8a161412590dd870643741bf46c78bda1b1a8bcc0bb22f11ad619386b4834306840eb81f1022d2d265a483a716290f9e1d483e6a6ab12c42765353897a222a6f5cdeb1a294d4695385aea5374cbc09381a7022e075c0bf929a8ee738cc6a48ee51d6e1dcc73e534f9ea64cf49a753358dea4cdc3744ad795ae4cd29a7c12506c92b2e1d48acaa69b101c99e534b978a062a9a4c383268f04443745345817a02ec1ed534394da0aec56253418cc61a5c168533f824a00b299ec35106a600b2999c42926654cde1ab9336a0a30134828533b83fe064a99cc0bd017e1ad2363c6c70cbd4cde1ac802c8a8f14242a3533382764cca99acb21075e2b92999c89d06d20d44016533182760daa997cf45005a049c2b3532d83ba076c10b83d8a65702a427853299a920fac6dc5327825a0daa992c6e706fd2b3e1d483ab159d4c8e7a08b34a6433bdc77283e31cf92c661d4838c92cb0e9c4b24adb96320ebc56d4ad787560ea456b4291852207fc1be531f834a16ba98ec6ef249d0426084810b0dd14c6e05f80cf047d493e1ac837ea2ef088c8bb51fd83e60f6a549c10703b11b1e2f6866d0cc6144413a82fb0d8e2a4a85bc09d03b1369e88780d3013a23e2549c2fb0c523d6a444c5ed0cda0b1c32f8889152606ac1cf83270e3a080485d4a93a16e369a544ca930a3a2a2285bc66d058e02a413a82fe97571c6437448898bda19b4163865f0cc6022c98d91fd1b4e4c6c16385ed0cda198c32f8511175602a4444924f05fe3e147ad86270c12153427a4da7858e17b433686630cbe14446d384be876f0edc85b51fd975606ac1cf8f8523fa3dd298dc66d1ea92eae04e834305f92d7e5ff899f0afa2eaa4b4cb5f169a15f44b45319809602ba98bc68110754c5611692a0a413482461a53138afa271a988c4db0e052fe63738564974b2fe44cc857d17494c3e5fe899d0afa2ea2986d10511194c2e8bf81d69ef33de42775309835616ba983c2e307d54c1636f8564a607086c0e6914ca60316bc2e452ff817a02ec1ee52fd8bd216dc88752fb880e11728cec5350a86467297cc733045a4bde1da83f8a5eb052c71952f3a3d60d8a978d0990bd13fde33f8ff6a4ff068c93f4709a3d21c228f0c3ab207e3a1a815d02b0e0d45e605f85c8879f0f3c0d1839ca0a714dc8294f57879a3d5c1cd401f8a7a14bc069400f803e003c55c834f25d647821f2d17907c94bbe1968e26a1ef43dc325468d8bea1a3296ed25d00594af6212856aa4f7052c89e8f890ae548963989224a457052c70651eb84ce09dc01651e1801e007c6084fa384ee0da262bc0e90d720c247f04c518e4642fa411d1e11045003e007801f180e4bb45574c4fa0561c2a5cfc32d23d524ce97285c08fe302940ee4447989e314462b400f926648ac007801f257a1fc455d8aa7088e4b7454c47f1a57a003c00f8b9f1575111e54f8ab514c624fc7d187eb0fe21fd442285a12562128455b8447151d2e7e00f8933257a1cb400781ab24f61c0c36f86e70aa215641ce83a5173e089437f83fd0aee1644367870b108a20242e68c0f0a462e8a5cfc1ab073a0e943968b9f04061bfc2bb915ea57b003c95e81ab0b7d457e8af870aa5bb)) (q (ReplayFast.packedGroup 6 0x4c06100871d0cb64c02a43c06101ea034aa42c4852135462e81e918aa87b038c0364fa58a1e50f23b2c0810ec93e2e7c5828e9e6303a4189846d0009185630b86149c3702740ee4e0d825e05226b7c6f30e460f2c38f869324f135766b78d5d08da3cc26b7c46508d2359a5a2c3631f92013c0a04b418ce60d04a2b41c5838a35ba586cfa5170d2c265b083a916612b865708b45074e2c3256fcb0917120e9c5a04ad195a22b7c1d78b1c95a30eac1d48ad092e72b841d583a915a525964a4896512e525264a489569b9339f468a816f1c192d2656b8b489af705bc0ba81771b9135de6bb82e105ba35ea6bbcd7705be386a6efc841290a07146ef548587c607146f747e78f0e3502294c03701c61f9c29447e583e2056a3e9c0530889129626585290c921f943e984a48a53132c29454838812110aa40c1af0ed12dbe1d081f9073525264a4894a96cf235c0694b3b822606ca59bc0f7275d2b2e1d58aca95fb2bf459b83a716cd2bfe59d8aff074e2dba8f0c20723c151fe8f58366a8fb00540158442a8f704ec8ec5479825a47626d2c5210ba51ea619687a89b1719d4a3c48bd857622f26c3c0850112362a45ec08b010a022404380911b4a361c250819d117951e621a938ca8ef16048984d378cee34da6c4d0c701123a4c956800f07761b946c48dd6a8eb16042b35473818603041ef8d308033361400c8085004a0084008802302823afc0a25471810a022482e48f5894223d42d048719a4621c2761c08b01123b0a85cc09109ad363685886609ae739cc0b58e288ebf059c6f8419b818a03046c285830b8106660cc819b0ebd349633a91d3085a4e32675c089010e42e2674cd8d1ae5339e6748d2519ce0b746754d2585be0b84692546f87760cf41c5546d818603041c583d49baf0314061808b0112375a89cc563088534c60428089255a0e2c19e91030e020bf2691c089010e44e2674cce91a460b8c698546b8b0e4542a34c02b00520d7aa33c271264d23ee21a88fb2249496e378925a81930bfc18080c920915196014855728c750242d750ef884a12c487754618112022c8524ec98cee10ec764545f858e025ca2ec2ff28b703bc05654598be209b4892545784e20bea384c3a90e120f9aa2ac6331ef5514e2889092902726d4290898e8eaf1d5c409545181e6467a81bc4af0cb92a06550852315010cce81b8332851b0914146544f8356486a26ec4dd01e214142a4544d85520fdaa25c2b307f9512627390faa88f1d5404a544585420ad2a21c23322354e7e1128194816b03a405a50f7894243da972c3bb25ca1fec393939f254151061b986e8a87f0f4c0ad543d882a169c263543b821200b29a4c37f070607f49a4815aa8731c9c1e09102a86f0eec1fb54358d5616ba84ac015212950ce0708feca8630124059542f8b361592a16c0f3047150ae21a8564a73b145c9ce54298a2e143c87c4da983f636a239cc70309d619dc8e34261888a1604220405b80b2016c02f8d08848f03841828247006a0b74197873904c100760158023003a00548e250b5a16a1fea9c4c5850ad901060209388a84f01442b24ec18cda0b1c1cf839b0dca044c45586629ca3145c8fc4d898be63b020e2c1c51ca236229d2c08906424e920e2c1c51b114c96188828e9db312c420c4b1f8dbe4c92570cb8d163e0ebc57040058a0600126f1c5170d5d1ffe19082d88c973b643ff864a9bb7141c22f47a99e820e9c3d44d739ae6378c0e08dda9b13364c0df8d889ca3070c72851f9864e1ac23bad1f902ee05ac719419f8eea067aa12c027027d508e0128440a84300c4049505b8062416a245c48b0bd1507e2f6866926d2413aa0ec25905a1396e2878e5aa83700c442554198baa07fc2b3855502b5505e2cf81b4a82b0b7c182832ea82718249f44e0b84b23e820f2c1e51c151b4638184e50da203f42a4447f88fe425aa08c0bb019e1522a07c1b3281b004ca01540b8052004c3358669088150260fd81b2a80f07fc0af437786ee0fd2a02c08100fe361a05ac3090169500e0148440a80300ac014835f20794ffe1828332a7fb3ac41b78ef0940319b402b49dd8c86409248bca01122e083c4ee53fb81e607c411f53f98e5617a29fbd29f03e2075a9b1c10d26c52dfe0218144940f03cc11f49e582be057405d801300f526de286840f08c1247e48f8b7f12e608244f2491f923e281c10389b6923f083c106891ea7eb102495353cf8cd24f3a9f9d02505694fc633982faa7df12d42d753ed876e223482483f6a7d704d41b5452989f214a29f4c05305094f9e99e802d02420d927b5c6f3069a45648678fc90e4e0f047db804f07023dac1fc53e58a1e12fa9f1c13b22754f863359154a5d70d3497553df9e8a15929eec21d27b70efc1fa53d98fbe210a811c22507e9405681183a70eef1ddc80a838ea0df41bc32553d780a636b215fc2cd057e003a7fcc1ef010e03ec7fc53d583de06ca7f7c1f31fdd4f4e0e881b48ebb01643ae425b85aa0b4412d865ca7a30fc43814c918cb632429e7c5ed0cbd4f36349865ea797162c80453c99d6e0dbc77b53c78be644223a0c7410e154f161aa8382a78747a41f340658a06091403253c1891e166a9dfc65b09814ef60ce85a2a47f04bc91f53bb8b1244ea309c67d0c251cf62c4873ca7731b9436e8382a76f34b43088d42a76b) (q (ReplayFast.packedGroup 6 0x528606780d1018a4a9499b83d4a91b048c099802ca8df17cca8c5465a0fe54f2698d46f1a6151262589464a82b036ca0a54219a464b92866c1f5219922b6066929289ff13fc45646cb81fa1b2a79ac72d1e6942be39190aea7e307c4a504d899bba3622728c71d1ca10d161a293f0a7f705f49fd4fef86323fba648c51119214f3633393cca177009485d535d8ce64d72a02c1d329cd125e24b94daa6830734a7441f780fa50120ddc1f703753d5e07894489067009441943cd879a3d5a022c06100894976333934098af13f462b428b8b0a0a2a478c01311e1347e0b48d1ea177004485d518186ae49722eec6710bb943ee203948ca12f3dec84b84f08f97197433185150f95373607690fa803703b400d45ab8b5637323dbc04f0f6d3cbe09f814300a2452a796c02902b9358616f94209abf0acc7724d5d809a102427084408e9f14143a74d5b87de1c0a049c0db2302024a281c3130a051dae36f876a9ab335646ae846f08d6119c6ad4d599ac2356423a84711abd356679684771ab135866b08f2e90ab215478349df8dba1b94a70496d8e5a544248cc9190412083c4ef4919923225b2898c58922613ece1d38fb2aa7b1504007513da27a457493445a98dce16a47c8553b82963922a9cc3472a6f08a41fe474182961d028f4c587229d417e7b185090176171a562c1f520bd1d061d78740853f0a7c12e4ab5958a18ec55a502f875240bc8f4870aaa6b160c2b355338b0654c4483815b020a04442b355319ada42b42b351618e66458488f552f88461592a96c585221554ae14c829d0d5d439e379927506aa0f2c87355298bd64492a93c29d06f9549634188229e6b1bb437f4d619ac23cd2908c677067a4842a60c7312981548e1918f3f07354e16373835506ae06cc9c24c77887a110c02684f098e33b3c6dd82df1dcd31be6378c710d1231d2637c6810d0631ba639cc7318f219fc63b4d739ae634faa90ce7f1c6a05ac6a548358cea12c421384f28d97142c36545038a06184441a551fa7ce54760988fc8aa3716ec06955198d3e43e4332866d10b550fe379837f287e0e0a5f9c5f30bee0b625d0c4b5286a15640a08051009222e24c9c6630cba0c84359482390461aea4bbc9771742264c2be8bf2a273158c7104e198bc620f26bcc051227135de70c8d771af1545e07c823eaa2b0b3c12e551383564942517c3a9145d399e7338e1f02d634b28a9c2b506470c8c1504fcd83f20f723bbc19d040e0e9c3bb8fcc8b9f3f348a985ceaa230d8c37086fe947728f431d8a3aaa1f1bac429550d8082062aa85c3c1204d54261dd94caa93b19a4a4e54378e4e50da51cd5091472190c52455098af229123e3d1c30b161f1aa83c3a90e15428e83b90a2aa0b12542a2421182d60842a81d4c90bfa3ea400a813eaa03154425a94350ad5532e39383f907ee4e769ce871ea69b1eac1c751958a1e532a033c0672699140628091949c7b238c71e4e2180a2466c2214e19811a35dc70c82e31c4153fe04682df1afd53f68688458a9f700540138140a9f30c8c85e5221817a4882a7bc051215553d607680b0a9e701348554b239646083c58b4b59874e0ebc5ac54f18a0a12faa77c1d90092075aa3fc0b7018208f27efc2bb24c11eb609a85670dce154c2aa947e871b19343d6838c8d6b3f7c35a839aa9db19b48aa52dd869a461c96e54eb820e06d2a74c10703de06d2a73c0ed29cb012405654e386a60572a70d0d108b93d06318859a9d071cbc8a34add923e08ec73e4a9d959e2b723f9c7f30b412a065408a9c8e8f198c17f85111d050fa61d38f410e8e0fa2417c51f105d458e3359162a9bf00ac16882d706420e1aa6ec5fb1cd9536e0c38b36a9b319b416382fea9af148435d517b8ce609cc8bd50af8d261c7a34bc697215d535699e8368a9a710dc2b554d1a19e013c7e454cf84e2433aa66c6790601409e1a690cf204e0fdaa65c409098d53260148017027d46b6045850f2359531e38083f6a72b0c543cb52e39c6237e40b38d469b9b07ec9714b9586aa2e520bad395298e37340ba8d04a98f05bc0b48cf6a98b0aa41fa54c385761134763511f8e66447aa60c34507ed35866ae84731ac152fe9128644a97b17cc2f68644a4531cb4a2692289fc301f418282df1fc11d9633986790a910c2e18587649b9303f47b147758eea3722a5dc67f0d7552e61aa8f9ea96f19dc30654b58cda1972985c59b0acd4c26985818a9f3f4c246d48f9ea9671b841b254b18402171aa57c66d058e198aa56c02d0bf60b3c7364e71827a48f489a4e6d896a432a734c207065a39b473886491cd152ae0168f45257952a6380926b89da13cc07880aa9d2b07bc74a8fbf020e49aa9e9c0a5086e13ca995c679265546ce37286dd06fd259619391b292b3041c9e94949929225941d583af12b10a26080836f05114dbe0fc936ea32b100c8ca54a7850e1acc2888662a94b12bc7f6c66b21f13fae0a78feb1fd950f601b84732879528e30c91a8a94305fc0ad47838d863eaa3a7c4d90a91098e1228035287a098c3c1874ea93f1f3c1fa549d8bda1832a4dc609056952663368300a03703f480d54978cb61ffaa4ac509292717542e047178e2e1ba280dc31b2035524600b807a8d971b2c2a6548f84b20b62241c4831bb55236208856aa917038c3ae548983fa05829a3c10f268d) (ReplayFast.packedGroup 6 0x43f600390fca21f001c887500d800e403247ec00711f93dd60038f74a0af001c82b504f800e413a40fc007103d3d4e0038f5281a7001c0694533800e14ca016c00700593d160038f44901f205c40746db855e1b6aaecc34f0dd60f2c1c055d7869e36a2aeac1ab24e9574e93a9363070157461a79156a5fb001c39292fcab9f3dec31055cd8e46451aae5c2bb07193fe600380a922d623bc8d08ff903b5572633c9154ab8f1b8437283512b8b42bc7d093cc8fff0b643ff831f0e3d4e3e2f9938eab871c842a055c18e4e1502a85c6f32a1523e611685b911f156fe33c80a905fd432618f825b0b4e382a82ed0c920ba4f32a9bc00729960f148ff83372a6d55ae00386f32ad556f67c083fc88fb001c39385b71eaa08b423e94ef03b24e6c8b983faab771bac7d8556d800e47fc1a3956cab7317cc34f8664a95b194c38150a3884a10dca56409b800e4fbc0d884b50cce0e5c85186611eea14fc04d84f0a49b0b1c92694ae994710ec651856aab6f02cc44080490ad556d6059888100965272ad9d36901de0d2aad8d5b1072e4fbaad8c66b096a39b433085f3213d56be28b85c6a95b001c22093ef036252b2ad6c6e920ef001c83b556782424bce00392f2a9af001c13391eb0bf238ea9f2c23d0ec541762fc93e4813b027482e4c7398e6559a416c82d29ad56ae33687028e8b1f5c25445d38e8a174aad4d37503b9569e0f781cd046d569621285649fd703847f5533f800e04dc99f55a3804e0b0c9ba5347a68e056a3d3c7330f4d56868b981dcab3f0abc867400586260012acec401083d566e2008064ab331ccc11983f8ab2f09fc18055958cea3d52ac9c66b1ea921e643c8364a01f1ccc80755918e4e0f7a925c13b2495443609d8879221954268a3800ea79319b432f4e8b88d23a2a962c34f12614ae62cf84bea4974434480c6e70ad51ebe05781d4800f1ebc00389008f5f18f431d87aea16f04ec2b650a1812e0f6a6f2c0a92999240e39292c491ff4f2471948cf82761f862b587dd8dce0d923b0c5850ac9001e31d8643000e233a389ccfb08d2384a26bc5f30d3e43ca23ec229216d112e16783a0875b014495c42e78cda0b1c891839f0dca0d5410087030e26442215cc5511e8d07b61dd92ad2a11053637894bd0d3e428431040459f6e0dac4588de506a6162c022890123d50116436836b04ee3edc37392bd2b2202cc1ff88b10b1616242c2857704be3f240228163160e23fc4818c4b17d630bc52b8bc114160244643924b029906660ce80ca829b024428e84d70fba1f843e6879b08fa11e417482e700660bac225830501c20ae43a6876103320eb4102814d03d947fe9cd94ca9bcb04d47e48870916304d47db88798dce159a429c2a723fd018e32e866306425072022cfb70dce04d42b5813506d6014c7dc8fc910f23edc37083530dce3794031802d000e0112031cfb70dc2214c7dc8429167d0116016804500c622c42c48190ab2304d47e4929d044a0774a86d17f2a19563e09a886c9bcb0d447db41bf837e070c0e08de4837f321c0df8d989bff021c6ff535989fa02d215ec6b901d20af26d5d3591b6e03a46d5535981b603747714d8f80fa020c6c7500580fe40122d3c5a70a1e4d62252c6b901d21292627c19d189d56360608d2307b5192e340864aab1716042b64e479e8a15aa712ce250b8138f671483e31c4d38ee3748e398ab2155c0164e379e2a1ae47724d81874e275a471c8e31c7a36042688e469c4b1724392871e903738ec71b8e25103638e2799c4fb09fa13e479955898d023caaac3c0f907da0d2aac2c1f50bd1560e2f6954d132523d633f88f4a87752bc28891089ca717b4aaf4e0f8a861b6a674c44d19d138162cd924883d319b42fd82c50cbd07960f281e703c607ac72941e583ca07840f48e0e83cb079470253bf8baa15123afc75f1a7d4176163905c9f6b216c7f2837e944714449df4a1f8ab2045a3e8c0890fa128760fc83951675001606b8004943302ec067854c92630eec1cd406180c2010ca1d4923925a24c449589271f6a248a50aca23143a287c50a8fb5143156067df8fc907ad55fe2fc84bd0cc955f602182b1216555ee1eb92a5229955e63798382aaef1ccc1fb55758c86165a063cb3b29d2031ca24933caae700cc06f817100d555c6158836a8ec302041828760aadf03f42a64c73977615ec4c24c6f98de31caab6c733298e4e8c1fe556b8782532a384c2070e1155a616393cea07f1b9c2a9855523d6443271fd03f1c7d559e4d38bb30afe30a2ab2c4f1023a13b2ab1c0a90cf246daab0d4c9106d557e13a94b6a6fb0b142fd937caabb01d415a555b896a3fb2aacd4fd0c41555ea1586e3224955562c49150a977148ca5d4fff8a421afa3c4c03b1ffe1e22595cacb1655554e285854caaa31a7c87c54238022508a679c511097d05b60b68cf29ae335c443b554f804204fa0a3c029002e051aaa6c6a321f109ce13282730059552e1d3838eaa9308341f355479dea3b7435c8ef8aa8b2cec7d681b2aa8708343845541890218325bccdf11ce605947144a038552094c17c49b1a81a518a48cc91916f2280c10389b093d326cc4b7820d1235276648889d9041e27a2a9fc6ad05692b7e79f82a1064a4f3a568cad115bd54f637086e7291d54660879488a9d3044c0dc54e7875e1c2aa6dc6291571))))) (q (q (q (ReplayFast.packedGroup 6 0x1bac5d18243280a08a409d8563033647fc28782f194fa0af615e82f1099a132c6d842f19dfa13446da42bd9b6e3c342678efe848705345928ba308fa1b345d18b25029a543c23e85550aa2369c812885d0aa61b8c2c1854523b21c9c38183e1045208649f8893307860fb49cd850f12fa4b8c38e82430cf602bc332801505a1090e0de82db01460bdc178802d04860af463f80e3118637dc6f68def1bfa19243c942bd9c5e389c71a8e1d057a388a461c101006601b40b3900088fb1c9c381856b08fa077402684dfa2e60ff223ec56b281a21742c191d9045211f40ed86eb26ea16ec8ff447d843208a437587270e0635740269039039e16bc2208933207a0f041b59468829b2c945d187270e060534335847d2616137c2b094031f4a3d9427744df9eba2e8c592814d08fa04e498584df03b2371c09388c30e4e41cc212802d04aa07ec1ec85bb08b24f8c38f83fb06360d1c06953e38e3a191434690f289bf3d7426f5399878251b49cd44df97462c940a6847d027204ecae0908921c64c2c097812711861c9c38183e1037a166c6399073084a137c2d78f7301a23df428b82550e3e561c7af530b97462c940a6847d024e230c09c8085013e4c2c36f86e31e8a532c9cc8b24a6171c9c38184eb20e5230e3938703045a230c0ec92338b6623562dc83d89187377404f85b70b72034c9cd8339118511f6393870308fa2354393870308fa15442aa8da709d615b42cd82250d9b1b340eb4da7ab52076a46ac5670ad6166c275923288fb08b49bd826183ae13ac366856a829b2e8c592847d0e4e1c0c33d82610aa6169c322946f029909861308ba3164a11f446a812f0b3604ec83994231b4e3d74af24da7aad62c9246ac85d0b3608940eb86cd044a0774393856b1faa471a42ed13b0ace15b42aa85530882578c02695a888fb3d745d1885d0aa2369c097847d04c22c942cd94392bc921765d18da702720984592885d0dc64c2c46a8f4527c6500e36681d8a7c71c9c114939925574aac38f5399a736144c38e8645052e43ca985cb250e4e1c0ca02930a90bb2e8c6d3812f08fa0984592885d0b3657943be85171ee617040fd81d890bb2e8c130808510ba41ca6d3c261164a2e8c39387031b4e1b7c2b3859b044a077417a871b07f5369e23e8b2517461c9c38182611b4e154489d856b0b3608940ee80a305ea11041fd83c12801369e59287270e06369c11281dd26170bd41fe4da784c22e8caf391d910ba076c0ee940d26e9217623e8b2501461104ab5940088fb2e8c130813b2b1e217423e86df261521762cd93e288fb2e8c09d8b250e4e11f40ed81dd03de4dd48c695db113911f65d18b2502761c9c38182f706d509865928ba304c23d7423e476d87b2076223ec85d0e4e1c0c33d822d08fa049c09c85b30b721db41ec855f03b245042f4476d8b72377483b87270e064e64116941d0dd21db4a34918d0782369a3b6cddd20ee08b42db85b90eda463438e8da783b245cc46148f99c2e076242ec13b296611f63938703273216dc2d985b9280509865d18b250e4e1c0c23e82611bba08b4393885d0b660fec2db85b90786369a130cf5d04c111f66ee83c1118616dc2dc833684c357ac130847d0b6623e223ecddd03a211f2130c22d0e4e1c0c9bd81d701460bd41fd83c526f215aca008260abd7377411687270e0604ec9bd8e1b05ea0fecaf4c5b727352c965d18b2525da2a12af3c59b0ad9239e09d910d0ada159c02988e6abcb159c2b2813928021102592ca8517821c845d192eb0e0657943e38b2516a22edc5738bad12fa0dc61d3820f06e1579609d85832a6a44342b6855300a6110427586cd03b5578e1d68440abc30a5c84355df832a064410b8160a65b02a499653f7a6c64fda984c2b12611556637186e72ab1500e38191d92806443c9bc81d6abbb3dbc81281dca52307e494854038ace15ac2ec81dd03ae13ac026940307b1576ea3d813b0a8209f413592dba5b6001aa8dc0ab09dd4bf6a7d8368a09f0eec95692c50ed250dc9508fbf062e0874117951b268141361a3904c90bb1c9c82785e90b6e02f42a4435d90ca06d41ae885ca09f4bf42dc904e9c8f03bc0584d9b8122366a003c0071c8d1f4600387d09bff001c6ff51ff800e47fa71dc0071c7538e60038e3883db001c0f647b7800e1eda81fc007207d4e76003939c84e7001c139548d800e5232abdc0072af5528600394a08f97001c3e5551b800e546a972c00725c94e160039384aa3f001ca8f5161800e4582a65c00729951eb600387aca9ab001ca6a51ad800e46b2346c0070d194b7600392dc8d2f001c34b4ffb800e3fea8c5c00723154f5e00393d6a037001c80d4965800e2592a55c00729554cd60039334a223001c8884b67800e2d9a826c007209942d600390b4a843001ca10541f800e507a9efc00727bd4e9600393a4a38b001c8e24337800e0cda9cdc00727354e8e00393a28687001c1a153ed800e4fb29f3c00727cd4d3e003934ea2ef001c8bb469b800e1a6a6d6c0071b594d5e00393569d7f001c75f51f7800e47da1dbc007076d4cbe003932ea67b001c99e5333800e4cca00fc007003d4676003919ca66f001c99b4da7800e369a29cc0070a7147ae00391eaa54b001c95252af800e4aba824c007209120ce0038832a35f001c8d75191800e4642145c0070515) (ReplayFast.packedGroup 6 0x16dc9d15567aace3efab1fc2332b3258f63b181fd032546e613b91b8ac770b0c12e502d8e6640b2b1cc33d19fd58de3408c60ac6b38a40b78d3eaa5f3d14a97813f005a108c003552f8b12159c2c4952f291922360d3802c8ed31da444681a3057e034ab19c1af0b5d2b866d4914c92e725cc5705631a54250dcb17c1f5208d58b650e81f92c5705241b256298276233c1b296278866108c99e466f8cde445ab12d62304ee099cb10562386c60dac09b933cac434cfc99e8364ac3f01e409a8589032a06440f8823c9f9b0d3c7bf961d1f9a3e5ab0ec34f1efe44141cd53bb826a4eea97ec35125f90bf617e82faac3709bc7a256198276464c88685671ea715547a95617aa6e44ea1aec7330de20eec95185b30e3e07ec1ae561584f24c9ab09c42906a24382b08c27927d55436097822503ba54340eb560f83f6171a986c67520f90ee606683b9261906b671c81ad0b5d4e8ea6591ff27463f4a684d159025a3422b06c18507f1582e214932eac1346cc9a35607817e0d2a8a0d14103b158169e790a50d4a12fa9cbc10902810cde19b9396ac07012c02781dca76b45dc0ee469d87a21a749da55ed885257b2b00c5552bed57fe05f80aaabfb09e486755fb867a403aafcc6771ea957de13d826900594a0e7a29282abeb0ef41be55f382164dcaacbc6772b2d57c62f785f121c157be05e80d10a9557b62f5843b27c557ae9c99552a50752349d0521788624a0a4d7c3bf02ae0df248bc917040e08344d742fda42e0bf2af3c43b222157966a48dfb02e239f2af1d27d0b8d14fe29f853101a5576e05f80cf047957667d48108aba724544c580911251573e9599564ab770ed491255a9802602baacec50f2a6d566e10c81a51175563e10c83f88913159c244856a84b7096c33055618b0a40b2a9bc551286953ce9498382a9673d1437452b381764acaa1ec04d03b9509e2a886e8a807010c2b553e39e8a4cd29cec17f07052fce18f8bf2a6970f44069530b878e0f240694833802e20ca949c34d02b604141b250e1827a438293cd26f0ace1594212948ca4df154c7a2948d086e15b291ec5c703f616ba90cc09f01a547d627694f309e1478ea1385669f2715447c951c1820e06e28dfc5170ef9444e2199112a2c304a472150e1825200b2864c34707e9417637a829d2002547496e500186b247d250fc1a9143d3e968d3812700593e4e91e90889e1b049c0034efd8796574a73cc3b524311b3637983cb0d9a439a733c68d1c75399608283829c8747ac867481f869a3f2440f83629c6f08d47e94e15869e0d8c13b8f971f7e37de08381409bdf12cca544de39c6e3c426e3c3af189d34261a98d089a1f07cc7ec82389a1712f432e4d09844e07741988d1b00824d2a683d47b207d340609d947b1a01340e05481d89a0340fc2b34bcd867a4fcc5e64cff8e66478a5acc22d1bba4582595c22703ae06ec0c74aef8d421a8c0694acb95962bbc56c4b17806a212a577cacb16b22c5a565cb2b074e2b2c5774cfdab9e43e2641d561254d31fe15d839084b3096416b4b25879657649b1876891a3083434cc09119110986349866704c242ba2d2c4cf0d310196032863f17810e46250819d07221692461cc7b2a111fa63918c7a8f5b16143d6478589424702130d0c920b901965d18bc104c240242c185770f0a543c03289eb12fa2edc5d687e91fa121760ce926e8f0b1e141304793a012066cab5478591a255ac57347519bc61c7a022c135008909865e0826120111cee7a285668d9b535c93c426184c22d42294c2072455098603289eb17462f042c18bb7041a098465543e9865a0fa226fc11729a600b2252c4cf094a1fea267c20125260f52252c71d1bc60334499447d817a438220fc335067e034a130c065174609845e044038cf641f2130c58b0b0608ea121c0bf019e08da0a6c7d10e3d0196592806507764ab49728bc080cb2c940a680652b7502d689d85670aaa369a032c14d164a2e8c12187270b0602d42b1826100ca07642d584ef1b920ff2036cd7d1c3a0b84711406597462c940a6950f016a04ec1308dc70486572409c86eb0abe42242b1812709921c9c381809f09c613a4812903307fa0fe48ff871d0a260aa44be806d00ca399ca908d431a82566c693406582d61e1c73c8e651cee39fc733840300c901b60368d091a16343c67e8cff080a0192036c787006e107c3c28751287a01b406f8e1484c302d40a68b251746090c37585632a1e08a410c83851eca066c277850f23fd02d61218b2517461c9c38180b504c2077205acba3164a1c9c0a686eb048647642c195c927c21324a87870307c206f41148219099611f437185510aaa15749bc93471266369c7f2939909c613a481284f712fa4b8c7c9871d00b612942678d111a76352c03f81e70169133e07188c31bfa37bc6f98df70d7214a2252c4cf1a0e34246818d0b1a1e340420284a4899f320c071806d0e961cec715841f883e56742018e4289971c9c1f6939c88fb2e8c592814d23b208a412187270e0615ac27581db0dd608649f091ff0b76369c8c691bf0dd1090e592814d0dd63ec45d18b25029a090c23e8dc70272049c37587270e06160c2af84cb03b20fe41e18e170b561c742dd95370cf65074266d0770cc9132e5d1824308fa04e4592872709be1c0a23ec14d20122c941168545029a)) (q (ReplayFast.packedGroup 6 0x3c442a284e522a90c4e396896d1f621b841b28ba502622e9c0b183331faa09c415782a701560c4a199c57917f50c4e78a8d491dca3adc6dc831301c20ccc862505b8e5a416c86795f11f914276ab790c107f9416e96e909c842b037c0f18dbb20b60852223c44719a14276396909d1f7e3dfcaf8c1851fb9481690284651a813ff60688ffca13b1cb4964960d21394b2610094b101a20f7a35fd2c90d7d4b7696e863b180d4b7696e863b181d4b7631d872d00ca148c7ea8f631999482673081c11b6d30ce55a89c5986627127b4c36306ca013c7b451d584420fe2836cac51cfd389e63795f0986718f43218c64938b5a4c4e280451866307a6bccfbf06d658b480881c49867389c2c588b0961f3c045879058974b060c8ea4b0f8562376c506cd4908d23c224e2d693138a48242bb969b17492716b4989c514192ba60288d7900520502506c90915d2283460f8f5517f2191483696510cf6159c2b2842522c22c3a5fcc6070c0a2f465fc8362961f271c5888c35274e4bd2506cbcf141a271c63a8c530a4608247888baf1cf92ba64848599161e2ba48678fc929a2157c09492dd1eaa181c3224b0f9622271c61a93a72d452ba66298bcf18ea28344e382092d3a32aa4e2cae92d3e30cc4e293a72d462c3a5d7cf8321812ba65e8872d15d2433c381860717792ba64c08baf274e2ba4b51c14b19392f465e8969f8dde0d34867872d204e0efc15394f2ac63429c20c4bd1ad3e18ec5e8886f1c4d2f465e896310716311c318872d0a465a7466683fd21ea42d2b4fc63b0e5a2f44b4f96a19efe0abc56283fcad3f311c291969d07fa0fe48b48a1919995a767c190c10a46333213fd1d704fe59deb3b836aad330cf443695d104e2515c8594bd18e5a5a644b690090dfe1b843768365050e3c54b4d88610da71b4c5e8569b8e5a1bfc37083650dbe25b47e1856502521c0c304887110de099cb2a84250cf52186027814100521174784863b0562110c43056998b06389e31d8c0c8d7338d471886b91c4d5a5e86796959f920d343778b45020a4a32b49cb910c762e0ab48c43b027244da7c6c8fb1b1610d433a9193236e012c0039459015602fc07884c71f39095e392842b04ae45442a08f8cad1f443ca774c3f937a3fdc4dc4a099412067461f43858aa20e1420485aead1b06a40164a8d80ca2a32b43cff5015614f42f4562b864a1c7aa6acd8b11f644940918133222144fe13c913f226543ae1b4887504fe475c1b181312d0d3d4e6c581351ea540ee47d843528b20a04003436984fe19e41b490eb0dca40ea875c27f10ea0da4a6a86e51dad414e875962a8daf3c4436b8ee49f1b14dc39290531fea060c2d98f8d09dd49be6c5945924de50aa7c6cf8d09395a2e21a91369ea710d45bb92bd1ea615aab44c3a116de53aab43c42726794d46b0c8364870b15449a842578e4a45448a78257085614dc2a995850bd20e147bc5685896216bab41c43522955a06214933cacff05748f9567d91f64494b3dc139024e4442b29c8ef1b5a4caab08c62904ea19dc31e91e6abb357640a04a418a462902af8c2871e2919ce2918be486830d0433991e6a7e73cfc15a47af82be45fc83a80bb03e21eba843cf450586421a141c2790505479e17d83011e7e4fca0d0c15d02be043c0d04b77a24a362caf888fa863b58448f3831d16ed58a622e84110ac958663739652aacf16145ac5399869e559a684c87b1a114cce1dd93989c1f1cbc7074d6181ae3582141d33328f60a0aaf9d47b2c51561ea3d9618aac31584af955198e6655829c2c7272a15433618c95869b1f03ec8664bc380ca2f0a03fc07f1b1d0dd61ba9518a57b154c95e47478e8e197a144c05d05113f861ac938481b7036c7f04b45869a2d12980c51726014fb669193ec879b03341e654ff865653faa2fc66d28bd1ce607687388d8f19b4363541fa8c2507a8e2d2ad238947de8fb9622ac23276c48a820f13fd21864308d48808b58440225679855e403ab22c13b225e51ec81f93872c8959de02890b2a74f41d49d3815ca0db574419e886d04e218cca2b90b310df21b409e95d1067a41b44375333a8f64ccab3ac6df2ab159ce14d8335056932be33c80a1195d48de5b79236a8af01240218a03056921be19e886d04e24cc409e886f1406094c05680ed256a515ab38c67904e221b48ab83512b3a42cc053966f860259b6a9e82feab3b56fc6f2953d866a0b62836c27120da094c437d15704e20ad4812807b10de02f4a9e44c1aa6e5674260566ba07a11160288444acc71bc4b3156698dd240f42b093aaaccf1b9c2aa85532ccb47ac1b3503fa07e4af4b1250abac76476a052c0a500a93e8ea7b8fa32155598e34694b2ab1b030cac65293869a1bd414e837f070607f49495661826a3f22b2fc54d09dd597613b805106d5596e37392bd2ca55966a3d9625084a233ab2bc4eb03b9595687091eb06d5594e1a890e129a64cf2925d33d2495594637385552c9f154c979563b8866108c8708f4528e9586e1168a9326f50a5e14b963a9db317d422a84210aae3b62acdc0bb2b35492e9f3802725e50a0e09d924b0ad60a0cb0d564d83564532b25c1db263637fab24c7252745591e1009168ac8b403c19e91718cf63d52179d60305e645c2b21c68d284d59060ae90750aaa159a845c15f211607c41fc53a38de2) (q (ReplayFast.packedGroup 6 0x11b46cb49618a461afa1dcc21506260ee2464c67b24ae13ba3c9c56312be44bc33d46b9a33e01ec09e836a88ff1ccc71b43b98f261ccc1dc82b1056656f41b543b9808a21bc3c987330e06232428c89971bb65214283847f0d72186430e80250aa6461c87d90d12ada25842f183b9274e0d841fc83a51346269ca90868118722c544cf8a5e934f272c4d2c6811045268e4e48c3714ba2c4c4cfc14b00d9265e39987030baa2fe46a48f090cf611a42728f0091931e4c399870311922fe46a48f110c8a11b435c8f0891931e4c3998703008a21bc46488551ef62584277867b12f318a485349618e660214b28856b027a3fd47e980aa9193158c3028fbf1f9219ec1c5895e90ab215490288c91a8d257e2b1895d884a4d423c9c0450f2615fe4ae857f0af2269a4aec9b50afa30a2474d6510aca159c212812911bf5864979486990d2351c2358d4290d311bc4344793808a166c6674741886a151235cc04510de3dec30c861d1e1e3c543248ecd0773022443096510dd20d3c12c43338a8a3562189c045062615dcb4d43138e5a0114199831307721bfc80486ed050e3c5436a86b887730ccc31889f907711ae65dc8bd5130627b41048bc720d90ee614380452d3e21c41dc88e917aa260c5758bb10e822c9a199c0450b065a6a189c72d062625b437f90090dda0a1c1588f15054e0abc6a48b0f06663adc7728f3125f63c22189c3130d710ee6022886f0c760d3c7bf8fbf1f2e0ee413b82670252158ca75965522aa19ec82f84b109de4acc05546b9808a1ae456288ca8d730114396969f2d424b22189c313008a1e4c9d3872d0dd65084318863b10de21c485394cb2ca20f0c46f86b9185619fc66886af0a1e3e0c1fe82b3055e25748f946b98dd6532c7f286310d72257c0a58e511e163b3c2268ad3057628a24afce511c691ae6318867f0d72052c58146b98cfa1baca65872d1c461924717850f213a4e6c1a386b891bf1bac3c9887129960e94318804510de18ec1899421101e237a4aec13d0ac60d8c99e892d8dca1062430c6e50bea17dc1f8d0e106c90c4e0228793274e1baca1086310c7621bc43894cb1fca0c4c8538c2d10c2052c7118e2d089a0fc2430cad51616530c51543f196862962189c9a512c224b44e082bb089a429c7634215842a0c4c39983f10aee4c3c3bd896d274e1bfc80486e10dda2d7c1b28287009e0504014845d056221845e38e351e16352c2b7816f12f1218660b8a391a950fc618983f110c22ea24adc98517664e9c97a8aec90c3218418983f10b321ccc713895b069a1bd481383bf053a53ca4add3a7124f249c719494f82962c1a493c99d124b2ff40a58afa90c30c4c1f8873310c25924a85887090c316643228279225e42cc00b80510086117442cca0d1e010fc6318886110b20fc414388e98daa3342430c85907e25a6470a86312d2e4e9c4748861124a2bcc5ff8b2f075e28f2492c14b132d21861438861183638d2474d6991c2a267c4a7895b075e249242cc85913f1237e4d1892711d22572407cc3f125226e4407895e90b31baca1083f110b22cbc46f94cb074a28f6318969917ee23a4522485987e22164b4b93a70dd65084b4b86310c7621c4b4c94cb1fca265c0a58e23144f2cc415d8a46932f2bdc5668a271fee203e4078fde90b31baca10885912b6532c1d289258c625a644cb892511d319fcae543f187e25a5c47449f98c760192474cbfb184a266c9d38af9029618c4430c287182e38d21f8d697274e1baca1089f913362be45fd88e91666052ca65962d1c1206742d98c0286270c4c51e886117520c4c51e886112ee16541f88dc907ea39f46f186811e2a0c6c80c4dc98b2a25dc7c190c11ed50fc64bb859520b639f41f683f11b91416e4bb85951bc61a0478a95eb1ed73c442918c089bc7272c62c8209142137261fe8f8323f242746f1486192ee165439686ff2a221b843768365050e218436a8f14947b0c4c61189770b2a1cb437f95110dc21bb41b2828710c23c5445bcbc717a90c4e4bb85950e4e0c4c45b8a3d2c5e0fe251ec59512ee0c4c80483c507820fb40af8e7d1c6635e451e8ba89af3269c614820913f928f651e85231b923c4251ec9b502962c0245bc72707ee0ff47c1909d1ca2378a189d0091392243461b956b274e4bd458942158626085467f9599174a22dc82d83a5065628f245bccff2b320c647b583c52c7e21c42db9486842b0c4c45b8ba5042a309e3148c10947b309c3408828842b33fc11985cb18de0a1c73f86452b2a44bc0b18131030e05eca2d8d4b042a38d245bcba52b3233fc3998233209e22dc03289ef16524c349008d79173a28f47f2813105760244a2d8da0916f413c7b58ba5182222dc399920107164e8a45bcba517fa2e941198cff2b32416c82783c520a6304498683190e6622dc8d490f50d5e02fc90091b9225e02ac0c38deb13f62f6c28f9208916f30645ed867f089a147c78588b71e254b7615d8a48a0b7308c5d2ccff0e66241c2c79511055a58fa189c31317493e569c895ae974f14745f74ba58b26111e7de8cce8627416c8048f35050e0c4c2234a3988ea11bc78192fb1e150c4e396905b12da3ec43708365174a402479a828706262e9c36a8f1502623f5413882af015628e41fb8f9518e12e9e4b690090a460ccc2bc8bf717fe19fc41d4333961e) (ReplayFast.packedGroup 6 0x14d43608bc1116e09bc9898c3484df016c5148d131a7233c469e826f1a1922de4348a29116d31ce030834d008a21742b286df0dc60a9c9a4485d842a092c2ec911a84df079c06d424b8fba0184125805318e62f4413787dd18e62f4403082150496014c42e88e922e131ce125860900c2092c3ee821500a62174399877b008a18aa51cc29d147121762b18fc906ca2f4499e895f1eaa10a433d424b80c208543ee885d0aca092cb288bd19a460e2a125c7330aca1b7c2a986e322961f841b08129027a01149c29349204e092c1df8f7d0b91271616982d7017a033406893ec90bb018410a82790b060fbc3f08361025204f43228267107b283442a8bc08c6b404480f462b8c8a0a9c51c43ef8e66178c7ee42158fba01840228215219e0d8c7bf836b06a20e2c09e83f107de18ac2049537222e1cc436783fd1f063dca315c21506c60fbc31586e70aca0182315c0610e62433c7bf80450b3618ac31a915521321b3c6b283f7214e1b56687885500c90fbe030821506c60d441b5813d0fba433c7bf838b07e20b5c02293a70daa158c2049613084a25b4a9b867b016615fc381883d1b3a0fbc1f982a911fe1dd44aa483d925e293c5168a33149621744e746d5842a1b545e880608d7f0af457844db8a421afa189c545213a136c2838418842b018410a911b008a48944e287310626166c2bf90bf1f0620f413c8bc1008a07cc11c80b704ce09dc1f8840710c528a67558f10938b018410a911b008a48940f98239016e5944a1783138c7e085610a83131c3d26366ed84db0831085613c86d51e6a2f0403080450daa3cd410a857f8afe31ca437c5651b163d12137c26f08520fc23eec061008a21ba36ac061008a166c189c06107c20c4c4e246d38daa1b4a2edcf8307f90fc699e83f08ad31474291898c87731f742b4421587c20ee44e240618bb638d41b583630dca010c10a86e1272e433c7bf8f81145221c41a880611d6212e48ff82b307ea33fca584eb18bb63ac471a836b06c61b9410a86e11efe3e0437380630e02512a758ce3506d6176c1b186e500861b849cb90cf1efe3e0419e963907ea0ff439392c89c6b0ac42ed4e01811612cc92548cb876e3e8433186650e0225941fe45db842a3aec2ed88cb042a3ac470090cf25fa59dc5d2949d0c893806465821504f209dc13382711ed638045d14e1f84f21912002ce1f1fa605bc7168d7d000a38d27e9cdb91e12001478a4e1f9d6e05bc70f4f6b887a110c204866b070e00a42fc866306423daa700ceb11c023dde85388549c0309e47bb85db0e660ff42f18eb11bb6380442c4f779d62176c4658baf1aca19127b5c2d102823efa758c629148b18c460845db919608541a4833d055e433c97e967706c63dfc1b5949d0dc21b949b390b3002e176c522864512da1654ac993bf1c6d2baea45875d01ae36da522c87106720d1c1a486310b322f046ac82a913822914ac994108bb73dec2ed86649383151450c86cb1ff63fb2465c9c1219e0d8c1a888cb0e6234aa465d1b91382433c4388363267a0d447bf821511960ad45d28aeb045e08747548adf0c893aa614d8eb101a6531c25c946f1ff92e963968631134d232e10a91b913820d8c372835306a23dfc19e93671d7a3b1c8678871267a232c5e08645174a58fc7548d591e1f3dec30c8664974b08548dc89c106c60d4c1a88f7f067a4d9c75e88cb0c8a433c2c98ba52b31232e4e088cb12d93af6a4e8dad21492e9639988712746591a4cfcf7b10a9232e4e0836b030a0cf48dc83471efe0d8c1a89367219e21c499e83530dca1b843738215133e18c431d8ba51196429c75e8ec70832215425c806521253b1e21e8dad21953af633284b923fe52c24e0c21513823aee39891469d632bbc14d90f90972034a266c5490a163fec06284cc9d5b46a43324ea98a8a1b2c1c349c184f2304413c82150e5a267c31889c11d5241fc21e4eab88da3c22754d0a71d2335645d149ed8dbe17e420c84bd1eed270610a91b9055e359415389c110e2492c2fc802904e21cb41fb8631133e099c13c81851f7e429c7d08e91087a27b48654e9184f238de42a8ba29c5f3cf461148639e12218c6a44e239d6211b475a4e09a94e197a6e4c32105a1365e32f8661011641da6b2c72d07f934be7c0836a9a570d2431689a6987f01449cb4c339a563aac2368ea8980701442214bff9ab22f025fdcf5920812fe621e885486eb0dd41fc4bf786c60d444d34215842a18fc5eac63718212f1e7e48b0e9773035c06f8d9297633ef482c4b439d22367c1708eac966734bc75d846d1d792cbe7708edf08d234ea593d1a9083102b633b80ac961f4ea40c84215842a0f846194b0b8052005c0a04af9a1660daa579c0bd15e52bde7fe8a191fb21532579c0cd04712bae67f83f50b2658f256ac675084e46f23a6cd23069e38ea001c0e1060e0cbc3d0874d0f1a000a10ac3e104292b4e37a837e94b3141cab74a45a036426c3104a3d88b2356251cc34d0dea0dfc1df8a2b869a1bd4a794a29817a02ec07a83fd2b220fd2056c36b02623dfc875959705f602b405e948e941b18744fcd0d11efa53f24f6d3d7081209bc221437586ca0dd40c549c19f860d34377939c916f34e46b586491ac91b5636a88b6933f2e944cf49a7a2a60fda4d1c2b112da061c1b5499f8e5a3f547b149979b32)))) (q (q (ReplayFast.packedGroup 6 0x1b841b2805b07ee4f440e9877b10e223f41388b59062604ec4bb87a70a8a19ec4f68f7b057a41645cc42639c9239046864247a8f604ec4ae42158a8a098a108c2150cde016c5ac8211048e18242138d252c45091e337805b062608443228a39048d0c0e3ba89be848f21c44748c108423016c1898b590afe0854b2e866f0a8a1e9cac386050c123e6421f90cf06d605742038629048e26140de83e1186615a46b38e49006a0844747940507e6370c9838456848f0854b2e805b2b0e10fc2038313219e3e640ae836b252e2d6433785450afe06f41f08775280a0fcc15a82a11e7e0c0c42e8c3308ae091c418883d19e11e9e680843c88af34f4776846d1dd5091e6b382471db5098e42e8984842b0854afe821500b6475c5e891f70bde098c38082790c19098e10a907b042a016c8eb8bd123ee005c01590b708ae1e9c7de886304f218a4a4e91bd134e27148b982a91a923c447508ecd1b723adc170826290c7016c22b90b70f4e2ec242ecbb315da20cca9d445780b62d6410a866f0a8a19d413c91bc842b016c10a8313825a4e7a10ac66f042a0c4c02d90b70e662ec45d443138c8a016c51c88712c4a17d49d390b70e663ef4393854514320c4c153827108ae003c57b88ff15f5115e38084b3070e13cc04f8aee86271ccc2a2870106c63dfc373831309e6106404f85070a990c4e50c8545005212c426e84ab07b243fa10ac05b16b2016c10a90b706ea4c3c38185410cde191451c8bd11782589482c86450bea427418985070a161b7c373885306c5085602d8b590cde151402d90b706ea4c3c3818645147221c4b128215055e09c41fe83f70cf608a422b8d5912b5115e2fa802b1ef6115c46542158cde191402d88712c4a17d40158f7f178235647bd86190c3e0ad419e9367042920ce5e98b9d0a422eea337c05b0e620dd4337863f10b919be337873100b618dc431813b221a20cc2b348638c6e19bc39890bf087919be337873100b60dd446793870b292176398914700b61664b22859a8cdf19bc31690a68cdf4264337863f17fd0dd6112812d06e920ce2a98053217e11023f0c14b1aed1f764c189750a4225ea10ac6650cf501866a784651aa5016e030804500b61ae405b834701e611fcb288d650b36159c09482150da300ac1a892f2842b0184022805b0d7202ec1a380f307fa02dc39383f500de02f41f8821507be1b3e1588f7e842b0184022805b0d720d1c07980b72ca211fc6b2859b0aca10a42b3911b069a20cc322405b842a3aec02d462ba34a198c380901d298d0fbeb2e808b08120fc2125d21b076a01fe9b1837c80b70854030804507de597402d94bd00fe092c44e90cf06c63dfc1b588710dce1b841a880672c260fc46d686452a6e18ac03187010d9e0ad4a6383fd28de1f7468746cf8c8a52f41549367068e1884adc86a115de1b44ac285be8c5719b419e90f90c37186c15a424b80c208541f7805b00fe011413c862b10e259442b383ef2cba018410a805b00fe011413c862b10e2099c1f884070812594432282af06c2185487c870107fa1f845e0407fa97a01142cd85632b261ccc7aa847f06d63f244368fbf225e508ca058267055e4f5c32293a307ee3ff4465405b87de018402d836b0ac625b202dc3ef2cba18ec030821527c25034a1190772ca242546d6863125f61cb402283e104e20a9c157824b016635941fb93a700b61b3c37f90090dc20d948aa8ac508fe232c2d88ffd268201fc1d086530fc225f400285091a8e34ec6888d4b10ba34123f0cf650fc121760f39358907b11dc2368dc08e8b1d143b347e190d2218a367c1f3281a160c2b18f831f7e518c2e045698ad226cc28f898887df085403086cf297a0fbc1b1949d0dce19142b2836306a20dac09e90cf10e20fc437086e71efe01142cd8f550cda1f7415a93671e1e106432886208fbb11fc39982a91d5208841fe43ef8d9e018402282790c56191443896510aca0184133827710e20fc4014804504f2166c1f787e106c220f2367c21500c218c431d93e10d9e433c1b18f7f06d625b443886e70dca0d4409e85832a0a0fc45d294ed26ce1b5420c8855097a01942df46d59ef63ab2367c061042a4f8431d86310e5a0114138827704ce0abc1258bd11e8a35941fb83f10bf215942c186fb2a0a3e0c374845f069e1b52137cf7b2352222a125c0452d3d085603087dd042a1ccc12590cf06c60dac5e88351027a3d541f8826f084a584c695867a84df085412583631eaa1b843ee90cf17a209bc15a847f0d9e0ce442e88b70a2247fc84748b7842a1f7412590cf17a201841b5813d06c60d441f8847f04de0ad419c885d116e3dec7aa86cf0dce15942c186e50dc218843228b77258122de2da84b701a5217642e826f04960ad410a806106c63d5436787dd06d604f437390cf17a20d441f886e5083225e446446bf89de1afa42ec24b042a01841b186e70baa1592137c061042a092c1b186e70aca1ccc15485d907f9092e03087dd049609bc5e8827704ce4894b2883f1116e18fc316885d0ace0d8481e871b0ded31ce7118d2c9453059c71648b7849609bc03087dd17a2594410a911b0bb21592137c24b0d6e018410a87330fba01147e494d1025218d463985630ef642fc30490950882508c4e293d7223648941a4847f080e45b4a04822102f20ef4069912d09ee) (ReplayFast.packedGroup 6 0x14e424e840f08a60abc27790fd07f920f6039805b008a09c438c82790c821c9c96b471b80b6011443880730e4e09c438c8267138a4b14a6583c508461c6c89b82af107a170238dc05b008a21c4a6583c5078609dc13c82710e4e0d846c886410c6a4b5a38cc871008a1c9c38d91b9209e3f549258d390dc2455c1b18d6500561c6269cc5f9005647fc69c86a5097252d269cc1ed299647fc7d08d3c9a571c9c03b82ad107a4e6c1fb47198e323e8469c939a8e3734ac02280730e4e1c6c81045cf8406312c59f8a0b0b9e31026b2c7272041353625e95369a7b1a9469cc4b9102534ae039827900b6190c608807300b621c4133827707e2594421185f90dd20d842b54d0f8dca2e9499e4bffa892235c0164b458c7a304231ac4210c69220e1a7839b073a0b348bf8e95032506be320805a808b06bc0228c3300b50a8e1688e08835f016c32082a3035e0dac7e4805b0c8644bc13388711a263042431c4bd28c50a8e0d78d0f2cf20a8c5ff8d0e854706bc6878267054609dc13c827100b6344c0458f550cf610ac29b8862854706bcac98d2b1a1e0d8413c847f0e66016c69c8d3d168a3da4010888305460efc1de80d30a66144c4ae4d3d835e343c02d864304f2099c4828d129a73343c13c81af00b6190c2c08c109a5f143433242a387ee0a8c1be4bfb8a6e19ec5fd4d2b835e343c133887117fe344e02d963b2ca2476a5fbd0cf00b618cc5fb4d0fa19e06bc7bf947300b60d8c3738351215630ce31e8bd18c8630420d7c05b0c8206ba190c597056205d44ce41af835e0c847df8fc925910c860d78fc9274e016c1b2864306a601cc1388bd104ee4cf47df8267186657cc31982af07ea531c114832105ae0a1c68782a70651343e08d8597054223fc1588d0d82ea2552190c321097a12cc638c0af1b4d30ce03982af15ed06be03981af02762ffe02d864314712ec6210853912ba26dc229921909dd26ce84f957e92bb0ac424e485d8bf2365c7be86b2835f01cc0d7885d06c23da45a28107021625741df89ec92bb26cc039485d90ba06bc1da807304960a8c57b485d80b625743218129035e01cc13b827904ce217436f8565084624140164ba58966432a42ec85d00e525762af81af00e625741df962d13db4b442df495d92ba26ce153837c92bb05e415783f490bb0d8442e83bf258d217642e8179070106be02d864100e609c45e8836104ee099c0d7895d0b7e38e47cf495d80e609c45e88267035e4cfc4f682770b7e26cc71c92d121c64b241fa48138bf21992190c5f9064118ae33f96368643197433183210c5518d6a5485390c6a13ba0d7c1af10262572508c2b10ee9257651c80729027190c02d41af90e201cc133805b2ca204a4b2a84230aca2574094887100e6099cb2a805b084659444f6836104f209c413b85770b0e1bdc2df942729ae105c63795370b5e2bdc0d78ac5256643641d280ab10c6295c508870b108621143a1880918d201cc13c86bb1026312c7e88a0a95ef2b141fa4a119422378c34c8bf0947309e460849ed855e01ca4d9c557034a5a14acd49a388aa104c37b86e8931310844c1c4ab083125e608d8cce80e7016c03995f30c86046c2cb8cce92eb046c2cb80af09b73674524407380b60d8c1b590cf10e2136c03986e72166589c24d856489b7016c320805b06c61b84867887106a2136c15a863306460a84a65896d819a3f1226dc05b0c8618f426d95f31821257e15e8bea89b7016c32184db219e21c419c8f83235d2576319805a89b70dac02d863d09b604f460844db868e0d8c37286e10dce433c438836b00b642cc99e962709b647fc229850f0831136e1b190cf10e2016c1b590b32c4e18f419e92591efe1b9c26d92c907f1136e19587010aca15dc24a84f518d2312c26d8bea92b7467c03d804306d5231e17c83010cda523a13ec08b010a0af4463426bac4609ac13e962091fb1b4c6388a3a91d31d7c71448cb89664292464c085011602dc062965e916f187c15a486389da13bc38086790cd6232480f485d86fe0a8c1fa483d9f060ff41fa87271ff91e4e2b18854887f597403343df88da38b2189c83d1b850bce2b193b084233c9c2398f1a80c30844030846908e63c7a108cf191a9a11b478b41f98052110a02dc1f900b6268c0c782b31ac9063ea288d2e80b707e402d818f16b2403c1569331264e16620c7c313042207e402d8fc906d60d94156835305e60fd40ee9489031e4092179c22528a108460fc805b025a04dc7c0807b017a02ec1a383fd07ea1c9c15890cf1efe0f7a0fcc05b042210fc179872d06ea19bc2ca9679223e403c6ee822d219e588c7bf83630dce1b9402b81f903b213ac27186312c6119bea3d895f119d0bce02d866f0f26403c116836b05e64dea3c9c05b0cde403cacf805b026e10fc3379679223e403c1168f7f06c6015c8b981d903f307e48c685b322d119be02d843f0e5a0dd4108866f0b2a4baca3d813b119e4cc414192ed06ca503484a86e507de1c0c42e82292072369c43682af0f260fdc46585bb25912176396813b0e06233cb2e95a11ac910fe108805b062608b46ee8733201e0dd42cc813b119e0774b2e8f5512be45ca189c593008a166a108c21112da0c4c30391548627016c1088b590e5a1dec804896d055e0fdc189946525910c4e108872d0dfe25b433782af1aca)) (q (ReplayFast.packedGroup 6 0x4924a9b42f3837221b48ab835121c209c4373834f0dc2070402283530ac6057448882f310aa103c4b342f3a2ae09c4373834f0dc207041ba86e50a8a0bcc33c89d923cd244e1eb8ad11ae506e608581b91c2a06e4085894d12320dac1b282b104ee0d4c02283d704760abc15389c5122625dc4a54913a6be056405d80ab1225271611d89c4923355f402289190c7e284608d83d71dee2b5c56e4919808a0f5c11d90750eea25244bd8631050e25dc7408f2b123e246434089e892f7046c66b494d83721652489c3d7047625244208912854b53ec0228f690f2a0d8406680bb0c6212aa0dcc045021608ec0dc82a5069e3dfc7df8fcd04f218d405e86b9129a18fc181487190aa2f245ab89ef15da2f5c5e7868923c10a960dc804504760f5c4bd863f10e20dac1b2827904ee1b9c1a9933d2b4a26fc059815d0afe0a92438c129008a06e44bd863f047621c413c89bf02ba2842438c1b912f621c4094804504760d8c4e0863f137e27160ae877492f706e44a6c63f0b351be65968af117c61ddc5ae41b9821601140dc896d1f9906e64a682b1129a099c13b83f1005209e4022823b0df225ec95e913b016659fc0dc497b8052099c13b8f4512f51be64a6826704ee0fc40148f4504f2011411d8a590df24af48f980b3037244dc6d694628df301144a6827904ce09dc52c891107e23d1408585631a1e1b7468986450df21c0c33d898d10aa2714aff845e9a271bb42cd4d0f8ac625341b0804504ce09dc52c891107e243445d0d05f10a9296679683f0929b0dac1b1889d027a1b9c1a8894d12f5270637396130ac925ee2b28dad12cf54dc2df494d90e20d8c1a8889d2caa0dac0229075138224462bb83d704762b2c6b98967129a25ec4c3913d122127061b583630ac60d444e082b513b20a8405e80d10a9a117c42a49d986c61b943738045116e18c420c88550e6a4c442a249c1808a1b9c2b186e505e621547a0845f13070344b0342f38a8a29644c1956e82170114085915704e221b433686e70dc20d3c0e0837505e642ccb3b827f002e012417f830105820cfc2ca9075174608ec3ba894907ae270422e88550b7e2e842a249c18c62270408d8211842235524e2c4ef228621521bac2710c5a0d02179c10b22ae0d3c373835110da04f44e283f08383256c81280f5017a231a085c2f306ea09dc0e0853906ca0504085810727de16fa29cc34f267a537c68741c1838218fc0e082f306ea09e413b82671ed601142a285390c6223c44bb89d9267a00b422e8365020e344c8a680bb233e3a42689c97704f209dc1338f6b008a0f5c51e8bb195963bda51ec2b11ab12766059823b005205041b28fbf2b021b9c1528863037114e6179859483830dd413b80b304f2099c1798f6b008a08ec2ce811b0a7223c4689933d005a0d940838a3d1b7239f473181c113b128f608d859d04762ec48a680bb019e4b348cf8a3c97630f5c5d84d13805217e40a08fbf06422fde25e85be97630ac43ba82af054e252a29cc2f31752011411d837504f20bcc13b80b304ce3dac2a288f10a72167432285f3272e0ac430e8d588a73046c2ce8fbf2b020a944a48538854b0d9437086e71f7e47cc4ad82ad054a02f499088ff283a379c51248f191e2057256cc8ff26422b62179c2f30c7e0dd413b826707e217e47a28bb1069e1ba431686f697630dd4133827707e23d144e2c83d0b7d26262128def0e050c86333925d0cb90bce1ba826704ee0fc42fc8f4504f20114190834f1f7e1ba41798871a566256a179c02902ba17e47a2823b0b7e12f4b1992b30b8e4364289851701a210641c383dd06960bcc3ba88710dda548c4a5886912f9252e99088ff129521c611d857f264225c2190c27704f20114158883d0052057411d8321257a47cc05981b8907b00a4431471b819a02ec1a54719836a453231ad35f21020e720dcc94907ae08ec0dc85cf908224521bac3752cee52741b590b3008601147bf83d7047641d42ca89770eea252418e8e808a7315145e0859d023615a479344ab869651121bac36306d63dfc1a890e1064335342df41af88be374436a40738a8a2152022c0450e4e542c039805b10e206bc13c82671a262f420d7c04510e201cc23f83630dc216dc8ff4073808a1c9c02d807300f20dd40398045035e46e4438924b00b618f43938fd500f21c641908271015614e421084ab0dc20d942e780d10c69173e393939b07ee0ce42e744aba3fe142425584ee8a73016c03c80450e4e3f5431e91b924960c8413892d686430114393805b06c62fdc37386e10dca0cf48ff845313124b5a039c87100b6190c039826704f209dc19083f118210c8619080450de21c9c039887100b6190c29c95f30b2e1904810871b07860f145d8471b808a1c9c03982710e3209e496b45398052011419086e106ca1b7c393807304e21c6413389c5258a09dc13c805b0c86050421185650c821c9c08c87030cf6512429c4635819e12ac31a45cf8e4e4e6c06981f507f114e62bb8727055e173c1fe432180e61c64133827704f221c402d8321005a0fc4b10933d06ca4e5c3198fa886430114438872700e6099c02d8643005214e4af995390b2e47fc229850912ba462c1b0807300b6190caf993a7064114e6022887129960f141e1872700e609c438c8267138a4b1402d86431a561c6c2cb883d0842) (q (ReplayFast.packedGroup 6 0x21e4033827704f209c413380450c66190c32082b10b020d84b2086f706ea1dd417988671e890ee63718dd71e890dd612183752c7602dc060823686eb16042b286e31e8a4b4c6eb80c117f612720e5c0050c82019c158837500ce09dc13c827104ce001402283b906ca04a40e58d2321c23d14ad2842322961c6406680bb019e3f342a5907712ba1ba422a86430ded072e094823b07ae072c8708f452b4a487c0ae8775129227621dcc3610396589c1dc437586ea0d942b1855f0252011400285870e6a019c13384571a461c0c8708d2304ee09e413880450c66125437b86e91b2241dc33d8fcd09de02f40554457800a161c033804507ae09e45a4810a86eb019c022800506a605741b08587047609e424d91f3137d019e00283630dce0d4403382f3a15603040628d850b910a96249856483ef26d4106897080cf00141b180670396589c8a585be839736141794067800a16042c380670c8201147bf83d70e6a1c0c3368b490c6606e6143891080cf001424d8066821708ec18e8cac80cf00142c092b3000a19041b180050b0201141a8863312da12aa002c00512b601bc085800512b6019c05f806f017602dc158836b06c63dfc37389c1267a56941ba85c880cf00144ad806f00ce042e1588af880cf00143678066818f2c4c0a58c3680cf00144ad9025017a03d4033915704e21b9c37088c680cf001403382b106c5019e002895b0176414c08589e50b0603dc02292ff204a02f407a818f0dce1b84a0e81f700ce1cbc8968d1b228e45e45a483850ad60d840f28ef50d823a6476e8ef9110a315a033c0052ae200144ad80bd0dce011497f86e1283a02dc037933d06a60d44085858306c2019c75e862927262462033c0bb017e019ca2485c880cf175c8bc87031a9a19ea002c10b008a019c1a78f7f1f7e455c133827904ee031c31882a50c7e0abc0dc872b0dfe1b7c1a795231f7e18d408c8d2321c215941ff95a50836101c440800512fa072c12192211fc61acc22b41cba7f236a428c914d032e245449481cb131500163ba824324423f8c359958507ba115c0028d2d1a7e352c6a18d0506de140a22bc8691666115c78a8d491e223cc478442a580ce0d3c0228fbf1efe09dc08580c70b0606e60a0810715c1031e033834f1f7e18d47bf827704f2011406381b902822c2c6018107229a0e7406781f30eea11649878859130906e60638067069e455c085804503721cbc8a38fcd24424bc20dcc0671efe09e44df80671efe09dc69182671e8a031c7df90e12b4a09e41a79157008a04a408585652316101c1f786350eea090c9108fcd1fc62f043ba92211ec20a9c322861721f21c04ac283dd10d2115c47f8a2d15ca0cb458940c78b32019c7bf8279137e01140dc92ff21a6019c1a78fbf0c6a01140638b57176627bc2948aec8373019c1a78fbf0c6a042c02285d91ae6031c5ab8aed07562f5a063c067069e3efc2b1810b1efe348c13390e10baa2154853861d21a1019e033804507ae030405b82370372006406285c880cf01141eb810b00ce031c152827112ce27d2152c0c702160a941b286e110e224ae39586fe90e30a941b280c700ce01141eb94e302ea21c2108cbc107ae0574987817504210a960638067008a0f5c152863b04f259dc31b8629293a0a1c5a48c6f261e3caa152c067008a031c0858a590c6218fc4b382a5054e0abc56b888f0a320f5c3ba894b12922d7c4b4870b1086266c3a188231e861a0c4954ad7961611746018e9094b3011403380c707ae27d69878b491ded26667928ed30c923caa438c949261e3bda063c067018e21b413890b3002e59dc13f810b0b3218c422e8ba30b9f175442a40c7818e176408540c7808a019c1eb810b13320dac1b2826704f209dc1a9802d10e2057431891f312922e8c4fa8a59018e015c27585ce94b305748f989490dca1b9c1eb89f500ae26347bb49f5a43e27624ccc8710c7e21c483a863b008a0f5c4cc8acb1ae625f24ccc10b10e21cac4fa907f0c6241d431d8067008a0f5c5088d731332203e4d0880f1379284631d804515a127d6438863b20ea01141eb8ad11ae627d402489d893eb02cc4ecd5d3191d24665a4891198de3be2438c59900cf0114085891122ae09c443683310dce1b841a8813d21c221c44e085652b4a019c4b38bc10c8a2464b3982431b9a231c86183d715a227624b3c72b2a212466488887110da455cb208775138226fa37cc6f913e92446438887910e2011409489110aca237c48c837512ce090c83249d990d227167938d5508da3c824b3c10b10e204a44888565027a237c48c909506ea59043ba89670c7e26fa4b3c9bf00ae1cac33d894d8bd245e44204919ac263f5a488c6e72c9d237e21288de90e3042c022858310e20dac1b2827906a605741eb8b4911d226fa438c10b0bb2042c2b1855f027a04a42c18045122209e4a4e8b770c5244441b1933d122654dc20785d51eee21c44c24913a58258c2488c0450216160c83a8913137d21362348e76908350442a480d105a21332085c0450476042c05b8d232b1a256c0dc801905e7031406085c483734734042808723e62524420884c8217011408581b922ae09c443686e106a20d3c17990b30092244450886ff28ae1c04b36421192920842488c59505e706e48ab86e7069e0d4443690e105e62704ad285bf06eb) (ReplayFast.packedGroup 6 0xaca4b8b4122ae1b8420491d704e2233c20a865b0b3a07041998bc08cb7011439a861d8e0619b431982868193032457f461792ba28f45e04231800a022cb12802b0c2e1444118861d0c86196c36295ef0c661aca32dc0050116589400b8409119e257424e8077056625d230ec0050116589400b82310f5e00ac30b8409119e01141eb89770a4e063e0c786c50a89185e32d82d68a4f0f5c5d8418f808a3564812818f05660aac158932111fe36745124231800a022cb128409119e55d42ca40c9953a0ebc5678b1a800b011400291b90192348cae893990c2e1a3c118840729521c6483f8fcd017a02ac27785370c3908c63478617099203246918005273200a47bf834f2372011438c8d1b10ea05844d1823115ce0e1c293853708422572293d2bf2ba2011411880ab0b963dfc7dc8add0c620ac40c9888f0a4e2cce5998c2518363082599cc171829149e2938ba316632cc423584771ac52cc66b4846f1e6d149e79d8f391ad63714799846d0062149a573c8950fa20e6a118c0750462064a4d1c7190192001495f8fb90b1e304243ac045000a03241a78d2327321a3c38c86171a363efcae880cd019e3f6c7e6866b070e17e427989930816185238cc6170192348c00293992ba20d3c0228da90b8e034428b83871f991a3e30b80c91a4600149cc80292ba20d3c8dc80451c0212c47e680cd0e31185e0648d23000a4e641a78ae70c86268c002887515ce1634321807901923dfc95f8d23273257441a78b310c821bdc81e849d0c2e3e5c33d917f0d1d185e00291b901923dfc43a8ae70c862cc437b858d00f2348c9cc80292ba20d3c02294d70c2e1c62598c63315cf21d4573861d81920d3c69180052732434401480450c3a117c6d485b10e312b9e0028ae70c7e032495f8fb91efe0ac484c8b3095cf001406492bf1f7210f443a8f7f1a464e641588ae70e56163c37f86df0dba10645d18d59282214147f1876290eb21d431f8ae6934710444d14b31887a21545d44875800a032443a8ae7008a190c7bf92bf1a464e641a782b11662434437d845f017e033c9f24b319f72151457ec43d1c6d2be607e834a95eb12f420c4ae7800a032456ed2bf12533ee460848758c6221d2441cc09184614845ed48758c660324691800527324afc8dc802900563dfc7dc834f087a15142c98ba9056228346ac4617910607ccb1e40c9800a46e430b91570dca032431b86290cee21d48eb924b081224a4056d1b904e243ac33b82fb22ae0d4437086e72a7a02b2494ca1111150326002861704e24fac8ab835123722b7457380c912522cc44fb8c131802371c57a4ae5833a4052064c0050c2e09c456e8ae722ae190c1a8886d23722b9457c95110e020bec16c80bd019a0344a7280c895f30114002861704e24fac4368add0c7e2b9c3218ae50c62061c5d18ad1050e151421e83d715da30343158c0e95db355c78e84731e512b9e2c7896695cb00148dc861704e219b417d91570dca4fac56e8d87249618c4160863f087a2b945fb865c95cb1b94373865b21be1aca570c66d23bd0beea2e82fa95bb001430b827115ab4fac6084acd8d5a4fca52cc7350e05284628b89928c2f185c31f86371421185e0028617008a0f5c52c8ad515ba18ec5664add800a185c52c8ad511620114608858f12ce4d8456dc3d715af2b444cd4ad5916246e47008d750d82492c13385f910f12966002804507ae46e452c863b04f20dac1b181210dce1b8437283510d9e2b365a48629037129660028617116201141eb8ad11422163c4b38643056210f466b8ba3190211d46694a11800a185c60888b18b0a22c24f5cafd10e32b6c1d483ab15991ca60ce89fa8c2f185c438863b0e52011456883d713d64d844cd49eb8c2e21c431d8729008a2b441eb83630dce1b8412c899b996e289c6064869850e1b4c51d8ea71daa0b846df472990e2001443487290d8218fc44249158dba0c82360c36b06c604c437386e10dca1b02434c64310e11ca643880050e5218c4434845d13362452434c8710e5218c401585f9035e21a44cdc8710c7e151431d8617087a25a651e8ba2922b0dac1b1812102621b941a88dd700591ca64cd88710c76185c21e8005008a1ca44b4826704ee4f9c06284590c7e2452394c871133618ec30b843d008a00ac2fc872910d218c40d7891493b312f42ab8418922b15142bb83d7122a2edc5e18ae716a244f44f54869802e00a400283630dce21a42df499b942221c24b4c36b06c6048409886e506a200b43188dd68e531ca48a348718c2e28e4438492997fe512401093e692232444769491585620182488ca27183d221613b82671c0219ac43c85f923a64f9a43cc66b2196372432e48718c2e2d1430b8bd506c60d4437286e10dce00141b581310242185c02283d7169230443678c2305ae2ea4438862915aa307c637828727ce3b5444382bb118121c62a280b31e7a3a946de8ed105c22922434d463011612f492548379e7a20ca367d49d0cd236b403146c19c0219ac0314617808a0f5c002813527d60d9413386e706a63ae45a486172caa16fc95e883d28c612dc41b4617a8fe35c22a5cd85107a5952294ca391efd1256b1a8ef688af48847b082b50c660a821bac5370cd613d2033c209040e2df2002c06718660012179c0cd017612aa0e5cf452155019e0e580050b02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52b41cd4333800a063c199863f069e455c0078fbf1a4601143188691082e0e743b4841103a2142c45a9464882f424c19391aa882300140c792ed066618fc2a28f7f04f210f43188691054e0ac41578d23069e3efc8ac8635008a0e743b481cd0a2a215430e897715b10cce002818f069e4564976859d22ae3dfc13c8d232c4a011415883330d865422199c6450e6a186430a946508160ccc5d4418f800a01140c78718848f02241eb8909110e2304487890d169245ba118c0412311063e20880050c7e18dc0c78231048e3042118c411000a18dc31f868e831f00142088341008a063c3208231082e18dc31f8bc10c5a0f5c3478407087a4cc484c82b108aa31b462f868918c911567918f2908da355a118c017005200ac1c386670642365c25e8230868318b41a0423185a202f406680af0461105e022863f1691104620880050056063c1c3845329be01141eb8455082e091c213899a882f00144678c33082d121660f92dd1669105e00288cf08aa1044015818f070e114ca6f8417008a0f5c419863b133511560228b490c762b42229c2712b39105e31480050c62105c203868e882f0114002818f08220e1c3188b490c5218cc5e0873507ae105c12384090e06150427294df18463ef42c989991e4e148c62944178bea005c012802b0826106471c85be882712c42df4411800a105c20388cf08260b7c0c7804507ae115420884530c8612143d38b4918de220c7944411800a063c20b82df080e233c22a804507ae1044015897b1066268c4f582df28ce09c48ab86e1038221b431d8545119e1654a8887012cde07442d78a25138a2bb2512cbc3177a2e645df88bf176927166058c130d06303a4d1c005031e105c16f8407119e11544bd802b05ae01141eb8005031e20cc31d88cf15ad25ee209802b0cba19b40d74455808a0f5c22a86310c5215147de859317822d247178f268f4f00ac32e88130cda0b4406685c68cb71b7c36e8418882f01144bd818f07ae105c32186331231105e4bd818f000a196c419863b082e10f43d3813b0dfa21b496b4417882e24b48ab89a2925b1b9c49649a3800a063c4bd865b1066233c31d804500560b5c56d4833808a0f5c5a4864518de0a0cb0a859d1345196e31885f50cb618a421e8879054e4cc220bc4170c8615140c784170c62001420488cf082a25ec02283d71066455c13894670dc207044bb85951ab22b2c3698f2a9067105c31d897b00560b5c0028409119e011456d44178812105c002818f12f620cc31e868e9347046c7954833808a2d241eb85450cb631bc7918f291e3a1194419497b8056063c2fc8bf70cba204c336896d05a108c61ec823090f3196c31087a70dc245642cd478380c22e8a32dc545119e18a45e0865b10a6188499382ab0b3a356232dc6e106c6164c32d418f800a01140c78719ac4a1b16a3c92a8868309c4a338340831f00140c7841105be1b142df440f84f2527216fc08b081e58920c7c18f0f061c640c7800505be21e4318828690f318ec4bd965d048e10343218442881b00ac014840d084221e413896530d9637924bdc66b271a46844bad6250bf22176a6f8ba485bf01141eb8719000a063c0de87350a8241fc381907b1ea20a1c9c9939116920c6c42e824709d61394611897502c64564096932706a647646d396251db22f041588c4b0a463b447748dbd1aa60b7c1f54975800a1c6402292a9047e58940ec802908161b141ec485d800a21748ac812d0dce1b948ec84192c49217600288cf0b2e25ea38cc18f0e321e0e33886c30e051c6600280450116589425984b100520a1c9c993910e3218c40228a588e330f64271823183b24dac6d3418f831e18fc11846c58b5e145cb074231831e18ec11880050d8a46e48ac812d0dce1b948e18643087a10648ec83428d8b063c321818f0c7608c40028631050e1b148ab827104d64cc421e46c5831e18c4348863b000a0114362843d0f4e471c09d865903b91b160c7863b0c621a444ad8545000a233c30e8e908d2302f405f86b28cb34c6c831461d919e1652249c28720ee196432780c310b909ae37386e50925063e3c18005031e09ac30e465b8a8a185e3d386168c3b45649938353025a0ac4aef426b800a063c8ac86e50dce08c41358633091e0a1c249c4191bae5892135c005031e4c9c15880450e6a04b4a3396150c8a196c21e94231c961c0c8bf867b03161a843519176831f063c8ab827106a209ac5a08691068319041a0426b831e455c37286e10dce09c438c8231000a18740e08493056618cc20c828728e209aa30ec0450e6a340408d861d07ae151443a8526831f0114002871907ae063c4ba43218bf20c820c7cd010c821b1431b811b087a2f046ac861712b60dac1b180bd0176049437386e1283a05640c7431b86360d2a4bac9750c7a1c640028d01182125d602280050e323404118811b0a8a149c4ba82b112b60dac1b180b7017a01bc9c981250dce1b8437283512c4a0b443678ec7083125d602283d710eb2d244e24719800a166caf9859684631c64118800528ce18fc096808b2c4a005c01485110c621acc14380bd097a31c238cc00504625854045962508121a3e4678c108cb715145e082b110a908c632d86430462001404596250056525c5a082710a221a3c1438f5b0cda479a347c6310cb708c4002808b2c4a) (ReplayFast.packedGroup 6 0x31b435f8b5d24f62f7a0b4c061069e3dfc1338005008a455c0b48f971f9a544c0d18fe882d301841a78fbf000a456431a8045031e4c0c69196250b961a3c0b48617048e14540dcc2010b9105a600280611f7e04947bf82771a4641dcb12868f04220d3c8ac818f04f24bb41d2839b02d21cac02b907f0c2e195c0dc90a7087a1cac20c86df0dfe173c4be41b9831e0014030834f22b23efc30b8635008a4c0c3ba92ed1efe09e421e83a5073a0744133812504ee1bec4fc85d503710ca668a884d1ce909f63898e1084d73a2474684691a4106e642a82bd172d05a60308f7f04f208443224061842201141eb8169050e0184321891880c300140c7826b2c4a008c00880851d7e47348e7947b018a02dc0b4804507ae084422d895b037218ec02b844313d60ca4229876500c209f2194c67b1146217c2f1849483732d241eb81b884d701140b4826b0c862d241eb8211037109ae0b48211031e0014135863b0e56108438190a7065221b41b2867b0dc212c437f892d0bb2595a194c045042205a4135863b031e1084002812d027627ac2ab90a7005216d40b0802b07ae0ca48ab827108a61b844b3843d0382121c012892d093e12dc20f82b51406137442a898112fe48d44c34329808a08440b4826b0c76063c39584210e060014096813b13d600a42ab85b502c2167c1ff801700560a1c1eb85cb05ae19ec26484b10b6216bc22f81d1039a0ca4159849912b6035477a8f331de6128c3df87e32a8e14aa194c45f0c7619ec01282870b9606f46b9845506c60abc1538329003e03fc069445589920a1c3728361095621a422a8ea51d4611b4694445588aa133469a8d511a2e354c677830f0c92039c3cb44cd899a037c06b8d94899b00d403587490e961efc3aa881b012a2c5c4cb442184d6063c0028421025a163c5954421831e09ac31d802b02d201141eb842110da0d9416b86e72a6a2b5a255c4e513191086002826b084201141eb81690c76455c09d89eb00560b5c4cd4421831e00141358617027600a4015821102d20a1c02283d706c2015c210845329be0bcc1ec8fa70956034422f89eb099a13ac272886916661152266c6e50dce2634496806109c621a2210c26b000a1b94373813b0c7605a4108843d122509ae1088169050e01141eb891882d301141eb818f000a05a41b1915906ca09e4092813b04d61cac321815d13d61084b1280b711c2217c4ad84870dfd1086002816906ca04ec0c7826b0c860d8c13c80570cd610f41339157042217e40d789d9008a0f5c002816906ca04ec0c7826b0c860d8c13c80570422099c8ab85f9035e45644f58277024a05742fc86430cd610f439582af05620a9c21084190dbe1bfc243897d00c250441ec8526890f17646b94421804a19ac3958d910972194432b86fb0652443c4a6426b800a05a41b2813b14720d8a0b4c18f000a0b7c00282110dca375cb12801706a21b9c0c784cd04e209e41b084210a7212f40b486432a6a06bc21e826a82d3001410886e51bae589400b84cd084212f41a9827906c2057402283d70bce2b446f88487137e05a47144487842200141b0827905620a9c243817511fe2542243c487091e09aa2f3c2111c3e133600282110dca375cb12801706a60d440c7804526621334500863b12ce190c29c81af087a09ac25e8ad10bce185e8bc895a8bcf190c21e8a01002e0f5c17983d90f06149e2f19140899b0014998835304221b946eb9625002e0d4437086e7008a0f5c266863d293a19a4367930f0b3209bc204865d13260704293850b10e913360028325a662304218dc31b09560c9415a442186c209c4203c3531b4e14e494e8303815e02ec1ec4211808a00140c78211069e3efc98192ed0c6218a48ac90751efe18cc158859906050f76210866b096614dc2764247837a0e740e88d3f1ce638a4a0d8dae8423001410883650276455c1b1862922b223c402283d70c6218cc15882a7261e166447f83d7169212544aa42118dce00140c780450c5218c43198bc105be0844b128011016e030c062947b2716256c22c8599088635642a48d752ac61ac412342df825a4c9c11393088423005c31986310c520d4c1a886e50dc201141eb800502ba0f7416f84070c3e1864467930f0b3223fc2f38cfd070e204c266866d234a0d8415880bd108208422f3c3d716922c445899589162913361a886e50dc233f4409866d05a24d9c05e895b116d0f761a9815d002e009431986310c521b94370804507ae063c00283dd10da0dac15882a710a613349c985e7207e4c3c2cc88ff1a19179e33d80af0e0607742f285e70c2d133633e835302ba009435086a3221e47cc4a4892f139225c44e5832d10510f7600286330c62011409d83d70b3227d2199c4cd10a9063e002818f1a460d3cb129157001e17e419983dd0cce19746c8862d0c7e1bda347c1ab0aae12f42d7461d902645f40ec43dd831e00141a78fbf22b23dfc9768045055e0ac415383dd0c8616544bb861d2962145606891aa87bb063c7bf82a705620abc002834f22ae003c691962506660e1c7df812504ee09e4133915925da011428a86450b2e046c37b903d21a21274af7861d25fe4b0c1ee461d8c6a0e740e68775129514563198a0d087a15142ce84119ab22ea2199c3330c860ccc0c78005069e455c007834f008a19043198735082e)) (q (ReplayFast.packedGroup 6 0xd2c4334925933a301460f892517b6128464f48f59392263c4e189ab11ea271a4ebc2a1064658aa4b8c8d112e11e9e51687a714a91be637c823b06e21a663f18698936b1b749e6437193aa27f44eb8371140924be5f38b2d15e20dc45ef491d946e278c5ae8b2116ea31fc5c841bf837e395a468c92f131e247446889b4936308ec4d8494f929e30ba3bbca0b170e2c1c6208777167d283e63a8bef14ba283c6218c7f168d292e01680c328da1d423c2cb9116ba2db40338b7d0f0a2dd2512cbeb188230bc63287851895273e79e8ce28fc327544e787e113f928367a88fe50e3d24361ea875090cf030c062887710ce23144438909121a1abc7344a01a26e4f0489d49f98dba1c3432e49f58cda41f20a6c3d502992626207863d13124ec24ecc669182126c64d88a369397103c31e93aa938b08ec617831d137e48ac58349bb8852103a4bfcb4713922e4c5898c3706e23152429c2d11f42033406886a71c49101e8ec840688470a0c21186448ca7194c429425d881e18f412e93ab252e10244bf48af90ee219c46088af118a1ddc47b49b193c62d740338698934728dc519892f145a273c3bb8a4e933707ec0db440d866a0b144cd8137267e0e1c259840d2341266eb2581dc933309c4a9f95968fbb15a43ee499780f621524c6c54910a9244635286a70c6e18f43349461214a3cfc4c680bb00ea0584488498daaca034c2dc854c922324440c94989885243824c3c6e70dc2018c2d98e5a930336b44bfc2d10d4e222a39fc0ab01de1cfa4bdc6f3287e3ea49a4497592a2217203fc07f073924563338915097a58cc34a85c686431104a068dad0641259e985839c92c738e457a495f879252024adc299200d217683b885d005924566cb808920ee342c01646db827a04a44804693ab9a00122a3c6930cce1c8c36d91a5017a19042a3453181ee0ad225cc0050d26199c39186db04ce01144ad91590972245429882610dba4f348d280cd0562223c3b145318a7614c44af93cd0dba4234857495fa34a03342e0491584ce245425e8320922b09dc1338de127cd12e634986670e461b6c4af896304c2245436e8321279a12e48d280cd2925258e320853b0b25245613094f11229257e2d9920c92bb557406946d19bc2257401386d092bb3dfc333869312b60d9c09881870242365c42d926505a1256e37086e52b8925561cb89b292a30304ac68dd702b64e02266c129027a00b481e84cc929b0a9c86e494b8de60f4414c837e8a9f1a0c2a7486384ce38e443191ea925b0d347bf82670d86587414c8ac2923316048bc852a92233d8415a4903a42a50d2480c6f320ee1ba49a482951e891c4e6c2871291ff1bcc77e48b7905222da366cf7f1a460d3436648e78c665562470c6f10d3e17cc48188a30b7218841ea86331ef60c7cadc48b7808a1b144ba48a38be61a7c378885b0cbe53e494a4883826a555432248758b1204d402280792c3e02ec5e348698856191242fc551027650d2429ce0b0e3d21362a880050de217cca13835106a6152a420c04d048d108ea3d88cf0276108cb1396649067072c322482f8cd61bc434f8fed28aa4e3a414c66b20f9206e2fc86f10d3e434415390f2901f348c09e90e10cd626223f1c20f040e28123cbcc4b0f2e2e1a3d3ca33125e0dc45254797937e2c1c59f8371185d1e0e21588ce8ed34924b0b476598ca2fac62f8c6d1e9e310239fd3391c1d1c6692886c329d51c4e83b942680cf25c403389e28dab346464c84731d151b0e06682d316dd174e10785d284bb17b412e8ebc8a9f153c93846bfa6be45340fe839c8d6317dc14b468f973e3a1a32bc5b501a514ce2b185328ca3277c36a464981a20a8230fcd7702ce339a30ed19522f2559230cc9c713921a044e541f783ee247230bc407009a369a2f3d3f513610c4e1898cf08bc700ac1904539a90613c2299cb0b18051246023807a88af07c4a98407780ee123c22b848a80ef01dc248848d0a57561411b85e889c704f40e5418f8bf6063a26ed3690695133609e93de8957163c2c18ae88933268422689b8892b203c4dd4493a6761d8a243c43b2d011156480836688a717ccaa691a50cc510865f58a0b18d2295c5c389bf040e0cb44174417967e0aec52b43dda1b2573a198d5db21810c0e8f884f2859b1cfc59b84f4831f41dc24980891b2d05a60b0818a80c32b7c3678071056900160228005031e01847418169069e3dfc1988f971f9a068c0d58fe882d3063c0308d1b00c219040b44211a1a23df49694169831e00140308e83042209e41388d0911e24d8413b8045059a18fc1eb8b4902d204ec46788e7253a57740cb88e912c6271c4e5892f1c9e270a166c62d00c1091e1818da6842301141eb8005031e01847418d090e5e0d8c99886e70dc20cc48ee863f04b22d2432081698b324c3c4884061831e001410880611a460d3c7bf8fbf2c4a455c0b486430dee364481e82471f2e0744166853709dd0b3600280611f7e0d3c8ab8f7f048e3e5c0e880450422456413c818f02d2190c4df8d232c4a1bdc81e8d910c6a4c0c33d82b10eea3a144af424780c20d3c0028d232c4a063c0b4864304221bdc81e8d9121a201147bf8fbf260609dc13c915922ae0f7420b839d0736068c1668533137e25742bb849b0c6a091c6b94417a5fe105c057861c848f0e941ce81d1057a) (q (ReplayFast.packedGroup 6 0x13143d6846104f244cc243845480c33f24030414192c600b2030c499201201843218065028210f431f83672a0a100a26ed5db1ee5136e4fb8c0b19d22fd225cc52314a112660a0806118210d9e00c81411e920d9c03084990c8a01e4895821f161d0d9e43695c709720d9a24cc0191e9201840a0886d0b1a191425c86d080c305044368019008a18ec13c863d0bda18dc334840f2266261c94b8f990dce1b842c9806109ba0acc07c819482830064458887510da0d94ae3801927960504322446197d62cfc5058b071896310452b809115c906fe37185f9088215aa0a6c6630cba1a9c8d24141881e51842439132803305040a68019069a1bcc2d981bf06e24ba40a68141003216cc1a686f3037e0dc42cb811b008a533ca18854b047626c43f18cb286e313046c89536837f050400c834d08c100660a68141008a12640df863b0c7e190c80487210dd616cc11d85950032154426095370056143c6c889d706c21c0c33d81c109b60ad20dfc499037e151c2cb811b008a0dc413f879686e308eca18854b13621e9c1b8892f0fc6366a2a5c23b12e1151e0a08499029a01140df8551098200ac094813d2a6e36b42b2859b0c7a138e83a89c489b716f420f4499829a050424c863b0c8640242d98595226e16f4a078384893301140df912f0f2d06fe2d9814d828205340df834d0932136c31d863f0c864024853897b2a0a0aac03287930b29136e0df86f30282533c1a68fb5029a136c2cb811b090a32fa26dc141037e533c2628499008a1bcc1a6814d025204f4a1f8295042243847a28d91207a10642f789bf170e1f8c51244c5921221dc460888711ba22f447b4499837e0d340a08461a24e098613c82fe837f05340a0826108c24ba402281bf0f2d1186130814d028204f4230863b0c7e190c80490a72a0a01942b18f87132d11860228797008a0464457863d0b3618dc4e088f522ae1e14a1886f913450986436814d02820984156c63b25b109864368045047624743d3912f137e0dc43f1892f01220dac90f8d92829b0ab43759009029a190c0328261087a050485385d508c25764021885488c30ab432190090baa05340328261087a100e853957110a90ab60a68c1104c305340a089ab04c2190403282ad08060d34379897b129616e42db94e1052a0d341558461120a034a230c0b70a86438481e885488070ab408c814d008a26ac199c777137d0ab60a682610c820504156834d224e0bfe153897a855b011413087e91356050448e814d137e0bfc90f83650dce53a42b394070bb247cc156919f017a02ec1ea8b791bbe36044ea42ff808a09843f489ab028224740a689bf0e4a0d9c22a86e70dc253a44408567141a501c2ec91f3056602e42dc87e1017a0f546ef42619356053413091570dce0d4448290ab0c8909860a0814d080501de392804506ce11541a880770c8905360a6827f0282053489794fb28620b5c0df834d0de616e441c83830c7a0982179cc1f180a2f6c59a89fb090a0e42130c2790c76166498782a909b506fe58584c50c7641d4492414d8e4a480431b95fd0c760504022814d023204a409e88af222218f47eb86e72c26244c99e414d84f218ec02283672326115437386e1098a121c12c85670bb2219a0a0c26106a606fc199814105e619b4021834d02ba01140a6823b10ae12620a6c261069a0ccc1b08353037e0504021804905e6526419f83350cda0bfc8bd8b0b13961b943708c3f008a1c940a680cf08c23044321898d00c90bce199826106a606fc0a08043069a057402282f30b6608ec97484998b2e1dd44ce42f384c20ccc022834d06c20d441a981bf0282010cae382f31616272c37286e1187e30443219009214e01942ca85b729262152199c1bf06660dac9748a38888b103cb02840921490cce0df836b04f228e43219009214e0ac421e85cf00c906fe130835306a21b9c2a58261069a0d443708045066618fc32190090e42160c4eb81bf06c204f4381866d1f0e01ec18d82b521aa1fea0dfc045066640242c1823b04c20d441a686e10aee18ec32180650c7e541485394e906a60574436885306d609dc90f82b123e615a442a841b07de1104409867d08421aec11d89e9037e246a210c8270f9a126423c433384c20d341a88045066604644578989084219b483e8045069a0d4c0ae89c488430ccc0228261069a046445783511312571ca1889a309c61912199c26106a60d340ae83510dc21b9c022886d2b8e214c19989c528ea1082199c9bb2c0909861308333088a190c80485b30b291116199844504c2151c1b18693054e3da4abc4547a2ae01145c38c2306c63da42d9823b0236165c4ce87e314921dd419682ad1cdd111613c863d081e4ec41b3433384c2455c0228d85066650c4094813d0e26240437585b3047626c43d388d106e21a64497433384c2154441e8367179644da130c36504c22c2c4e584451822190c80490a70b2a01941b182b10b9d09861b29157025204f47eb85470de6252c480943f04c2008c04480b701820844482864305560194a1183328a8f0d9409e812922ae151c80486eb0abe160c3749077018251b449945479fae0d948ab836304ce26d4333912d0a8d26d60228119115e268ca18842109c7138c4da4421884201924dac23b13621be4468454784c2151c4da49ab8b064022433c0b70186) (ReplayFast.packedGroup 6 0x645e8843d00ca191480490a705622354293885486430d941b58277080d02b600c804525d64cc409d88cf2be651ec68382830ace0014133827104ee0d941f7940d037e019422083210aee08c430b86e10b664efc03187010ca655fc4d9867d015a1f1c975813b119e4aec8bf841b06ce0dc447489bc86e30d9c59e8b05074e2e121b3c31325c6108435d43138a3e19ca0e5ccbd18fa11b465c40ad803257cc14188cf281a108a00cc0191efe09e40e580ad021718fc60840ad83960c4c00c8f7f069e455c0858f9704ee3efc6fb8d23015a06c48f58367000a09e460886ef0c8659ac86884cf0a8a25a2189c36700323dfc0e5840f0009072e00c8f7f015a0d3c8ab810b06ce00144af8fbf243e01147dc8839039608ec189863f0c82152c2cd877525661ae2189c04500323dfc691834f22ae0d9c002827904ce3efc33d87030e6a1bbc37e84cc8397042c00c8f7f069e455c0568f9703620d9c0028fb9125a0f1c4af8fbf1a4647ac13c827704ce487c0e590a706e218fc8ce872f093216c42f486b51f0231b452b8beb18ca282c62f8bc101221a2459883128933429c0d88563129a22ac32d43718cf6015c322410b86e20d9c00280191efe09dc69180ad1f7e0d3c08586ef29ae0484b4a410b86e2042a207c279088a30421b8c36700323dfc13b8d2304ce02b471c8fbf02520fc41b88e8312290dc605680191efe09dc69182671c720fc425e85af1f720d3c1b3800512aa0a9c03f436786e202b400c8f7f04f2103c31f86432012429c158843d00ca16cc1b3440f82160dc600c8f7f04ee09e4133834f22ae3efc207837125b1103e20780191f7e3ee41a791571efe09dc09486cd008a3dfc1a78fbf0c6a09e44e2440f8b6602b600c834f1f7e02b420780050dde12647bf826722ae1c6469193990c7e09dc1b884450c86151486882792cd6133c4b44499881e00647bf80ad1f7e099c13b834f22ae1c641b880050dde0a9c1dc4445920e5a52207c0191f7e3dfc1338277069e455c38c80ad06e25a2413c863f0c86402485382b1087a01941b386eb0e423d249cb86550e050dc61a78d2302523d1483b86e924721bac002410b8a520062056c0191efe28e40568019069e455c7bf8279008a099c13b8d231f72072c2df90e711e22712056c0191efe09e460880ad0b7e00641a78f7f04ce455c7df871904f23a0c32240ad80320d3c7bf82771a46099c7a291571f7e1c6409490770dd209e4ae68f5c8033103c3218445003202b4002834d098a042c1b8849885e750d490a86e88217103c31e8c11081e111405686df098a136c31e801700564e2c00c80452776072c7e382f30215136e9539434898b006400295fd015a11142a38c10881f006400284db0dde18ec056834d098a01841b8840f04ce09dcaec890711ae38e44818e3a898b006400284db015a533c02284450a8e097413382770989151e00285511b0a20f48b044db89b6126226ecbfd183211345d444db815a006400294cf214e1114a188129027a136c26e84c100560b5c5f58a0b14ae30bc62f8417178202442268da289bb36140028863219d136e00c8461abfa00121dcc005069a3da41c14211a0ee0ee2056c0ad0c86118400c8005015a18ec377863f088a0d3421e96972a3a04844838545081e099c26d82b104223a4226dc40f00320014056844508c25a5c1a686ef099f05ec94644618032001405686ef088a0d34094813521ba0a9c20740ad815a0064022840f04f20bcc3b240ad888a02b400c8005299e0114207826704ee1184262d695054e0484377834d07060dfc0bd958d1f421deca8f90770e02364433144998032121e1c6800488c3006400295fd182202b600c8005088a04d409e8129008a2544056825d04ce11560e585be888b006403040ad803202b4333912d0b7d0ee69a486e9052a0ee2207c01904b90bce5868c6c815b0064030813d008a001409a812912a241dcafe834d04ba099c1dc80ad0dd109768678004815b1bbc3224073852a0a6415140619f92001200cc01900c202b480481870c86429c31d8065026a10f47a4863f00e502b612e801900c204d417980ad18210bce00c8061026a2f54179438dabfa3042179c01900c204d45a282f30032018409a8fbd0b26308c2a289cf17510bee57d8c1f18322d9459a8485184619fc1d3838c85e7097400c8061026a16cc179425d80320184098804504ba533c13891570cda1b8417d82c1088a103c5709008888b42f4857440f808a0064030813504ba19b48ab8351024204c4a67827105f63cfc15b8c11081e26646d6832b111619f45b28445104a2bec3d59322888b1af4611425d84ba18ec3218065201218fc00c8f492a0a429c0308135087a061c42a425d80320184222825d0de60d340908135026223aca6b90ce84bb00640308135168a00640308121026a04c460882790bda103c4e5929708162b7c36786e104b9111600c8061026a04840988c110c7a103c2229297130101867e4806086cf541442a406180c221b400c8367225e1154230863f0c863d2439086eb214e019421e8545141a0dac1588c0d181e301c2918a271031105e20b8c6488c300640308367225e304422ad3bb0aa2179c89b4367808a21b400c8367225e30443218f49214e019426e8f87133602c426d4403899e1fea1b3c061008a21b400c93cb123a)))) (q (q (ReplayFast.packedGroup 6 0xd34a6780450dde449cb3382af054e0e0c87893ef04760c7413c8e6b03322dc44ed8b1d16d22e040ce826083330cb412e8a4d139a28c40cc8a5084f32cf462e8a09185a09862268e5484bb0cb425c42578032018410a834d129626ac6ba85b9003e3d2431d864300ca429c37794cf0cd6095c89394f7059a215212bc0610c76099c13b82b11ed6215210ac061000a1c8483f801882431654056c8850d81027e00f84f080c301840568fc9299e0d3c6918019042a346c3388121217e5894007838709661a5436484f103a2027c4b34121815a0184a6782151ade00643388d1b219e099c7e4834f1a46048438c8f970d86041c97984b107b9085605695fd042a018405695fd1252006403080ad219e099c7e494cf069e048438c82771a463e5c08392f309621b0c08695fd1616237c4198159a5664364a8d412180c202b4afe94cf219e099c7e48019101e3042086d0cf04ee533c1a786f3079649d4366810d070102b600c800518a204840568c1125da0182090c0612ba202b46088045015a05640308fb9069e006443481210c6a27120acc0ad02b209dc0308d2304ce20ca0acc00500c200640568159226904866919135257a15ac2aa91ea815b4afc030c0ad00c2121a085ce39096216bc98f81d121b213c2030c0ad00c20064085812128ce59c2090c06102420d34867887b02160982090c10b003231440568045166a2bec5b28a49184612143d4410b80c2006441488b7008a1b141389467195e02a46f2840d2b7d02b600c806125d6001462882830f061912030c061015901de226898480c3042c03b80190242099c13b80610252095c68d8bfe84af048413b825700ee0014a67810b003219c42df853b0e7e187427a425780ee0014a678019069a01140308129027a04d44a8897500564bca085c0ad00c2006409e812104ce042ca248d8507e1042e030812104ce006409e813500ee011408582570e0216fc29b891884af10ac9c68454824301dc12e410b8032191413c8b76815b304403b846080c3018403bc01918a2006403b867920fa006413880ad21d62b52056c86d04e200640568045299e138a056cb7704fd01de03b80ad0032042ca248257024204d44758e42821702b4379807704ae470409a8c11069a18f4a70810a84af3f24056c0ad182202b403b8883003102b603b8045003209e47a9863d225e048405682fb0bda16cc25a91630b262442056c077225e0464022863d00323d4c0568fbd18462cd45b289fb180a30245d4819d0a46071a056c07700323d4c33a863d04f21c9405681310242095c306938d2221095e8e092fb02172cd460c8bfd180a2ea42268729194902b600c867504f244cc89f86e70dc21b941a88353084e10e43678a4a80ef02b413c8c11015a01dc1a686f31f9204a44a640ada19e01de03b8045015a1e5a03bc0ad182202b400c807704ee19142c0810b22a101de056801900ee056609e864502171c94215858104ae5a1c1ba40ad803209e45bb863d0b324c3c6674019803202b41a78f7f1f7e4564092810b02b20d9c00241cb8bf2003a0acc10b003202b47df81251efe09e41a7915922ae4bb402283cf11fe18fc0ac82af181e2d8452392d525dd042e00c80ad1efe09e49768c10815b00640568005069a21ec7e490cf024a0d9c08541c1864e401a085c0ad0032072c00240ad815a0064022810b299e09c48ab946706821b9c3708351055a190c39081c113ae0ad438182f5066a1d441ea91a326ed0ab600c810b04e24cc45a28019021621b409b915706a60d4437086e704e24cc41a09467299e02b40e0864523ae19dc6d6907d2cde1674a0281d120ea1dd42d788f4821702b4156810a85bf02dc03d4215a5d63042085c0190216072e975838c8217085413c810b00320b7c8ac86e7039648fc60841cb842a09e4608821504f2019400c810b05be45641a986e7025a02b49b08277119e51ec2b392bb087e08c48bf8247031616ec70c841703950b7e0228796842b042c00c9327008a1e5c31b863d00324c9c998859706d604dc3d7811b0a8a08547178ce2821702b400c810b069a57f443d81af85fe433a085c019021609e413b81af027630420d7c365253a0d4c919410b80320b7c392804506d60d8c9988137024a1b841a889d72466042c2ec8d8f035e242c320843d00ca3e048538d58835f0114056801926620d8c39286e106d604dc092923306a2275c08585d905be363c83e867b0c7a19ec7c090a70c0a1042085c70306e20762056c019008a02b41908343000a533c1a695fd10f63f248678137024a099c4a8907702162f4421e85450b2a06bc51e836717510d0eae683428683533c1a04343864202b400c8045081e0d0ca67946708410d0e2078321015a00641a1887b17a2108a1a1c40f015a2f4400c849922b20d4437291b9081e0c840568045087a06bc1a886e5025a1b142038963068512662078321015a0114210c42108474b9c60844218c861e5a207c321015a0064022863b04f257f431e96150236166c4bf836b0a8a41d44e78214864302b400c8321000a0d34afe887b1f92433c0928c1106cf1bbc4a64321803216cc83e866d064204941b3812d069a50fc1f7c2a7219d0d9e00c85b320fa19b41908125026e19a43928e83015a0d9c1b186e106a223544eb837103b217648048c1086e301048b982b486cf) (ReplayFast.packedGroup 6 0x566a30812c827b0f4c9a5413b8be633f209bcbeb18821284632413184a2435a096c6a70d4a034a094c5451e21049639383c32759048624f90a4821b1b8c32e4061ad163e32022c32d198500664168da4800b0064030834f000a1bd414e92231f9257f408290dd1f722912002c0190c62001402280190de201841a78d232ba24e648ac91b91efe3efc01585f510361d3438c404580320434022813b184d011600c80050de2043402281250b66165c83a8120824b01841a78d23003239c40949642808b01841a7810d008a006400286f11616156c37485eb1821011600c80611a460d3c002810d027a04a4b31802b04ce1ac4b4482cf0592496c2af85610c52049402284e2824b18b42db872520fa131c6d4867b003e5a1c277410d9f7e0182056cda710824aea030c0190c6200640228061000a0d3437a829d24460dfc0fe958d07b6034419380ad11ce4172056c34d24461bd40ac406180c20d34056812d021a006414e86f120025474867826711d6399a086c0190aa2361482e4061824a04b408680191b0a01840988135277621b489d9137026e59648ac85bd10c246e4118940d087e0584316818b0b7645dc14d86a910f104de0988135008a21b4030810d003206643168a0b18d2295c20b8c4b170e2cfc583820d07d104c60868137025a3614030810d003204c4138915710da22741a8885f035e5952098c12d021a2804096855100321bc40cc82591b0a01840868129027a217c098933d035f51243198e04833304b44268018825b00640228199025a00141a686f5053a488c56981572b1a0f6c82e80d1064e239a096c0190c5230440cc9661024a066409a886d025a59648ac88cf23720d4c1238e4a825b066409a886d008a006408685a5035e021c04280b7018651b443b88c528fe04b20d7c199021a21d409a81af00c22f044368045003216940e3965b141e151479e8ccc838f3edc0cc41af90da006402285f30d3e3b0c451836521e6599c21f856a833300640569293000905660ac837e815b00646138019015a0d3414e943f02523f2209bcd012be6166a056c10d00320114056410d824a00643148137021a4a4c00c415983fa28aa086c0190c52304400c8629021a04de48287ac825b0d2c6ef410d803200143789407021a18a43928541105e2834096413180321a3437896630dd2099caf0412d882e26fc4a78c9a821b006408682710c520c9400c8c27021a00142d98045003218a44368119026a0cca086c045021a0062092c0611821048608d8926821b0014316907d11c218a433d40ad8c521e5a030c62900330184056834f1efe3efc09080191f8204941b3401980c202b4090810d0dde3dfc13b8267069e455c7df8d23003204b40988f970d861c6408382110962462c0ac41318262018405681210dde3dfc13b834f22ae3efc69180190cd604dc9cc8e01105649aa09bc13100c2048405696951efd04c609080ad03323efa096c061024202b47bf872b088a160c3bd410d964a21ec086412180c202b47df8f7f04ce0d3c8ab8d230c760064022800525c218fc32190090e421bacaeb90a700ca0abc1588577215a08547cb8751220a041c979918b1b220484a328895025a3ee45b08c0f1efe0d3c7cb81971f7e04646038523038e27da096c23b025a04c44b78b6b13c22b8c5bd814b114d04c611d831d17062e0433f826a825b0d3c7df8f7f1f2e065c08c823b063a09f436a8519025a2c144de814b185904b609681c712c20cb44e6412d93fe311c4d68e6914a1048600f85b312b213ba056c061015a04841a686ef10f63f2486781251299048600c80ad00c218ec002864320121c8485380650cde1c0c090812d026e04942ca85d90baa48cc7d381d900f613ac42a4121808a0184002863f003202b4390863b0a82402433785770c8601941b2835302422d846038c0f148e0cb44b041218bb248cc0eb40ad824202b40988199035e0fbc03086ef0c8654741a694cf0c76006402290cf07060dfc133817b2b1a547c7d1877b1b2252a20d7c12102620664056825700c1066603086ef069a04a409a83ef21b904c67e48120815b04c4056806102421bbc1a6864320123f240cc859502f60fbc1c1419980c20d3431d93cb035d04c603081210e561dec2c189072d2d0486056806100320114002863f0c8640243758121033216542529449114a08441b5813124950846030863b04ce09dc71c85fd267a1ba20ccc061015a001409086eb2012190c31d80191e9216cc2ea81990956576458580491ef10666056800500c218fc8048f49280e18ec00c87210a821764321806506d60ac48f984948243018400286eb0e424024321863f015a18ec00c804513564f2c2a0819b024204a409e85330abe066413383610f6e0bcc6c884031f0e02acaa984ee8333001403080452012066c090813d00321c842a093cb1356190c31f836306a25864a2484031f0e01ec18d41218032596c1b240ad80c2190c10881990242006410a94cf00c218fc05682578dde0fbc1dc421180c2190c00c81990242018410a86ef0c7e0d3433591d304ae04a409e81350421095e7e4821483330064030872b20fd048600c8215299e018431f86432012095c090825700c2402432182150c7e0d3400c866b0b16474c36d8061042a18fc00c866b0c86095c8e990090b1615dc31d8065214e)) (q (ReplayFast.packedGroup 6 0x457460e450d8a1a1f2a414d5e70699206e2ff834c9033179c9c0895b2771204e37786570eda0a149f4921c901f1bbc7c98657050a212419a47f18976096a3f4c83903ad07c639681f107f11f968af8aba8fc31a0c63347a79b5a13c2358c6f50d611e8e33684bd0b9d1e0e39587a286070c0c2a24777aad61c0c3c1867a84531ddc1fe83f704520ef434b41f183e21e5a310c5f315de034c6978620878f20e40ee43b9a99243ea19fd38106fa1e9c331409d86aa441c3689123078e1f841dc833f01391f862fc81a720ee09cc05194d88f8f067455647bb8efa0f042de90c902591b169a38fa902b513beaa286c4888b00143d783bf077a3e0c86090fd098e13bc3dd84370aba44e499b84448f774fc47d493468f6f2b14a6247a78552531a148c355076a48a2138d1bf07821df47b982910b81052613886c5029206cc00981be8f271e4c13846b9aad6195c1f687a705524d8c1c18b950d72050409c943c8f6b1cb43bb944d0f2d1ebea6492bc8f5b1bd432b829d0b3611543a38f45005a1af42b346978cce034c34b921304b51b3e1ab86ce875b04e41d6856a8f4f0cf41a383ed11751e5e98e8ac28f271b8c9dc936325a11e1614e86f50e66549c92791d502b51e0e2a88777234e042c96884252d1912e609c84b885235314148452f8cd602fc257852f2ac91dde1df958e8d73513cacd90a70b8e145c0a080d10d7211021f4c733201e447ca9c8339077e0fa417d476d8dde1d9637186e72691179e9b181ff0d89042e89b8551234e049c01684b1021616bc98f85e721b213ba0a0d1370272049c83b81408a97154436493ef0dca4acc9b18f630702152c7e343f1853a1bcc26784d70d3e18cc3368f7b2cea0fc23abc4b323411a6e8d3869a8e9b11549978437027215b235ec359020a1af23a3c01323c61b9c86e473f8a4647b2394c72929751cbe7bd909709e51ca63da8ff68e33148c8fd440d8de61032338c157043e064a2eec6710a7e034c2ee95648e2f162c7e147138aa60e1a37cc83718aa2e9c5e946db824604cca468273266e4df2368c3550796441a367c26526f91b3613990868d93458c73693ef256607ec3e846c58aa24b42052c43701491b0e0aa8a1e8d834d8c9f746bd853a488a35cc2d12afd1ad602782848d63488c08290dc8d531bcc1aa8efc8a5b19ac25a8f9b0a5a264c37193ef03f64362353c0ef2b6643548d946a3a0d22ad2053c0a7000d0076161801c8d33028c19a469384424f6a129d35b04a60dfa346c2b305623792339c29d0dea0fd4a93924f0fc919be7c5832e868b0a9c1298344870f10941c384b3164d196e9c585b101a510361e587ba839b074c0e6921b0819195e0138357052a437232ac66b24aa156c3358425096613b2329c0470885169e054916b0b4e076231ac2c52b7d18764cf84ec8b9f284432e42139f0a04bc11282132522173a30bc1a7023e075a2fbc1390fe117d67a295ac8bcf13ac92945cf825e4a040eb84eb26f215aa2e2c33d069d169e08393728b4b466c9b991b6891f123c903458d8cd6171480b90368ab7156c9a742fb86660bec1ec4581896a585a2b4c5850bd1151e8a785810a8d158616392368ab70b3c8e2454b8aa2428c7cd453b8a7619c425a8f9b0c8231da04dc4b5295e4934371809a876f0b1c883943b23060eda2a3c66b0aa210ac9f781fb2bc514de16393c70d4648da294d0c71b9e53044508695046a2592293c04f212204fa271d09527d1137e39184da892b0d6c24a44db8cce3762267c6f30d3e0a74319813a899b16141a144c58be64cd2260c2b7163112e60239136895708cc2c295190a12124c03cc07901ee1522252c347067234c406944998ace478c2b2940d027d12562fd95148917154441e4487886a21ba14bc5f7052d06b600981ac881f19a4207429f8bee0a7a242c70113f111862fc8ba488ab154cad24445a57a137a21fc50f19050cde05b8336887347649da4423800a4222144c03f05110a5e1ad8296835b03040d6442187c2245a04dc09b2b6110460f39004881f0344ac1440d854e280a203d5d52971100e11a906687e3554432995b887df205c32643e99bba16c432b43c3a95e50ec25f43b98cda0b1c8848b6f15de38221c6c881286202c489b917886ef1a0c4724375931627c40fe8bdc86e3349c2348e9c86d736142a8933486cf02ec10d81a3238e0762095c12b28790d8e0b38e1286c314242f44353a91a166a1a8c5a70cb90d3e11283fc869b1b8cb3d856a864b1c9c1924343ac2e44ec8a5840909810d062b391e311a509c62a88271284d0cd600981391b4d0beead482fa866708b445d407f86aa0ed48b6852500fd07c60f8837c864b1bcc3a8429f86ae0a7a190c5852a32585c821431b876a4d6a17fd24f20660df217dc22d2c361db2179c2b506ee062a166c23307e90b2610c93da855b1f74788429b9b9a0ff2141c6691ea909fe247848a84fb19dc7c29211067a5844112949f1f7509e6764960a84ef52dcb3d93b2837306e41fa427196764b42135c21d045e0562133d1cb1ebd098625a8a1122c50976163874684b312d48b18e6d058a00b471c85af02261c5a12bc5b901a5091e3ab90c481930324565844d12e508c6a2f804d29b1085624785928423127c33e888a83fb15ec7e841c78cfe0062098d03d026106be37980cd07a61d420ccc69f279d) (q (ReplayFast.packedGroup 6 0x384afc83e900060384afc956b052a0aa4088837306f20a9c47d838d026e17fc21d94b2826f01540034111800655dc070c63b0b3644ecab585be8147126c15240818dbe1d92025ce331a920db40ba8dfb05d604048e440038006190c55c4003aad6012c15980810e66000c1fe404b827604dc37a808100060a741df8241209a012c9dc851720a9012e09b80810e66000c8ad862d053a04ec1df83bd0dea195c1da8fa1014609041a3862102b620e4088804b0ace39449878f152bca1862025c13b077e056c001811126c620e405185990ad6356c0eb940d09d607145054003826e0a7409d83b5077e020405183e1045a08d41f68003204a51447c0807b0172004c0ad93d50ed615ac2cc930f04cd000e09d83bf077a020411a80d307da08b409b86f50cae0a7430780a307c20ad402582db04520384911876b1f1e159c0ba930f1a923b940018eb681c30ed41df936302f2056c08885b10ace4c3c73180e114d6067454b404b845a0ed41df804b050a504c009804f02b64f543b5856b0b324c3c8e580e0826f02040518137039a090639983fc826f04ec1df8081014608d409b82411f0201ec023801302b61dac2b58c108483020409d83bf077a08d406980a3026e191429a85d90482145c6e7424187da0ad41df83bd046a191411683b50096469406985350bba429c271885504824c3c6f38a12848315b424c88390ed504de09d83bf077a020411a80d3076a028c3228535026e14a41a2413782760ed41df83bd01021ccc1f68235014608b4322869710b6034c2ee91ad0b6206dc09b42298bb202020f8c02700260a1209dc081014604ec3c281cd07e904ee040822102761bd414e96092a4d04ee051813b039b0d24322413baaee020206cc37b0d89020605183e10b3615fc06c81bd02760efc1da80810c8a183c37a829d0cae03840e69025078e488c1ac81dd16fe04e403d834705623d7a0e6ce7d03c23adc6a481cd01be0cf49b3904d1d9a13dc18541e183c6078471993631cc507361b687e90ee5038675b83b5077a0f841b683ed1dca0c1c147878d0f42038481294511ebd038675b8ee5060e352415a80e1065e0b6c8d288491bcd02061df83bd037a0f843988349223654e477280d30102352481294511b723a849ae8831039a0c14766408189ee3b9439886b7076a0f840408ecd18f6073639883b504523f92040c0e100b206f41b6808104820c149ff8eb70f3e1e7444b8755101638cc6b081e71b72073c731413b839a52fa06cc0a30afe166c1f0836d027640946dc81f1077a0efc1da942d1cfa0364139860f0dea0a7432b8eb704920b6c19e8ee5060e19ba124c3e106da0b4476682490f1a1e84a0a8d5e84e750b488d864483e315fc2cd81cd0c8a0d2457b413b814615fc2cd813b0c8a2b1488d413b8dea0a7473c8657039a0ef40f88ecd1f422fcc16c866d269204ec3738a1d260107c60e683bf053a3adc6a483e106da412c3c68ff10f421d240f88e7d2ae637ec35e8f2f0b7d07c6823823901da3b94a0a8db8839b0a7475b86f50cae39e430783e106da3bdca938673264a4d8c19e93670f1e398c1868ecc8147028c4208a9881471bbc32b863f0c621cb47e1836d0b2a07c41d283bd077e028c3b681cd037a1c0ca9c80d304a6105c143831b0d8a0e0c1ac8445067a572415a82f704e616fc25b8ab5062621f43698dbb1a963b3c77380310eb10c4e396915b04063f0c2bb863f0c620c4c1bb8c4c86271cb48ad82031f8615dc31f863106260ddc26b8c44888b1bbc31f8fc30b2a1cb432b84ee882f0efc7e185950dde195c318829127c219b44078fa1056a194435c41cd81461bbc0f883bf05223f0c0e6859484a701ec05c9402839b1e4c2df40a383e23f0c2ca86ef0cae18fc148872d06e60a9c154844507fa105c12984ef2b920be40e680a325b513be3bb85be888b0aa4222872d0bb51116377863103e20dcc15482a705220efc1de8fc30b2a195c396841704a613bc1fe90fd05f21112277c55109dd111631f81f105220aa43778631082e195c1df8fc30b2a1cb40db844525ad105e31f86311f861cb41fe83a50aee080c9f087e483e307c43da87b6826f282c59f8c41026e105c0ce8e5c910721dc43a91da853f0b0c14f487b805202a441a932c8fd34d8c3f448798cee5274b3748778cee17c4136860c90eb1b8c7648f4490df53247b3486d84e60be2434c2b724c1219e2f68ed704b109de21a8276859309d433b86292ad60cf49088d37179a16fc16480a3052a0a64a278e3925a20b640d485ed0f4600b21bbc377062730c46168bad18560c4ca92437786ee31845e18c670e5231aa3f2c3770fca31321bbc70b22be210c5db8c49188a2f943a1837690c716149418f4508521592430c12f086a4e2242fc43123b5215e491892090a70ac4306484d9f123072420c6ef0f050fa6399822d25ee0fa241bc13f1072009c41943e9a0f60fa216bc83d0c5218ecab58675086a20dc3878c6f050e0b5c9a18cc0907b3d54334807e906f19d421a870f106e55ac2f6949d054620cc13d80cd10724d5a41bcf550cd601fa419c0732bea0a8a417c5ed1c11135e91793d9244d012e025922c870f18a41c344cf893e16821c3c5ed086a5354387827b1e8a001c1c3948c87e30a7426784d70e02144c1f8482d88aa555cb00942a905717b48b147cb8b9a) (ReplayFast.packedGroup 6 0x179c1be93b924723f1a033c9df08be48e406880cf07b61e5a01ac59b0afe429c78480650d6e352403381bd0d520b44766885908da4fa436b8f111d420b741829051006a024c6dc40678afe166c11d80491cfa57940fb40498afe166c02494c908ba3c2202ac5bf22762a6a01bc0370c7e2ae2025d13b09b901262bf859b047639f40338d790fc601dc2104037853a0a6400386450dde015401b87210d52019480490a70b2a0aac15482a70092151442a940d2272157481980a5263656ac46381af21f9012601b829d2b86191201bc0490a8a0a7432286ef0532001c15582a9054e01f402580370b2a25dc37f8f110e021f74180899103a604143ba4037800e0a6414e864500920aac15482a700fa012c0de85450dde0a5409c81271e8a00b42df85e7214e101c40c9007118e1e8c0e981d1050e0e1442a86d31a963b9c77c8e7f2a423c0c01b90e88097025c2ca897700963b9204bc5450dde4fdc2df8551227644dc20386fd118e56ac8538287070a073c8f980a50fba1b4c789407d854e0aa41558545053a19143778299052a029c0a194c908ba491442a897d0b7e154495994e505f202cc03e80970bfa48e203ec13f005e4acca7294c9248a050c2f385510a8a215411d94630d56401c51181e51ae6548418a807d123e2c8c1d48a6e80fb39dc68a8d931cf613ec03e8aea81671544083810904920b9c40c40a784761514053859512ee579415640a7a14e08ec2df85e7014a02ca024c29d0c8a1bbc14c8295000e0aa41538de5014e050ca6480e1143220e4a6680491e8a04fc99b824921420e02070c007052a0a7415482a71bca029c07094c9028619e432286ef053213d40248f45027e4cdc08282490702025c80340e18286191437784372ac204fc0708248814f001c15482a71bca08ec053859512ee036618e8e7c814f0a9c155829501b2029c09b40d9853a0aa41538de50f5e19143778295086e3d140168567039a0922059d1f312f90156059829d0c8a402402a859481ab07740ed81ef140d02ce0598a9880974fdc2df8e330096079c0ef81e303d6398c73e8ef703563a5a02ac29d05320a5400382ab05520a9c32280b300ca402485380550a8a2154a06913910a240cc052931b047606f435482d101aa16f487e80d925c6187c072c0e50a3a147c52940e59482290a06cc5450fba351c7718db729fe0faa06ac6a926ea4aea052c54510a20db46f591f30fba351c7718e9f1c6204040f18fea80ab429c80480650e421bbc2648055037a02943548f4505a203542b58855165e049c50c885d005a0364809875106520dcc0728d91292a16bc38e81d110fe0c240bc810b02921e1c0b584691c5905e61b88e9a82170c240859433029333b469991971a89042e3a4874b0f7e1d543c88db51b6214046d040d5814a3d1439086ef084a035202ad0090e42042c7a2855f0aba215402a84e90e05042e3d787210dde035683f87510bfa5102059c0d50165029609c80a481ab15442df40b381aa02cc20385be8167042c14e86450dde0d54a709239054e0aa41558295000e08ec0e58525050e17f4a818149002e47cc05981788397001c11d810b0a8a0a7432292390dde0d54a7082a705520aac14c85f90b7e179c1c095b709320f2407f86fd25a2034c1cb84bb0e06193c0bc91f3248a2154178414986aa4d8c1d1410b853a191491c8295000e042c0e5869a82170a7432286ef24720a5400387af01c217f206ac29d0c8a0a9c15482ab05320a5400382d10216052406a867b0b7e090413391df2295099e85385e7050e0e1489c90e303a21dd40bc4241a3be44ea06ac299052a0b4414e86450dde0a9c15482ab0c8e19442df85e70282206480380730e021bfc89c92bb01aa077495991c681ab06f498d8dff039e1acc06a817911d20904133861f146a28bc51f42679bfa37a464393951bd909062a288510c3e28520a4c29d0c8a052433d85bf23be1da20a4c0070476151414c829505a20a7432286ef054e0aa415586510b7e1da42f3848b02921bf4adb8819200e033c0ef87031b561ba43599337005e05e4a908d7323e60c5429988551476339c26a875d150e1a2c54641798a8a1f7442b8ee329fe36da085c295053a19143778179234e0904124802d084a042c2df424986b23eb2120c29d0c8a0a543a681cd8dfa41fa0bcc299052a0b4414e86450dde0aa415580070f5e11740bc85fd050e1ba499b843729a601245d088fc82f30a7432286ef01c3152c2df4007800618f4001863b1536000c070808102f20734003847f04a5073631d859b0afe04ee3148637027604a20bcc6f307820bfa09dc5bf1c4e17b436440078006038409d863b2bf2092cab586290c6e0fa416b89d302f209a413d82af0c02181c3048693000e20dc0e641798c5218dc1f4838d0c76020412582b5067205e40e685ed0cd20a8c651942482f302042b586051ab60fcc1be93630389038615580030c7a0384001863b02f2166498781432ad62d6431b82c916b20a7431d85bf1c4e513c2f6866900e505e6001813b2bf20fa4001817901c108a6334882e82f304ecafc883d10b618ecab5829d053218dc15482a70d2608a421d86050bfe20dca538178845352740e6c28702f331bc668413b8c76166c2bf882d0c6e04a637c812881c3000c31e800301c218ec54d4111867a09d46f240e18006))))) (q (q (q (ReplayFast.packedGroup 6 0x15f47e541b39ee21c1a0cfc005156905e62b1937282bb118c02492fb08ba376c014815d04c505564388cd8827715742214117802a509203ec59f0b7d01ce0b6800e80370014a30800700e6394c31e8d37009a1b3ca1c863b28c203fc00d802d081610a42c98fbd0275006e039833d27ba17b431b943928c203fc00d807d0b19006e0aa8359005201cc7298d37009a18f419e82750d9e50e4a3080ff1f3221d436d85bf022e1b0c00d86ad05e501cea308005000e19a42f6946101fe05b431b8629033e01cc0bc89af04d20d5c9bf82cb037e19a41ab937f0bda16fc16581b30fe106fe826895c836732442e7419fa8c203fc3be827104d61eea0bcc0ff0c6e18a433485ed02da20cc03982a302aa055c1de936920462c7c0d989ec81ff001407f800701fe05e4002816d002200846ee9461027e067ca3881bf0c7e24120dfc16d02f23774a308011000a03fc010813f033e008c1de83c1050a070433581c5037e190c48241bf811602243328011004204fca3081bf1121071606286b30c66042430d41c1818a022c04490b104b5067e042808707823fbc0e2887281ff0014483889b046658e40bc83bf077a0f04399816d033e07041a792b504b6072c2b485170b923dd403a80ff039a18dc2f1853b243e50c417941cda1621acc8d2861a8397096c28580d300ea150c34884530c3507060bc83bf209a067cb1c83bd02da070428b825a83830a2c48389d8833f33fc0bc83bf0a1e41320bcd599000a001c0448021011603040ad833e82db0ed40cf83f5243607bc1aa8e932ad656ec73c916d02da1a443e8416d852200140b68178835f2fb45f78c1d17e1067e148800506aa3a4cab595bb02da39e48b3817991162ae20b9c66b2ac905b690d83551d2655ac0b68733076505b60b683b507ee4744154824a82db0ed41fc921b07ee0d5474981ef209a12ec87282a906f905ae31492111a6e0cf413a827d159905262c7902c828308048c8409b8bda3b5c04d82c7221252bc46591c5254a514c89183b716de14dc7a384c4826f19dc2f68889058e527412e8e6d046104a69e195068217222476040818da20202084c01105bd040e5348a6e81eb0a04136802c81cb07740ec810716fd02b689d85670ada155405640e18c7e036e002924281b3001455c40d78cd60982059d0a5081e4692053c4312939027665494f51915025e05488350aa240eca2c8fa48103026c2f69569058e3b5c23091c5254a0c9c8918b6f0ac23d1c5d5407d9ca6109c31485ed0cea219c130406d9d0a1dd2033c39506bd016624092fa80ab33e46bd80551a3e05cc67d40559af605b467a4051ac9a1722027c01303f1012e98d90c08093117c22e80bf2921010e377892a80730ee422e403780b2017c6a14035806e001c02586f300ca195c01a860f0c5a18c42cd857f025200e43d680430d7a38848cd8b7f10b2426c82c404380ca01f4021885920b226fc28390c12bc9010e6a48eb70252010c05493e900cd010e6fd8033037a13241b68db9013a3a849f4923122d619e4204931b218213c201cc23b01b100d602586f30cae019401b840d000e00e4024804f0b3615fc3228eb70d6e1c8c02e90a71e1200d48128b3700863e0403d80f51b723c4473e8ee509b613ec0f087ff01b63b3201ac6450e461a7463d8034809f06f4379865700ca00dc206836d0c7e1db43909009214e035c2ca913907a604e40938839005a4ee420c850f009e409459b8f8105660ac402888f90b3e05043ff82f900aa16ac0728b4300da35fc8258e590f16079c081819e80ab0db475a8ee31dfe36dc765803d0eb1014601684b10b81013e03288550a8a55bcae186b5056901263798049012e429c027804300a20ad442a86cb216900e60258037007240242bf8081214e3c242b384dc807300dc00380d707a6015401c9025140e077201cc0370b361db42ca80550ad6035c1e883d3214e1c84032840d000e029ca06815b253e385c01c804d039e1c0c2dd917301a60ad470d8812807318fc2a2885118e606f41b680b310260abc16d870305de03846768d3b007234ca070c54510a203840b383df25c503862a287dd07d636da059c2b52a2e0772053c0d70eda18fc3798657000e570c95e94d32956204c99b8249056a0e0c33586a7219a4d8c0ea4055806e166c06b83d30eda1654379865700aa02cc89b80a7008e50347f0943e8167166c02a80370165035e37982fe81671db42ca8f8704a5029e3d794d3005a4cdc12486c1070501de275870280ab165401b859b000e08ec853863f00ca01542a2831d1bd5015637987210eda195c3d794d3005a41fc124404b806e001c03b804b0c6216fc02a86b106aa029c608409d851a035ca23878a80fb409406a40558c620152033c2b50e362514a8b95e4809701dc01b80070096019c2bf8645009216fc04090a7080e3c2426e836d23c6179c1be9007268a033419d807b047e1dca033c077006e001c3b680b30286019c8128b7f1f022a4a033c0670c7e1bbc05989771e12388478084011d6e050c1b6807d10b2140c78a8287013a070417f40b38dde1d1c04b812721ba0d542df80a78bce3f1c1be4097a99204fc99b8e648097025c2bf85bf009602968538f08812f1db4049c567153101de00380370b361db42ca80770b7d01f637786570c7e1ad415a871b0f2e20e49e2903080ef) (ReplayFast.packedGroup 6 0x172c0e285f3026a055425a955b0d9219f436f86e70aa247d47de8519036505563829002826b04a431981c48253040c08586b7037a0e243078683183a1c6441f884504c21fd440493bd03fa04a409a8c11188209042c041358712055460089a928d604d45534155837a1c142e584b50a8e035c4ca86e30dba16449f781151f624acc68e85171f8e2c246e98b6082531c6460e883f0d06211440481fd0fea4ef440b810304c2183c08586b7037a0e2438285cb050e04a47ef92350b7e512446b90a919be113c27f87d50f86107466d842b18222a644ca8a47103e572496481548253303461e91e918c9040e31e810b03920ea435b81030a461c642bc82470366173433e88030fea4ef4094805b03962ad441586251551072e55a882b155904a633e812916ea20ac5c841298cfa04a43128b8e825320ac3128b728207042c0e483a9037a0e2438285cb020620fc60e81cb025218945a941cb80b62a2c3128a8682071fd49de8817021607241d48103046207f410481e710023d34383867d0396016c11f8a8283972d3c4158b5482070ea41c4870503962b2c081966116990726385883f108a205c40481c924d247b429181cb000a29ba0e5c05b15161cb4ae4907f0c4a284c55a8fdf150d072638588470f7a20fc0e585770af255240e4805b14fe10d48a58a8283932d3cb418b4c82170a5c0ef810b039218bc5f442998b223f0a085c1bd021618c40ef429783be06f414b862502150a5e31c81df97d60a5c0e481de852f1adc2e58b9d0df215e48f683a916ba016c54a41df8c4e07120e4cc1d107e21143fa8809277a07f40e48be3131e2fac39e8bda8393307441f884510121fd49de81c9037a18e45f0837527762a3a0e4c63917b1042e08581c917361a0caa18b4b00b629f20e4c5230e3215e48f683a916b6016c548410b93e61c644f3409b8bda4f24417869103bd0086013802124f2013a047c08f04160722040c09b02160202148c63b04c106fe25a8114827721340df4113881604ea033c11300cd0a3e283902882db10c4441407f82da01fa13bc73304ed0a366c5903a8517362c416428584ca0a5a0d6c02703590a0635094a484fb559c190418f8be6063a13bc0bb066d09ce2c78b5884e30f9c3d28fb284cf3a4c446925084c71eac260412997762f5c59489ef16ae08340944261800a2a12085c3bb02150206004808084bb2abc31d8ab083331a7c378811b0331096e2a89137117254040e893ee84b3001454d424b94b619fc52e42498c7a19ea123c681036509062c485870c7a26fa118c005044f24fc31d8944839b25140e68947048224d41188943044e24f4291893b0f95089e49f8939128a160c12089350462250c4a3884f044e20b428f89368483190c4a2423f90562ad2118c63f1289089e8fd86251281088e0b88362842f001454542158bde18320fcc235044204942db80d283ef4b2c2b541a1a0ea4b2c0d041f3800a29920f3c57b22c9039681280e483331a7c09286f1033104de13a813683cb14f47e741e180c210d433a85850266115493780aba36e02ac8f7926a833317ac3348199271e50a442d941d234a5504b3a41cd8c6225020ddc0530882161c3e941a58dc6180c2b541938056005c142415fa76e352a08fc1f32859046e3938780822b48f42df41118a2e034a07ac631214d03ae002800702bd03560028a98815303ac0ec40978e425192004c541039a0444004916b1a06041c06a80870152025c07a8427106a46846c8839921da463204bc637001245ac681810701aa021c6f28277022a4a3c88894b7084e0acc01682c3012d04566f283170012340c043916b020e09dc08880d5015206f433b82db0356069416c948f10ee16b421682b3013e001431d81e5042a3ef40b19328822300246818087039a09d46f283170222069408a84ad083d045682b932a822318dc0e680091a06021c8b581070dba3b5c13a94b7084e00b41618de5056609dc06a809787b206ec05d80cf21da001499581e103ca17840c94009812e079c00480d5023e049c31d863d1eda25e206ac0d50bda3b5ca3080f50c6a00b206ac4270ead00260f380970c6e22241b4800910f607e2004c0a903b607bc04b94612076079c31b85ed1dae41fc44481110c761cd412c8da7231a06ec01381150dd21bcc37887110e1a121456f889f095e45dc06a95170b2e046c00441e7812e518483f80a90cee41f47ac86c7116a0b0488740978cee025c10b822303ce372c0fb82750152076c27895bf1bca412425695a32cde069cb2941f7812e06140f388ef086a4484113863b088d079e31d868d012e089c31b8d2503ee085c0b180a909920b6c11895bf1bca0c5c40a82a90c5207149d281e71a96091c6dd41e7a76e091c0f342318152182407a93712ac507de21385ef2abd079e6d986111b3d025e04b86770bbe1c0a04bc6370222349498d81e703ee570c00281f9098e025c1189121023616746674231822218f402541f982224c6c0f380a90cee00ac0148017084e1054b29911d060608fc24780cd208a3fe20fbc637022218ec39a854083cf4cac07d81e083cb45ac6818107015219dc2d385a510ee06ac43c41e1a6564684216854c8137222404d41dfa6d20bf20e9c4a10c95073613a95be839706749a641c5800a2afa0e0c4d90b861d3c2a29095087a50346c19148837f)) (q (ReplayFast.packedGroup 6 0x7e626488a883eb03e411e41bb83761a2433f8c6a838f316c3158c5c83771f846314007800a001a0dac5451e25026e0448889013506c602b800e82b3098431d8216829b0b2412e4111825e10e2076d125086a09ec1348f0d2bed031e314921110d2071205cc35b0895006695083bb255a00642dd82ec80330eec00c822f044a08cc0fa80030e4e02e437089311f2222b40da802722060b4a05cc3bb255a1c9c063401987764ab439380190b6608b411a80b9018f1c7c1e68110817300641168065046a07d400286df0dc23e4454d85b329d6419c2b3401980ca000c39380050032003c9008ab8803302e41dd80650e4e00640638fab0e3d031e00286df0c6e46d43208498803307d411c80fb01da0eec3938af31f06411c00180b900ca08c49568203000a05342d48703087e16bc9b181ad036215dc2cd81590dc224c412482c32a5e10cc54a86f1038a1bcc47180c70376052c6148c350cfe00620ddcb01038e2c420acc71f0ea20564313867a82b30014142952f002e21b41cc8614829b0eec39382a5255500665ef8019186d02e612c80658dd607b40a486310bb218fc31d86432a0a429c032814d0c8605242ec859503760cf40a480030c62176431f81590c86429ca8281f5044202e20ddc0030dd618c431f81590c761c9c1c5867b03764f443a841bb8dd602f406891fe82b346fc3be956b01861aba0a6d50f03122fe205cc6eb0c76190c03281490e4e001442a9095280206ec4d34003800618c400186f10d3e3b0c2658125201a137c0fc800504ba2a5456385211999000e0a680030bb20522001c6eb0e4e190c85380b900ca07b40fa81490c7e056400295050b2a088442a90952846000c26595ab13ae138c15a422193ba03cc03d942d09720cd20acc0b90466053431f81490c86543ca82818900ca429c5fc414d81b202e631b801b0c7618f40e280b9046609ac2a286f9279e222c7898f3f136e32d43088f06817318f431d8637017208d417840b98c7608c431e863701720bc42d9822d044205640a68e5b111505369e7801b20e217b433480051ca60bbca4e9437029a469406884bf20ce53240ba42f18b36151437c857f1e2102e62f680b905e10a4e134829305690bc6334885285df19a494242cd8a2e1c7a0c6c22d031909de2dc91bf209a0f0400282cd000d095e2db812507764ab413b825685db0bb40fa92a085db4134a1b42eb8b2653542cd42e7a04a1b5216fc643108200d216ecb610c762d9210ac42904290a7e2a9907884db21d4136829e85b319d49b6429185221dfa144c29105110b5e1488770801b0a4400641538522054a168d1f3031608c2165c4371e890b267d78a888583160c0a442ad8e4a4802152c6e11b52170214ec00515590a5e31481c481232a544e980911441077633a8e84820f13ac0ec81dd020e05e204dc2c70102026a148c29705210a660028eae852f001431d88928523001444c427d8dc615542a8855303ce0f0c34c802c847f0044aa74219a23e16cc1e282fa8113022404580c3018a3632105c775046102a67c080a900f508167b792e283fb1f1c53641e7805619b42fd82c50cbe33cc33141df9dc23bc41f18e76803b007400741c984320fea023c56d008e1cea088c1f5022106b64328340831f15448214155817a40d20a4c63f000a3f0c0aa86430292057631d8a9e8293063c14881df035a0574113871904ba072426b81491569063e31d9009157505763218163035a063c79a8fc30c762a7c130814b089a15f40ae8e4520ea380a0efc0050c762ada0e5c4e50a890086010940c83933f0cb1f41b988ba117c0158648829306e40a4850900f106fe2bc873e83731cb47e1823309262d6437f86dd1e6a402483580d70a5e0acc0dc41ad800a3cd431d8ab2831f046431d872d0dfe1b841b286df20122a64a9a913b0b7d055631d8a6282a315ec8f6413587721162094d5672a32410c13e920b068502ae937886108aa018421a86750266452c055410b800a2b1a081c00504b9023e0fa9012810707d4503405f82061324290883b0d0e1a142e5810b0d6e1c142df88210b3e023c104820b040a017ca5885c719aa07ec0ff83af194e1044650405f8a1e144c6708cdd0106017c2028744811f1c142e585bf0b3e040c26486b71042148441d86870d0a1a0c08581bd0ba232c440188051002418456287790fb61fb47a6850f0a26058c880870b29ce338466e83b100be101425487d50fae1f243b7876708a2023c2bc8ff30ae5042e35b87050c8e1a044108f9519c9040e08180d90c62055409481c5026a040c085815123d2098462d81738a4615e412341558252040c6054151825204d40818155107e4ac462d41358252040c08581bd026a05440b981bf031e0554401883f03fa539c4dc8b8105322c0a0c7c66b0d6e1c142e584b50a8e14b406b842f031e06b41ee95c916c506fe0b981510252040c08587052a0e20fc0aa8547181505ce09a862f02a304d40a886310252040c0aa8803107e07f4a73950718162e0458187171371055609481030fea4ef461d4151826a042c33581030d6e06f41c487050b9612d40aa80d70dc61b9436e93ef037e4acc7b190f103f649f428b817309e247d433094ed05da05442c091190b164e048f34155896a19ac2f982810dda1b24373855123ea4acc2a64135821619ac09481030e0a) (q (ReplayFast.packedGroup 6 0x16e42db8003201e3774ab584a4800716dc2dc8119024a000c2c2953123c9049608c877d078203fc001952b163e4e8202ac56d0bd21234a0c805481030b0408c947701b1000e1608119000a03841818ac71136274c0038003033e04945108081038a16e433f819911da29b20ccc2c1033e19fc09283032546065c15c90f70ad60b1c54a40818582049400182311546299c0a5940701010496160832881030c0c16089d3010229b40ce812505aa4d0c70385b9036d000e16087332b56000c0cc8ab88007564c16081c50e6656ac510811904622a8c533814b13a603845638a95000607dc13f958a83ef0464134803904c6099c2ba87eb0fde1f6c3e290b9064e106c0fb8222868338c40b28e7a836709840d9433fa5fe14542a6433b88621d0219bc31b0acd0cd628490da86670984934432f85f63d52194d5f901b1056623c8158864f11ec0ac430188920562177c46502b10b9e28d815885b711ac0ac42c588d2056214fc46d02b10a5e2378158851b11cc0ac427d88ea056213cc52302b109c6233815884db11dc0ac42698afa0562131c44d02b109862bc815884b7167c2e442578b3e130a0dbc59f036d094e2cf83d8847b16bc11e4249896a08f20fec4bb047907a625e823c83c312c411e41d38b6208f20dfc5bd047906ae2dd823c82db06ac11e41518aae08f209dc559047904dea308260826b17e4389412181c21d42055c5850155020e1858082823757ec199408184ae020206bc429053d025e1858096814703847ae40a18c3a056204fc0a304a5026e37183508103046c1ae405f95720a5c00480e1158e017c0cf867720fa2a8c12e87290491017e09b8ab880132ae431b8ac70c52002433b8ac90d6e026c0e2819f1546017c4218c1c80bf1f7c1344009953602045368009152a2b242a8809f04ba02841698ac70a42017cb488aa3018e0ebc53380d7046215ec3e581b3038a19f40e385eb26a60daa06bd23f0a8a3332063c1bf02a2056490b823080bf027c12e80a105a62b1c5368ac900be274a050c6770c6e296204fc08114da002454a86771592226c31b816d1eaa2b1c0ac8a790a3e0ea404f80a1134a067a050d2010aa217b436382c50bae048204fcac90cee02047aa8aa314da29e41d48009152a18dc563889b02da056428f855113a6027c2f6848b1d92028443181e90cfa208a050ca790752226c118820704e238fc53384c50389027e4e98a7914da2b240e384cd0e1208c2040ca6d159208f431b8ac7018e0974afc8ac900122a5453c83a903a6067c385883f04c61b1a004cac90012274c0408637158e071c04f80a1047a035c0fe902a81af57e453c819f0cee226c06b8a670756192c54d849f28b221d4a158e851f39035e00480d7038a2a6c17c81e102b22a8c09d823081af09b454d40a1953657e453c800913a619dc44d82f9086a51642a8942b061205642d88231026a081c2a08e850bca0b9c459409f8c6e2b1c564889b04ba031c11e8a9b05f25164146855101420d4ca1540818c6e00244e98ac911362b1c0408a6d013e017c12e409f8012226c0408a6d0bda3b5c4e98ac92bf2027c53c823d0752313a04fc66b096a035ca24954d013d011613c8ac715722a6c21a85ed04fa0bbc0228a78816709e4059823d04b60b1e21a80d881672ae412e827905b609f456382f902b2148c21a949d0166127c96f8aa284fb19ac7c2427984f22b1c0cf867f29b6071213cc2db2686067c563825d05f2056429186bb07de20920b9c19f050a05ca108c5211529079e17c859a82e7191c0e3828719a1031e0b989d3018e29b402fc05f154505ce0b9819f0bda167c44d8009152a079c2908a9b04fa04842bb81b304224a1a090c2790ac9031e0908a79058e067c958883f102e031a0b9c2f902b205cc55142c7826e0362090c5cb0e0a274c35b83e1041a1cd42a08a950a4222fc0cf8ab9058e0484180411b8d3e1bc408d41f581c21c6c00289d3012229e41068e4703ea46ec6cc43218122324a184c58524f1027e184809f0059028633c82f921de10940508f6326a90c7612a89d685a7190416941c9a6de07220d4c1a904790a1631480d8843354e410c41c795920a1456341b58df206d20ddc1bb038d0c6e2a8823c83bb05640ee861c86334be403941298ce204a2187d1370479007e1aa927322da49045b7801f0a7e1cd2184c2c529b9027e0098679096a38e42da809f0142196a03fc3b52b3201fa139c7251ba9041e0a48159058208b46ee8273020e447c807820101ca0c2418c801e85230c3c148431785f21912136cceb06aa09b48c2430988c60c22185c30b20110c4e8f9822680df4094037853909e90c366ac849d02b1014e21e8053009e19e43d3430b8c76160c06a430981ea2152182c00514e10c0e2d9823c86031fcc2e842ff93a64ef453642fb800a0bea17ec00514410bee33a8ab885f3190c17bc0050c7a2ae20adc83902b615542b542f38e5e141c89442eda476108a083cf55045a041a0ffc1ff0b0a47920fcc75503f10b4e02d92628593230c2a242a590aa056214ec42908764cda142c681156909ae1f888e084d318f47fb815884cf147c0ac42618cd20e1a11ec29d000a08f2124c63d02b108f631d8aa6847317ec01382cf06b602e4736920e846b17b41a685ef0be210ec133423381ee17543d9422188e2056210bc1d1028d) (ReplayFast.packedGroup 6 0x3845108ac714f202441968ab90c7a02040d18e47001633120d1c0e1000a322c19080fd0a1215220d0c0b91e89006600c818e83331c9410c405f80be063e0028a6c81971be4065418d8132017c0074179a1b60b3403e41679a4e38740b38de882e30a7c5148df480cb13ac6ae81cf00ca01f411e416f9ef613b4179854482bf4a9c11e4145800a002201bd639006d050e77782c51de104ee52e827914a904e67398d3f1ae605c43ca8df0825b49142b2410d83de505a076cdb71cc2070c6fc40e5838a0a1c63782a701ca057a061c02706b6093c1268b6f282d030612a82b4815f2b440dd8f231e520b6c79540a984f21aea050c6f1038901165108389261a011204dc31b23021bd42f986691946018c0f493e281330364334801e80e70bfc3fa88030ba101b60c6825c803f0964009c05f0132030405780d90c6e004c12f82152cfa007c306843b00da01cc0cb81a7025a00b404d82b72705026e314814280e7036402f80990182004c12f967d003e1834381863700da0c6439a8367042a10ec9528431000a02bc94e839d1c96049c41c966902f208c4054812d0db21bd41bc81c5050e389c037816f02bd01b606c801304be085402f80990182007c306843b254a59f4057806d253a0e74093812d001e3d541b3957a80db0364009825f00be0264060801f0c1a10ecb3e8215000a18dc057810d034e04b40078f5515922b1c53381c714f20514347401f8dca08d2009c00500263d5406c805f0132030431b80c3001e01cc12e8aa30136299a009c0130e06036402f8099018218dc39a82f9086a218440d81e50c1a467c076806d0142036402f80990182206c21a860d0e063d64742801f0bee0934243406d8462026435f80a11eb201b2076c0d90e06017c04c80c10c6e1cd443082f9103610d430681e5233e1b9c0ee942a80270264564870301b2017c04c80c10c6e1cd40578a95158e03b48c98013254a4a7411a88bf034e04b40cf40ed94f2043406c805f0132030431b8ac7065a04e407692a5042a0abc66140ed81b218dc56380af021a03b40cb813b0ffa168a09dc32d0f7a1e6c09d4013802610ec414856d0c1a1794b01418d84222b1a0a8c08b0479051653383ab14f1050605d821b034622ea09dc3e505c904b601682cf1b2e198c28892b882370d8412d410d80be0bf2082c31b047a15940e9928a8197098406540ed865a0e841ce82b7074a49da057c16d015d030e04c807d015d030685d8f551b12022400740af813202bc05b80c10186031485d8f5516cd02be381810d03a602bc05c80ed020a1b9c09d839d074200b418f968e820b03b405c805f047a175c2ef824903b2075ca778041005a041430b820a815f017c05786e30dca1b7455540af821a074c02f80af047a1b9c1ce83a11f2e49440a08fa701b20c6c08d860c815f04340e98f550e06026402f927f0bbe0764a7781110742049495280bd03c202ba088c7d91f4e07848c892ae821b026402f800f022207f411e85170219044602f800f01da02e483094ef269e4a941d092b3028103b60a881e90479026612c800529b61c0c38a805f20fa003c00280e11f0a4a6c12e809914ce2a8c04d83171f0a41f494d805f001e02e41ce86e7075a4d3c214925e8137065c0b685a30fee1fd41188803025e2ae48c985ed226203b404082610b99026602f80e120fa49cc15f8ceb04b2003c1679275034e1bcc1aa85f502da0f3c1e586a901320cd42d586550cba026c88994bc81331a9409680990221017e002805e8287067c63790f70c9a3f9c0d7412587420e7c1009174823718f494b4119819e02fc062850c820f0a0c06c4037806e0ca2001c037065e11fc001900f006e001408c889b2bd2001400481068233403c00287332206041e0588091191901be6828e33052e38b2001c005006e536c1a480371eaa000c33a831680073d540378347067a000c05891730236004c092400380de00dc1a380030232041a092c1fb060606341dd8252800706f4037812504ee00dc19e8003000a08c40488a671546321c0a590751af9049619c8347067a0d240628d31266603fc19241198e66046cb0d93152465041e00289d280df01bc01b834922ce041c1418c6e820f3d540838f130c7a0acc3028d4b051a3c0a083c347069219d431e82b30c0a0a3c6a580e59e060b14785406f81b200de31d863f0c860b041858631000a000c39985cb00de06f41168ddd2bf60394807911f2a72356c0038107040206848b4811b0cf610f482681a70f9e191c32884f70a2e00dc08c8df31cea350471587e71e063b144c881e317720a4208cc005023205148cc8991002a00bc1918cb5024a34cc0af8d2719da0b844084125858a39dc4258e2c823333dc1628df480df052432182c10c620014001814300de37cc08c85d51bf10466177828d1bea012467b406f858200140a180030c62190c0a4843d25f637d408c8df9053e33dc15984911ede4ad403741198baa0522001c00500063aca040cac704ce2a5202ac50f04ad000e16080db0e6604640408003031e0b041188055024a00140cc81b700122b1c54a809104ce36da0dbc2c1065d01562ea8f6500a9063ea8c93a103fe063a0ccc119010204940cc93891eae54620ccc11901020494118902503320b442018174833302140039406824b4dec1169567204a075c9b182d08007)))) (q (q (ReplayFast.packedGroup 6 0x19a46518215014e007c02080610c6e54b4118807300aa0ea401b8a2080ab002c0018a33165a2d1c02a8b3880e7002c0018bf114be30e463c805584d2099c7a192cf104e2d243e6933500aa0712022c01f0016036431b81728083002c12c831b000602640c6816d02820eb408281d30bb208f445d81d9022202f4092401384b2006c18d80d9002610a4030923b00564f7c31b80410c7a1c0c2eb90728083007c00580d90cd205ca009c25901b2006c18d80610c6e007c0058003008a0cdc18781a50c16004c0398027035208f40af850f20c607540209319017a02ec9a292b305464e8404d8231169204e2039c25901b2006c18d80612bed011612c801b06360114030c08702a1011612c81272bee036200dc01f0016288400d81c501b62b24563854f1839006e00f8a210016006c00180d9152a2b240228ac7065a22fc0cf86270132020404895b519160c8438d941e808b188c06c401f81b6288400d801f158e1d0c06c8259086a011412f9529293a071495b819e803f2b1c3dc801f01b209646c589d311e60834103825d046202ac11c8308808b0cb406c82590f321d0c1748f43011a146416c401b808a006c5644045944229b406c8637205e0cb4563403781024b3c563402d800600145648a79075229b200dc00b01c200140228a6c802f0a0400d4003850a001455c8637000600b400b80370015005e0168003002e0714002803700c215dc5638ac904ba01b43e54061850e31bc1188061154615ec12e4061904201b479d403785f2166c01b402d81b2005c016800300f201fc637828700e500b6001807900fe005c12c818d01b210d46c594d50cea0184387827504f6048c016841324d501fe005872703da0be483d80a280f3000c00b81c5000a096403c800b05f25704109831700c210d433a813324d6127c059819f14ba04ec125906e80f3000c00b825900f2162403f864504b210d4a6a867502de0ac4072407f84b201e42c48003002e31bc14381b480f3000c00b8c6f050e00dc06c80738c7a06d201bc25905f201ca001c01704b200dc00185852a321424044832f095601e4005807f02510226a218002802f0bdc00b86690141005e88b801680370c6c1248114802f096400b832f0036166c039c28b0c89006e00b8259026e191200bc25901b601cc00b80ff0955005e06d80170036191200bc0db0df2151412c8073000a005c19e83472a1a02c419040178016096406d86f90a8a02240398005013a005c112864502d656d41904017802e01cc1fa800b1ffa033c06882590dee1914a5e82290f9e0e4c16786e9291a06846b6807105a1027606d800b011202b404e8259002e01cc117821d030a062406980c3061e19141498adf293502b612c801701b6002c0448073015a08bc10e80d301860c6c19b8565248a52340c182928187002c95c840f0c8902b6005809da9620fd2039c00305e1005e12c85f900e6005c04e8589026a002c05680d70186197406582d31325032e34a86448187005c12c809d0b1201cc2fc80ad01ae0282056c26f08be0464050c6670c89027612c85530aca027412c4017802e00a4012802b000a0964001800703ce115400586f70bea51a40c6886f013b10a406c4073881209642a980730966002c5fb40738ec2000a02fc0c306360942022c005008a036200fc2fb003d00661248992801709640028aa300be1c9c04e80731f0a0894097928100160c3c0959173069d002e039809d00be1c9c00c800b071203842e2812f044a075c0cb81630b9602b412080ca80e70274039831b01c2001400c85cb00da017c55c9203012256dc6498545067616242b2407380e6080c00289d301c2006454a8ac70016017c393838905fe06743fc87fd0e861ec41c783a507f60cac7ff407381c200642e5800500da002c1c48073000a006404e831b014215dc130856508622ae2050c31b01c2001400c85cb00da017c55c9203012256dc6448c93192a06142448544813b001454a809d046200642bd80e1000a1f04563409d80be3e14401800501c2002c56388170f56017c393838901b2480c3348a21033e4d0c9b2809d0c99017e17b80190346069c12c85cb000a03842a28aa304c2017c050849f1ef6040c40187c0820714842e587db09a6338c66e841b058a166c18781871909028612c8019000a002c1c485cb0346069c551805f0636098453c889b01c21514290823d037e065c3e08803100a2ae467187ab0fda166caa585711c1a299c131830f053a071492d95ec80bf0984290800525324a1c55c819f0f82127c33488052aa21fb40e282630ae1015613181588033068c00c8103055a036200cc019000a017c12e800514f20c0c0cf8a950942002c1c4934314421c943d48a670de6283402a8cba813b0e9404e405f8032017c081409d8cfa19fc050871e80bf002c002819f06060bf415d8a9500be0e444e9405f80160e240cc4019800a09744fa8019000a041c12e4019800a09740058389000a038453c80d9144209ac31e81c501023d0c9678827074a0e9c4068a67154609cc13186128017006402f800b0606040a02fc18f00160c0c0c6805f000a02744e941a7800a2a52005c00b031e001454a89d3013206340cf84a10b6e095c66541a381c2042a04ec5cb037a03840028a21158e29e4048806d065a08340fa809c80170064002805f037a) (q (ReplayFast.packedGroup 6 0x4969fc800282474024001411f920e000a08ec0072689046600392fe822b001c98d4111a386000a085c007229904269338002820f48e4001405780ae000a082c77b0005040e0038fc681ff1fec00140ef8b22000a076c58f000503ae390800281cb1cac00140df8df6000a06ec6ef0005036e375800281b3161c00140d7800e2e2a068c0070609032e00382dc818f001c1eb40c3800e0d2a060c00707a902ce00382368163001c11d40ad800e25aa055c00714c102a637f8002814f001c5c440a3800e2e32050c6fd0005027e2c58002813b160c001409b800e260a04cc0070cb102462ad801c80a3001c1eb851500a1023618d812d066d0066335801880b7000c06f80330c7601ac21e81f90e9500e695282c30735005e97d96288027004c01c8227011a081c02d8aa500362b0417c8263002e000c0038aa51582098c11382690476090c2c1845f1e11016e003800300720234070830b047618c417c80030616097411382071276429c0488aa100b62af2048c0030616097439086eb04f244542e98807074a1d0c38f867d00060c2c054825c811b000c0038039044e004c1828a7b0616097411d8209003629d417c8089a14e016e1318e768073000c9e58003002618ec55d4017807239da009c0030c7e000c00380170026160c1458a730006004c00b858305162adc02d80030026005c2c1828b00061cac38388430e8649c42a08a1a80b71a0455a8003002e1cac83f8012802f004c17c825d011a098407080910666200c40087f51e9a1c1c33e80170d4602244458ab700b62aca048c00704c229dc13c805b036617341238a750cfa200c55a8fed0fea0222046c15d0005022624f85a10491005e001867d0e0a005c55a86810c4a2ada00bcfed099e005a009c0070006006c17c87050112160c046809101c2223c0094091800e000c2c190a70e564fe4ac2852b035a090c079825b061a0cdc18d823d0c76491a046c00301120be4483863f0c7602345478267156d023600d8a631566001c539808d156d022600182f904ba02242c5863f0a8a053431d8f1104c22a7a046c3ab2a490226070800704ba089c104823b0a8a053473d40878f06000a03dc299000501e66fc90a700c101b612481ab00f1001e00280071d65018667b829f1be9016e13c87ca800f000c03680610582001c02d811d2566000c0a4806d0aba001c030805b023a013491680ef07ea220421a85870b16409437d82ed00361cb41e0807a80b7000c003806d00c21cb48aa854105ea0a6a003c00300da05242c58007091a158c030858700b60b0407081cb175e151450c91d301d60c4a003c0030292161c02d858b010e18ec31f8ab7044e000c0a4806d0ac601842c3805b0b160b0412e8279011a001c9b180ed10d5021e001808701c205242c3805b00da18c497d80610b160b04044825d13a207cc55e8aa10412098c0a58e7720e238b2046cdf9040a0d02044c0030292161c02d82c104ba09e46664087800605242c5858700b6089a040c63b000501b600181490b1601b4159806105821cb41fe811f07ed01b6001814900c2161c02d858b058201b431f8081175e28640ad83128103000c318814900c2161c02d858b00720a9203fc52700f70c7415a406d800605242c386310b16016c03094c908ba0b04036863f175e0a92036c0030292161c02d80610b1608fc00380030e5a05248ad80610c62161c02d858b022e18ec293807b068e18fc036407ba2a60fd203cd26d0a8901cea3282c880c3000c39681490b0e162ca9c80610212409404f82b300f64ebc0e4831b0e6e4de49728003058201f2030c0030e5a0524a9c863f0c6201842c3806d8582019e7b18065a14e0a92030c00322aa000c0a4858700b6162c11380030292162c396856323b2001c84585872a72124416080610c0a18c402c86fb0aba016c03991f300da4b8c032807919da33dc6a180dd09f601fc0b382ed04ca53b48818067026101fe001810102921bec12f807f07da0aa43af8cb5051207ac188836f0602054a03fc0030e5a03044d34079800605242b1855d0e5a1c0c2c381db0e720192039c0030292161c68280731c560b141468e2d1c6218c424140739a0a01b600181490ac6161c318805902e24b8c030d099039501560b6839c808b34fc77b829704fa3bc497d8eee808351f4152403794320cc40b4402d82f2420c86d401f83be09c4990401b8c62000a009c00b063618ec24c400980061cac90080030b061cac00280090dfd002e001872b06164fe4a08811a8013000c39585830dbe150424c40038006002438281448013036400182590026006c0048c5900160be400f401b81b209646c5800b121d002606c8003000a0ab4004800280270be42e580d900060964009801b1b16007ea2c8875285609d4175401b80162fc2009c0030992002c0a24003800a004c0018a788027036412c801b0636007c016863710be020400f80130122288406c8637006e0cb40854037803e0364016863704b2006c18d885f002656dc0018c93191611f457c402d81b6007c036801f04b2006c18d80132b6e036401681c50c4e1514190402d803e004c0058ac704ba274c564820d1c9a3072009c01b04b2007c06c86370026010402280a7006e1be400580d904b200b45518ac704ba031c564403781b2004c022949d0836096400d831b0bda) (ReplayFast.packedGroup 6 0x6c070812301464c5c06b85090031008e0058017001e02040918021a3f6029a00cc0e50a92046c00c401f802e002404087630eea02b200bc0e10246005c08c800b199a05340b580e501521b7c2a4881d0aca15041d2800f001600149678a16802f002c666802101ee03847b185090a92006c6ed8009002e007c02b8eef1dbe0f8c73a40218012124c00b940700124c840058ccd0036376c0ef829701021dd44d0856f1c7a33ea00bc2b30552002c666801b1bb6003c00481230926501c3ba804500de32d41b7895723f6254a007c00f002b048c0058ccd0027038482f400f803603840028abd00f60384002800f04c62a82007c0e501521b7c2b2800b199a006c6ed80091cee3c24007816302ee12346a1400f81ca02a436f80e1024600140e6811100262742005c2f9001500364b691448017006c005801b001a3c0417780a4801b006c11082db214e3bea005c05919920b6c667400980f6002c00482f901c2003408280430e0204540a28021221604240078ccd002a0aac093876a801f1b8c062850b0a0a151432e93d30596139c14a80b50aaa154c366800e802b0b6c14f8d48801b002c00482f90036048c0a68457001a011406480150042021c00b9304804304540978144802f002422b80150246053417c8081010e1b8400b8021025e008c0918009019e042a00bc0bf02820e7200ac56703221b7c0438114801b048c004814d00160be400d8017018a02047c082b30562011c2b3856d212a1b7c0438145002a379406480b500c64144666400b80560be4005800d04da088400d8017001213dc05f81231df6350c2488f8105660aac0b1817d1bea159c7708cb50ed638b408080e9060e053416b81eb1de100ae17c800b001a09b400d80170012048c1b6814d08ae38b46a182ab27f9003617c80e11eca3332005c2f90036005c784400985f203847b28ccf00360be4666802b055632d402e82b10012060c0be807100720204091822105b6023410f815b08be1b7c77d8e2d1bea3a7409a8021020200fc122800b0ca610f46d683ff09923c1400684f90faa096c251403980120be4040801b01c2001408f90c1199a00ac093818305561dac049402b80563524146829f1e024214784402b844209b416d8d41210a350a00ec38306fa0d5409d400b8056116c01c400982464184004807300360be422f8081024600140728043015241c43708053001608ac12d805100aa0074710849100be05d4096405381ca5612005c01b05f2117c00480730246010c01c81330542020400280b321fa03e407982b5061a014ca09400980e6006c17c80810246001404880b10266039402195850292096c00580f901e60cdc00482a10a4e0ad2048c07305f20204091808d01ca021cac2822b04b61b7c19b8565028208f48d89246811b048c830407385f203848608fe301ca02a436f807b0aca015e272805680c73bc416d8ef68073057c01c405f80c6017c13682db1a9d018e6a98f1f052e3c9a02fcd55053e3c8201cc30d056202041558039092a031c00e4039999a038401c8ccf05b63bea01cc28705de08840dd8f38804704340e940158056008c00a8090803b04ac00e8f211e4e0bbc78d401d803a3c7c1388f18803b088416d8f168017048c00580f7015e0494959400b815e02fc05d802b004e005400d845b00c601ec00e80e100721c04334866b017202342209417001601cc186403981c2018c00e82cf002a008c0139077003602f407d8e08803b03840408107003602fc05e86af01fe018c00a807b000a02bc05d802700be1d8c00e813f04b60cda00ec02b0046005401c8167003a056433d410780f6018c00280af017e02ec015810700be04643b1800321b60cdc0468097022d017e03d811d005600540118063254a02bc01380dd052a437415a8195025e017a083c07b00c605b4083811882db02fc05d80db000623349444107802a008c013911100f6018c05f80bb079605bc083415f810251f208ec0fd017e00ac00d845b199a333c13682db1a85018e03180150056008c99b80dd020a0a54075811d06fd018e05f802b0036116c05780150102038403d806308820234186800b0a89018e057806302b314f4092406381c201ec05d80bd0036009c01180152566036c075802d0a82018a0a5cd15053e39da07dc0eb0e0502be07d80f3017e02ec05e802b004e008c00a800502da116400d830d0102038422080af01b603ac001815f02d202c42a09465005a018e0ac831b0cd641dc1248062815f02fc05780e520c102be07d80f3005602fc22c830d002a006c0408441020a05cc07d808101c2041408c8691017a02a437086dd231e052c08280ae82e7006c07980f91e7e093415a416f84b60c6a0b6c0fb01e602fc015808128fa116418640378a9a55bc2984007800e00da016c007005905ae003833e815f001c05740038616000a07ac0f5000505a616f80028193001c06441678362000a0afd3cb0005023e003808e8107001c0418002812f025c001415d8382000a0adcf4b0005012e003804a82b3001c48641539082000a021c04300050546003871a829b001c28a414b800e48da0a4c0070a55051600395da8283001cad3413b800e47f209cc007294104dea998002826b54d40014133800e4882098c00715a104b600389488257001c4f541298336000a093c00727f5))) (q (ReplayFast.packedGroup 5 0x349c01d8d3a8003001c1b681631a0a3fcc688800901de027c21e84c9000a34540c580e703c6300c0a3814f037a0744000809519d900560058009000e03740c0801f002a040a00fc009001606040078006802f0024077800701c24acc7b18ccd11ae25b40b180d320c652c40ab81fb06fa0aac003836d1a96345469f8d051a2213f40738315082100561aa82ab0705003e155837c8017020417c8007000a235c01a400781c2002405080df001e007c077801b002e0054076809f02fe05ec8bf80810042008c8b58027143205540038d6d021e013c3748fa9224603040148131001500a60168018804f003c0408009003e027c077801b002e0054152804f1789008e0078009003e03bc00d801701da027c00a950515f9008604080270102003c004801f01de006c00b802301da027c00a800500420ad40b08193143248c415240278012003c00f80ef0036005c00a80ed013e054404d81612ade013c15240238036003c004801f01de06e4076809f002a02040118161019a286402082a080470204004801f01de06e4076809f002a009c02782a102aa0a92010c005010207c415a401fa80e003a00ac00f00120be400a401788ba117c01480cf02c100560c089e4801f020406a8009000a027c1138015001e005c004809f0e0a026200bc009013e0054382800f002e007c24b848d00fa0c3a00fcccd0036002404f80d9002e012481282ab05660ac465a8dab003e32746558165198e00242b18c96803f01741778e2d1cee36cc7708e9d03c6134401e830705c61e241738752802f0014004809f01b2006c8f9913900ca038400480d9002a1c14007905e802b035417c800f0046038400280170012027c01b8ccd0a8a012c010815501d6006c00f80970a8200541898009013e03ac06d80050abe01fa00fc00f01aa0be401180e1000a005c01b8ccd1432151407580db005a007a01bc0e1150100ae2ca80088043038411940178012005c04f80d4802f08c417c80230036429c0108263002e003c004800502c616540158089041e0972015c1630012020c0478d43199a0a942b181708047001455d402180360014559401781a2005c004800501aa027c113401f801e0be407080eb01b6006c18d8509063a00dc2a082ec803303842a2866b00d9005e00296a30155005607e80c2801f002404e807a8017050c69f400985f2002402180148013002c66680e10246417c00b800f0016333404080e10246039405486df0dba0024a088021002e003c0058ccd0102006c070812301464c5c06b866b0b9e05742b280ca8013005c004813701950026011801f0016333407b80e501521b7400b800f0012) (q (ReplayFast.packedGroup 4 0x4e00080eb2621003e00d800d0002000c0708066801b003400580090302000400380dd00e201d4155813d27721dac1c1850f083204e2006c0090016000400380ff2946006c00682a50302003a006c001000603ac070800701ba055450c833500320482005c00d001604a4004400d8002000c0038005010200d2005c001000600aa000c007000202040a980d48003006c004800b01de03840008013199a0a7c00b92fb002a003478540158012002c077800100d2020404f8013002e013ca3e92fb199a0a7c002807d002a00bc01980310886044c6d680791b66085c11e401580160004003800901de020400a8013002e4bec03e8ccd09fa027c21e84c9053e38b407180e102c60db4035900b0e92397c3df83b31e0a129c32381ba802f0024077806900c9004e004800b01de004a00ac015000e002c0ab90d8802b0024005800100d203bc03280010012002c0778ccd053e05fc0bd80690102027c0b192fb087a052c03084c92ae6016c3a48db30f7e013427084431e0a0ffc27c807d0945000607080090016027c077807d12da4acc853800d1ec6333400b850f002a350c0338d450142020421e84c909fe1f543eb876f0eb600040bd817f19ee3454454807719d9000600480ef000e020404f843d0992028406e8001003a01dc15382a919da) (ReplayFast.packedGroup 2 0xbe40408005153200040038009000a027c0b44001800200240088025010204a422140018002000c070800b010a022c05b80c51192153466682bd11b209e446d400b81ea0034152800f01e2000400180e10a8a0024005809f000a004c27986751531)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35376 : (runProg 6 (evenMask 217) (s35376,get4 s35376 0) p35376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 20] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R (R u58 (R Z5914 u28 28) 58) u92 92)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s35376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u111 (R u71 Z751 71) 111),Z5037,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u1 Z1663 1),(R (R Z5762 u42 42) u50 50),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2590 116),Z7148,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4236,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,(R (R Z5354 u26 26) u107 107),Z909,Z909⟩,⟨(R u116 Z1847 116),(R u58 Z5993 58),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2827,Z7457,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4686 u50 50) u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),(R Z5492 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6752,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R (R Z7744 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z581,Z4845,Z581,Z581⟩,⟨(R Z1390 u92 92),(R Z5638 u50 50),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2279,Z6911,Z2279,Z2279⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3825,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,(R (R Z5206 u26 26) u60 60),Z794,Z794⟩,⟨Z1739,(R Z5785 u42 42),Z1739,Z1739⟩,⟨Z2665,Z7227,Z2665,Z2665⟩⟩,⟨⟨Z289,Z4328,Z289,Z289⟩,⟨Z969,(R (R Z5387 u26 26) u107 107),Z969,Z969⟩,⟨Z1879,(R u58 Z6213 58),Z1879,Z1879⟩,⟨Z2863,(R (R Z7527 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨Z469,Z4772,Z469,Z469⟩,⟨(R u71 Z1171 71),(R Z5519 u60 60),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6792,Z2044,Z2044⟩,⟨(R u126 Z3291 126),Z7778,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z626,(R (R Z4870 u50 50) u107 107),Z626,Z626⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5665 u42 42),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61),(R (R Z6972 u28 28) u92 92),(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61),(R (R (R (R Z2316 u41 41) u46 46) u47 47) u61 61)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,Z5261,Z810,Z810⟩,⟨Z1761,(R (R Z5826 u50 50) u60 60),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7268,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1053,(R Z5411 u26 26),Z1053,Z1053⟩,⟨Z1920,(R u58 Z6489 58),Z1920,Z1920⟩,⟨(R u116 Z2905 116),Z7639,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z488,(R Z4794 u26 26),Z488,Z488⟩,⟨(R u84 Z1221 84),(R Z5576 u50 50),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2074,(R (R Z6840 u28 28) u92 92),Z2074,Z2074⟩,Z3333⟩,⟨⟨Z654,Z4895,Z654,Z654⟩,⟨Z1586,(R (R Z5696 u50 50) u60 60),Z1586,Z1586⟩,⟨(R u111 (R Z2449 u107 107) 111),Z7018,(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4030,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5314 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1817 u107 107),(R Z5856 u50 50),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2769 u125 125),(R (R Z7357 u28 28) u92 92),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4560 u42 42),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,Z5438,Z1082,Z1082⟩,⟨Z1957,(R u58 Z6653 58),Z1957,Z1957⟩,⟨(R u121 Z2957 121),(R (R Z7690 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4823,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1322,(R (R Z5611 u42 42) u50 50),Z1322,Z1322⟩,⟨Z2171,Z6865,Z2171,Z2171⟩,Z3385⟩,⟨⟨(R u7 Z707 7),Z4988,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,(R Z5726 u50 50),Z1606,Z1606⟩,⟨Z2497,Z7073,Z2497,Z2497⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R Z5044 u50 50),Z771,Z771⟩,⟨(R u65 Z1692 65),(R (R Z5772 u42 42) u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R (R Z7178 u28 28) u92 92),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4252,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),(R Z5360 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1855,(R u58 Z6041 58),Z1855,Z1855⟩,⟨Z2836,Z7467,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z421 65),(R Z4716 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),(R Z5498 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6757,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z7750 u28 28) u92 92),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z590,Z4852,Z590,Z590⟩,⟨Z1447,(R Z5642 u50 50),Z1447,Z1447⟩,⟨Z2283,(R (R Z6922 u28 28) u92 92),Z2283,Z2283⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,Z5217,Z798,Z798⟩,⟨Z1746,(R (R Z5800 u60 60) u107 107),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7248 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z293,Z4350,Z293,Z293⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5392 u26 26),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1897,(R u58 Z6305 58),Z1897,Z1897⟩,⟨Z2869,Z7548,Z2869,Z2869⟩⟩,⟨⟨Z476,(R Z4778 u50 50),Z476,Z476⟩,⟨Z1177,(R Z5530 u60 60),Z1177,Z1177⟩,⟨Z2053,Z6797,Z2053,Z2053⟩,⟨(R u126 Z3301 126),Z7790,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z632,(R Z4877 u50 50),Z632,Z632⟩,⟨Z1557,(R (R Z5670 u42 42) u60 60),Z1557,Z1557⟩,⟨(R u111 Z2334 111),Z6978,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R (R Z5275 u42 42) u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,(R Z5840 u50 50),Z1767,Z1767⟩,⟨Z2735,Z7283,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z328 71),(R Z4474 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1060,(R (R Z5417 u26 26) u60 60),Z1060,Z1060⟩,⟨Z1924,(R (R u58 (R Z6541 u28 28) 58) u92 92),Z1924,Z1924⟩,⟨Z2912,(R (R Z7646 u28 28) u92 92),Z2912,Z2912⟩⟩,⟨⟨Z492,Z4799,Z492,Z492⟩,⟨(R u84 Z1226 84),(R Z5586 u60 60),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2079,(R (R Z6844 u28 28) u92 92),Z2079,Z2079⟩,Z3351⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4901 u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1591,(R Z5700 u60 60),Z1591,Z1591⟩,⟨(R u111 (R Z2453 u107 107) 111),Z7038,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,Z3645⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,⟨(R u84 Z894 84),(R Z5328 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R (R Z5860 u50 50) u60 60),Z1822,Z1822⟩,⟨(R u126 Z2803 126),Z7423,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4580 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5450,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1966,Z6719,Z1966,Z1966⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7700,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z550,(R Z4828 u42 42),Z550,Z550⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5619 u50 50) u107 107),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z6877,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3413⟩,⟨⟨(R u7 Z719 7),Z4995,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5738 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u110 110),(R (R Z7085 u28 28) u92 92),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3787,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z779,(R Z5056 u60 60),Z779,Z779⟩,⟨(R u65 Z1700 65),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,Z7194,Z2632,Z2632⟩⟩,⟨⟨Z267,(R (R Z4276 u26 26) u42 42),Z267,Z267⟩,⟨Z943,(R Z5368 u26 26),Z943,Z943⟩,⟨Z1859,(R u58 Z6073 58),Z1859,Z1859⟩,⟨Z2852,(R (R Z7491 u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z428 65),Z4739,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),(R Z5504 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R (R Z6769 u28 28) u92 92),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3244,(R (R Z7759 u28 28) u92 92),Z3244,Z3244⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4859 u42 42) u107 107),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z5648 u60 60),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2288,Z6934,Z2288,Z2288⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z802,(R Z5229 u50 50),Z802,Z802⟩,⟨Z1752,(R (R Z5806 u50 50) u107 107),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7252 u28 28) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z297,Z4374,Z297,Z297⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5401 u26 26) u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1902,(R u58 Z6329 58),Z1902,Z1902⟩,⟨Z2875,(R (R Z7590 u28 28) u92 92),Z2875,Z2875⟩⟩,⟨⟨Z480,Z4783,Z480,Z480⟩,⟨(R Z1205 u20 20),(R (R Z5545 u42 42) u50 50),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2059,Z6818,Z2059,Z2059⟩,⟨(R u126 Z3305 126),Z7808,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z644,Z4885,Z644,Z644⟩,⟨Z1569,(R Z5677 u107 107),Z1569,Z1569⟩,⟨(R u111 Z2429 111),(R (R Z6993 u28 28) u92 92),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z5292 u50 50),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5846,Z1788,Z1788⟩,⟨Z2748,(R (R Z7297 u28 28) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),(R Z4492 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1070,(R Z5425 u50 50),Z1070,Z1070⟩,⟨Z1937,(R (R u58 (R Z6565 u28 28) 58) u92 92),Z1937,Z1937⟩,⟨Z2920,Z7655,Z2920,Z2920⟩⟩,⟨⟨Z515,(R Z4807 u50 50),Z515,Z515⟩,⟨(R u121 Z1270 121),(R Z5592 u50 50),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6850,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3359⟩,⟨⟨Z683,(R Z4949 u26 26),Z683,Z683⟩,⟨Z1597,Z5704,Z1597,Z1597⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7049,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3661⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4088 u107 107),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),(R (R Z5343 u26 26) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,(R Z5866 u60 60),Z1829,Z1829⟩,⟨(R u126 Z2812 126),Z7443,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4610 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1112,(R Z5462 u60 60),Z1112,Z1112⟩,⟨(R Z1974 u110 110),Z6727,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3055 121),(R (R Z7734 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z557,(R Z4836 u60 60),Z557,Z557⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5626 u50 50),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R Z2210 u41 41) u47 47) u59 59),Z6892,(R (R (R Z2210 u41 41) u47 47) u59 59),(R (R (R Z2210 u41 41) u47 47) u59 59)⟩,Z3427⟩,⟨⟨(R u71 Z736 71),(R Z5006 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R Z5752 u60 60),Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R (R Z7128 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z787,(R (R Z5199 u26 26) u107 107),Z787,Z787⟩,⟨Z1706,(R (R Z5781 u42 42) u60 60),Z1706,Z1706⟩,⟨(R u116 Z2645 116),Z7203,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z284,(R (R Z4307 u26 26) u60 60),Z284,Z284⟩,⟨(R u84 Z948 84),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1863 116),(R u58 Z6149 58),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2856,(R (R Z7522 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z440,Z4747,Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z5511 u42 42),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6785,Z2030,Z2030⟩,⟨Z3255,Z7771,Z3255,Z3255⟩⟩,⟨⟨Z602,(R Z4864 u42 42),Z602,Z602⟩,⟨Z1490,(R Z5657 u50 50),Z1490,Z1490⟩,⟨(R Z2292 u107 107),Z6941,(R Z2292 u107 107),(R Z2292 u107 107)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z806,(R Z5248 u42 42),Z806,Z806⟩,⟨Z1757,(R (R Z5816 u60 60) u107 107),Z1757,Z1757⟩,⟨(R u116 Z2706 116),Z7259,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4396,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1028,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1028,Z1028⟩,⟨Z1909,(R u58 Z6465 58),Z1909,Z1909⟩,⟨Z2888,(R (R Z7596 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z484,(R (R Z4789 u26 26) u42 42),Z484,Z484⟩,⟨(R u84 Z1213 84),(R (R Z5557 u60 60) u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2069,Z6825,Z2069,Z2069⟩,⟨Z3319,Z7829,Z3319,Z3319⟩⟩,⟨⟨Z650,(R Z4889 u50 50),Z650,Z650⟩,⟨Z1582,Z5690,Z1582,Z1582⟩,⟨(R u111 Z2437 111),(R (R Z6997 u28 28) u92 92),(R u111 Z2437 111),(R u111 Z2437 111)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z5304,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R Z5852 u60 60),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2758,(R (R Z7310 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z336 7),Z4528,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1075,Z5431,Z1075,Z1075⟩,⟨Z1951,(R u58 Z6597 58),Z1951,Z1951⟩,⟨Z2924,Z7668,Z2924,Z2924⟩⟩,⟨⟨Z540,Z4813,Z540,Z540⟩,⟨(R u121 Z1277 121),Z5597,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6856,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4979,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1602,(R (R Z5711 u42 42) u50 50),Z1602,Z1602⟩,⟨(R u111 Z2487 111),Z7059,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3671⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4120,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z905 84),(R (R Z5350 u26 26) u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1839 u52 52),(R Z5872 u60 60),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2818 126),(R (R Z7447 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4648,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),(R Z5470 u42 42),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z6744,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3103,(R (R Z7740 u28 28) u92 92),Z3103,Z3103⟩⟩,⟨⟨Z573,(R Z4840 u107 107),Z573,Z573⟩,⟨Z1385,Z5634,Z1385,Z1385⟩,⟨Z2247,Z6905,Z2247,Z2247⟩,Z3452⟩,⟨⟨(R u71 Z745 71),(R Z5018 u42 42),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1655 u92 92) u94 94),(R (R Z5757 u42 42) u107 107),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u121 Z2550 121),(R (R Z7132 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z758,Z5038,Z758,Z758⟩,⟨(R u1 Z1666 1),(R Z5765 u42 42),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z7154,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4240,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z910,(R Z5355 u26 26),Z910,Z910⟩,⟨Z1849,(R u58 Z6001 58),Z1849,Z1849⟩,⟨Z2830,Z7460,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4687 u50 50) u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,(R Z5494 u50 50),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6753,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R (R Z7747 u28 28) u92 92),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z583,Z4846,Z583,Z583⟩,⟨(R Z1391 u92 92),(R Z5639 u50 50),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2280,Z6912,Z2280,Z2280⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z795,(R Z5207 u26 26),Z795,Z795⟩,⟨Z1740,(R (R Z5786 u42 42) u60 60),Z1740,Z1740⟩,⟨(R u116 Z2693 116),(R (R Z7228 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z290,(R Z4332 u42 42),Z290,Z290⟩,⟨(R u84 Z997 84),(R (R (R Z5388 u26 26) u60 60) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,(R u58 Z6245 58),Z1893,Z1893⟩,⟨Z2864,Z7532,Z2864,Z2864⟩⟩,⟨⟨Z470,Z4773,Z470,Z470⟩,⟨(R u71 Z1172 71),Z5525,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2047,Z6794,Z2047,Z2047⟩,⟨(R u126 Z3292 126),Z7781,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z628,(R Z4871 u107 107),Z628,Z628⟩,⟨(R Z1499 u125 125),(R (R Z5666 u42 42) u50 50),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61),Z6975,(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61),(R (R (R (R Z2318 u41 41) u46 46) u47 47) u61 61)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,Z5265,Z811,Z811⟩,⟨Z1762,(R Z5835 u60 60),Z1762,Z1762⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7272,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4420,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1054,(R Z5412 u26 26),Z1054,Z1054⟩,⟨Z1921,(R (R u58 (R Z6493 u28 28) 58) u92 92),Z1921,Z1921⟩,⟨(R u116 Z2909 116),(R (R Z7643 u28 28) u92 92),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z489,(R Z4796 u26 26),Z489,Z489⟩,⟨Z1222,Z5578,Z1222,Z1222⟩,⟨Z2076,(R (R Z6841 u28 28) u92 92),Z2076,Z2076⟩,Z3335⟩,⟨⟨Z657,(R Z4896 u60 60),Z657,Z657⟩,⟨Z1588,(R Z5697 u50 50),Z1588,Z1588⟩,⟨(R u111 (R Z2450 u107 107) 111),Z7027,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z5321 u26 26) u50 50),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1818,(R Z5857 u50 50),Z1818,Z1818⟩,⟨(R Z2770 u125 125),(R (R Z7358 u28 28) u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4564 u42 42),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1088,Z5440,Z1088,Z1088⟩,⟨Z1960,(R u58 Z6673 58),Z1960,Z1960⟩,⟨(R u121 Z2961 121),(R (R Z7692 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,(R Z4824 u60 60),Z546,Z546⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5612 u42 42),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2177,Z6868,Z2177,Z2177⟩,Z3386⟩,⟨⟨(R u7 Z710 7),(R Z4989 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5730 u60 60),Z1614,Z1614⟩,⟨Z2498,Z7075,Z2498,Z2498⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,(R (R Z5045 u50 50) u60 60),Z773,Z773⟩,⟨(R u65 Z1694 65),(R (R Z5774 u42 42) u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,Z7179,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4260 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5361 u26 26) u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 Z1856 116),(R u58 Z6057 58),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2842,Z7469,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),(R Z4722 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5500,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6758,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R Z7753 u28 28) u92 92),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4853 u50 50),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,Z5643,Z1461,Z1461⟩,⟨Z2284,Z6923,Z2284,Z2284⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,Z5219,Z799,Z799⟩,⟨Z1749,(R (R Z5802 u50 50) u107 107),Z1749,Z1749⟩,⟨(R u116 Z2697 116),(R (R Z7249 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z294,Z4356,Z294,Z294⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5394 u26 26),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1898,(R (R u58 (R Z6309 u28 28) 58) u92 92),Z1898,Z1898⟩,⟨Z2872,Z7557,Z2872,Z2872⟩⟩,⟨⟨Z477,Z4779,Z477,Z477⟩,⟨Z1182,Z5531,Z1182,Z1182⟩,⟨Z2054,Z6802,Z2054,Z2054⟩,⟨(R u126 Z3302 126),Z7793,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R Z4881 u60 60),Z635,Z635⟩,⟨Z1560,(R Z5671 u42 42),Z1560,Z1560⟩,⟨(R u111 Z2336 111),(R (R Z6982 u28 28) u92 92),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3974,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R (R Z5283 u60 60) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5841 u50 50) u60 60),Z1770,Z1770⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7286,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4476 u42 42),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1062,Z5419,Z1062,Z1062⟩,⟨Z1925,(R (R u58 (R Z6545 u28 28) 58) u92 92),Z1925,Z1925⟩,⟨Z2914,(R (R Z7647 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z503,Z4800,Z503,Z503⟩,⟨Z1232,Z5587,Z1232,Z1232⟩,⟨Z2080,(R (R Z6847 u28 28) u92 92),Z2080,Z2080⟩,Z3352⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4903 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1592,Z5701,Z1592,Z1592⟩,⟨Z2454,Z7039,Z2454,Z2454⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4060 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z895,(R (R Z5330 u26 26) u42 42),Z895,Z895⟩,⟨Z1823,(R Z5861 u50 50),Z1823,Z1823⟩,⟨(R u126 Z2806 126),(R (R Z7434 u28 28) u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4584 u42 42) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,Z5451,Z1105,Z1105⟩,⟨Z1969,Z6720,Z1969,Z1969⟩,⟨(R u121 Z3045 121),Z7714,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z551,(R Z4832 u50 50),Z551,Z551⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5622 u107 107),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6880,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3418⟩,⟨⟨(R u7 Z722 7),(R Z4996 u50 50),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5741 u50 50) u60 60),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z7103,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z780,(R Z5196 u26 26),Z780,Z780⟩,⟨(R u65 Z1701 65),(R (R Z5778 u42 42) u50 50),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7195,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z268,(R (R Z4291 u26 26) u50 50),Z268,Z268⟩,⟨(R u84 Z944 84),(R Z5370 u26 26),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 Z1860 116),(R u58 Z6081 58),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2853,(R (R Z7502 u28 28) u92 92),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z430 65),(R Z4741 u42 42),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R Z5506 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6775,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3246,(R (R Z7762 u28 28) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R Z597 u92 92),(R Z4861 u42 42),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1484,(R Z5650 u60 60),Z1484,Z1484⟩,⟨(R Z2289 u107 107),(R (R Z6936 u28 28) u92 92),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z803,(R Z5233 u60 60),Z803,Z803⟩,⟨Z1753,(R Z5811 u107 107),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7253 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z298,Z4376,Z298,Z298⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5403 u26 26) u50 50),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1903,(R u58 Z6333 58),Z1903,Z1903⟩,⟨Z2876,(R (R Z7591 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z481,(R Z4786 u26 26),Z481,Z481⟩,⟨(R Z1207 u20 20),(R Z5548 u42 42),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2061,(R (R Z6819 u28 28) u92 92),Z2061,Z2061⟩,⟨(R u126 Z3306 126),Z7822,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,Z4886,Z646,Z646⟩,⟨Z1574,(R (R Z5678 u60 60) u107 107),Z1574,Z1574⟩,⟨(R u111 Z2430 111),(R (R Z6994 u28 28) u92 92),(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z5295,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,(R Z5848 u60 60),Z1792,Z1792⟩,⟨Z2749,Z7298,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z333 71),(R Z4506 u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1072,Z5426,Z1072,Z1072⟩,⟨(R (R Z1945 u46 46) u54 54),(R u58 Z6569 58),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2921 116),Z7656,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z519,Z4808,Z519,Z519⟩,⟨(R u121 Z1271 121),Z5593,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),Z6851,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z689,(R (R Z4950 u26 26) u60 60),Z689,Z689⟩,⟨Z1598,(R Z5705 u60 60),Z1598,Z1598⟩,⟨(R (R Z2480 u46 46) u64 64),Z7055,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4100 u50 50),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z902 84),(R (R Z5346 u26 26) u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z5868 u60 60),Z1831,Z1831⟩,⟨(R u126 Z2813 126),(R (R Z7444 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4614 u60 60) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,(R (R Z5464 u42 42) u107 107),Z1114,Z1114⟩,⟨(R Z1975 u110 110),Z6731,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3057 121),(R (R Z7735 u28 28) u92 92),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z559,Z4837,Z559,Z559⟩,⟨Z1378,Z5627,Z1378,Z1378⟩,⟨(R (R (R Z2212 u41 41) u47 47) u59 59),Z6894,(R (R (R Z2212 u41 41) u47 47) u59 59),(R (R (R Z2212 u41 41) u47 47) u59 59)⟩,Z3428⟩,⟨⟨(R u71 Z739 71),Z5007,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R (R Z5754 u42 42) u107 107),Z1652,Z1652⟩,⟨(R u121 Z2544 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,(R (R Z5202 u26 26) u50 50),Z788,Z788⟩,⟨Z1712,(R Z5782 u42 42),Z1712,Z1712⟩,⟨(R u116 Z2646 116),Z7204,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z286,(R (R Z4308 u26 26) u60 60),Z286,Z286⟩,⟨(R u84 Z950 84),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 Z1864 116),(R u58 Z6185 58),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2858,(R (R Z7523 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R Z461 u26 26),Z4748,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u71 Z1165 71),(R Z5512 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z6786,Z2036,Z2036⟩,⟨(R u111 Z3256 111),Z7772,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z605,(R Z4865 u42 42),Z605,Z605⟩,⟨(R (R Z1495 u94 94) u125 125),Z5658,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2293 u107 107),Z6942,(R Z2293 u107 107),(R Z2293 u107 107)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z807,(R Z5252 u50 50),Z807,Z807⟩,⟨Z1758,(R Z5823 u50 50),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7264,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4404,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,(R (R Z5407 u26 26) u50 50),Z1032,Z1032⟩,⟨Z1911,(R u58 Z6469 58),Z1911,Z1911⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7614,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z485,(R (R Z4790 u26 26) u107 107),Z485,Z485⟩,⟨(R u84 Z1215 84),(R Z5558 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2070,(R (R Z6829 u28 28) u92 92),Z2070,Z2070⟩,⟨Z3321,Z7845,Z3321,Z3321⟩⟩,⟨⟨Z651,(R Z4890 u50 50),Z651,Z651⟩,⟨Z1583,(R Z5691 u60 60),Z1583,Z1583⟩,⟨(R u111 Z2441 111),(R (R Z7000 u28 28) u92 92),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4014 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z5308 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5853 u50 50),Z1814,Z1814⟩,⟨Z2761,(R (R Z7333 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z337 7),Z4544,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,(R Z5433 u42 42),Z1076,Z1076⟩,⟨Z1953,(R u58 Z6625 58),Z1953,Z1953⟩,⟨Z2928,Z7678,Z2928,Z2928⟩⟩,⟨⟨(R Z541 u107 107),(R Z4816 u42 42),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u121 Z1279 121),Z5603,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u107 107),Z6858,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3380⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4985 u50 50),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1603,(R (R Z5715 u42 42) u60 60),Z1603,Z1603⟩,⟨(R u111 Z2488 111),Z7061,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3672⟩⟩,⟨⟨⟨Z189,Z4196,Z189,Z189⟩,⟨(R u84 Z906 84),(R Z5351 u26 26),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1843 u52 52),(R u58 Z5957 58),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2821,(R (R Z7448 u28 28) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z369 71),(R Z4666 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1124 u94 94),(R (R Z5471 u42 42) u60 60),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z6749,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3105 116),(R (R Z7741 u28 28) u92 92),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z576,Z4842,Z576,Z576⟩,⟨Z1387,Z5635,Z1387,Z1387⟩,⟨Z2249,Z6906,Z2249,Z2249⟩,Z3455⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5019 u42 42) u60 60),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1656 u94 94),(R (R Z5758 u42 42) u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2551 121),(R (R Z7133 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z762,(R Z5040 u60 60),Z762,Z762⟩,⟨(R u1 Z1672 1),(R (R Z5766 u42 42) u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),Z7173,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4245 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,(R (R Z5357 u26 26) u50 50),Z915,Z915⟩,⟨(R u116 Z1850 116),(R u58 Z6009 58),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2833,Z7461,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4688 u50 50) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5496 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z6754 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3211,(R (R Z7748 u28 28) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z585,(R Z4847 u60 60),Z585,Z585⟩,⟨(R Z1392 u92 92),(R Z5640 u50 50),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2281,Z6919,Z2281,Z2281⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z796,Z5209,Z796,Z796⟩,⟨Z1743,(R Z5787 u42 42),Z1743,Z1743⟩,⟨(R u116 Z2694 116),Z7229,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z291,Z4340,Z291,Z291⟩,⟨(R u84 Z999 84),(R (R Z5389 u26 26) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,(R u58 Z6265 58),Z1894,Z1894⟩,⟨Z2865,Z7534,Z2865,Z2865⟩⟩,⟨⟨Z472,(R Z4774 u42 42),Z472,Z472⟩,⟨(R u71 Z1174 71),(R Z5526 u50 50),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,Z6795,Z2048,Z2048⟩,⟨(R u126 Z3293 126),Z7783,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z629,(R Z4873 u107 107),Z629,Z629⟩,⟨Z1553,(R Z5668 u42 42),Z1553,Z1553⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6976,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),(R (R Z5268 u42 42) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z5838 u50 50),Z1763,Z1763⟩,⟨(R u116 Z2713 116),Z7274,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4464 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,(R (R Z5413 u26 26) u60 60),Z1056,Z1056⟩,⟨Z1922,(R u58 Z6513 58),Z1922,Z1922⟩,⟨(R u116 Z2910 116),(R (R Z7644 u28 28) u92 92),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z490,(R (R Z4797 u26 26) u60 60),Z490,Z490⟩,⟨Z1223,Z5580,Z1223,Z1223⟩,⟨Z2077,(R (R Z6842 u28 28) u92 92),Z2077,Z2077⟩,Z3337⟩,⟨⟨Z663,Z4898,Z663,Z663⟩,⟨Z1589,Z5698,Z1589,Z1589⟩,⟨(R u111 Z2451 111),Z7033,(R u111 Z2451 111),(R u111 Z2451 111)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4042 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z891 84),(R Z5324 u26 26),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,(R (R Z5858 u50 50) u60 60),Z1819,Z1819⟩,⟨(R Z2771 u125 125),(R (R Z7401 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4568 u42 42) u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5441 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1962,(R u58 Z6685 58),Z1962,Z1962⟩,⟨(R u121 Z2962 121),(R (R Z7693 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z547,Z4825,Z547,Z547⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5615 u42 42) u60 60),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6870,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u7 Z713 7),Z4990,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5732 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2499,Z7077,Z2499,Z2499⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,(R Z5052 u60 60),Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R Z5775 u42 42) u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u122 122),(R (R Z7192 u28 28) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z247,(R Z4267 u26 26),Z247,Z247⟩,⟨(R Z941 u20 20),(R Z5362 u26 26),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,(R (R u58 (R Z6061 u28 28) 58) u92 92),Z1857,Z1857⟩,⟨Z2848,Z7473,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z424 65),(R Z4724 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5502,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z6760,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3242,(R (R Z7754 u28 28) u92 92),Z3242,Z3242⟩⟩,⟨⟨Z594,Z4856,Z594,Z594⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z5646,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2286,Z6925,Z2286,Z2286⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z800,(R Z5220 u60 60),Z800,Z800⟩,⟨Z1750,(R (R Z5804 u50 50) u107 107),Z1750,Z1750⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7250 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z295,Z4358,Z295,Z295⟩,⟨(R u84 Z1008 84),(R (R Z5395 u26 26) u60 60),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1899,(R u58 Z6313 58),Z1899,Z1899⟩,⟨Z2873,(R (R Z7568 u28 28) u92 92),Z2873,Z2873⟩⟩,⟨⟨Z478,Z4781,Z478,Z478⟩,⟨Z1197,(R Z5540 u60 60),Z1197,Z1197⟩,⟨Z2057,(R (R Z6808 u28 28) u92 92),Z2057,Z2057⟩,⟨(R u126 Z3303 126),Z7798,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z638,(R Z4883 u50 50),Z638,Z638⟩,⟨Z1565,(R (R Z5674 u50 50) u107 107),Z1565,Z1565⟩,⟨Z2339,Z6988,Z2339,Z2339⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z5286 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5842 u50 50),Z1773,Z1773⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7294,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1064,(R Z5421 u42 42),Z1064,Z1064⟩,⟨Z1928,(R (R u58 (R Z6549 u28 28) 58) u92 92),Z1928,Z1928⟩,⟨(R u116 Z2916 116),(R (R Z7648 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z512,Z4801,Z512,Z512⟩,⟨(R u121 Z1265 121),(R Z5588 u42 42),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2081,Z6848,Z2081,Z2081⟩,Z3353⟩,⟨⟨Z679,(R Z4931 u50 50),Z679,Z679⟩,⟨Z1594,Z5702,Z1594,Z1594⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7043 u28 28) u92 92),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4064,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z897,(R (R Z5338 u26 26) u60 60),Z897,Z897⟩,⟨Z1825,(R (R Z5862 u50 50) u60 60),Z1825,Z1825⟩,⟨(R u126 Z2807 126),Z7438,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4588 u42 42),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1108,(R Z5452 u60 60),Z1108,Z1108⟩,⟨(R Z1971 u110 110),(R (R Z6721 u28 28) u92 92),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3046 121),Z7723,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z553,Z4834,Z553,Z553⟩,⟨Z1341,(R (R Z5623 u60 60) u107 107),Z1341,Z1341⟩,⟨(R (R Z2188 u110 110) u122 122),Z6889,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3422⟩,⟨⟨(R Z728 u47 47),Z4999,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1640,(R Z5745 u60 60),Z1640,Z1640⟩,⟨(R u121 Z2538 121),(R (R Z7108 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R Z5197 u26 26),Z783,Z783⟩,⟨(R u65 Z1703 65),(R Z5779 u42 42),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2640 116),Z7197,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z269,(R Z4299 u26 26),Z269,Z269⟩,⟨(R u84 Z945 84),(R (R Z5371 u26 26) u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1861 116),(R u58 Z6085 58),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2854,Z7508,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z431 65),(R Z4745 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R Z5508 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),(R (R Z6783 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u111 Z3247 111),(R (R Z7765 u28 28) u92 92),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4862 u42 42) u50 50),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1485,(R Z5652 u60 60),Z1485,Z1485⟩,⟨(R Z2290 u107 107),Z6937,(R Z2290 u107 107),(R Z2290 u107 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z804,Z5235,Z804,Z804⟩,⟨Z1755,(R (R Z5812 u60 60) u107 107),Z1755,Z1755⟩,⟨(R u116 Z2703 116),(R (R Z7256 u28 28) u92 92),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4384 u42 42),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5404 u26 26) u50 50),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1905,(R (R u58 (R Z6409 u28 28) 58) u92 92),Z1905,Z1905⟩,⟨Z2877,(R (R Z7592 u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z482,(R Z4787 u26 26),Z482,Z482⟩,⟨(R u84 Z1209 84),(R (R Z5549 u42 42) u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2064,Z6820,Z2064,Z2064⟩,⟨Z3315,Z7823,Z3315,Z3315⟩⟩,⟨⟨Z647,(R Z4887 u60 60),Z647,Z647⟩,⟨Z1580,(R Z5681 u50 50),Z1580,Z1580⟩,⟨(R u111 Z2431 111),(R (R Z6995 u28 28) u92 92),(R u111 Z2431 111),(R u111 Z2431 111)⟩,Z3613⟩⟩,⟨⟨⟨Z87,Z4002,Z87,Z87⟩,⟨(R u65 Z851 65),(R Z5296 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z5850 u60 60),Z1794,Z1794⟩,⟨Z2752,Z7300,Z2752,Z2752⟩⟩,⟨⟨Z334,(R Z4508 u60 60),Z334,Z334⟩,⟨Z1073,Z5428,Z1073,Z1073⟩,⟨(R (R Z1948 u46 46) u54 54),(R u58 Z6581 58),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2922 116),Z7659,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z522,(R Z4811 u60 60),Z522,Z522⟩,⟨(R u121 Z1274 121),Z5594,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),Z6852,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨(R Z699 u94 94),(R Z4964 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1600,Z5706,Z1600,Z1600⟩,⟨(R u111 Z2485 111),Z7056,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3665⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4108,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z903 84),(R Z5347 u26 26),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R Z5869 u60 60),Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R (R Z7445 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4636,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,(R (R Z5467 u42 42) u50 50),Z1118,Z1118⟩,⟨(R Z1976 u110 110),Z6733,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3059 121),(R (R Z7736 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z561,Z4838,Z561,Z561⟩,⟨Z1379,(R Z5630 u60 60),Z1379,Z1379⟩,⟨(R (R Z2213 u41 41) u59 59),Z6901,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3443⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5010 u60 60),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R (R Z5755 u42 42) u50 50) u107 107),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),(R (R Z7130 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,(R Z5203 u26 26),Z790,Z790⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z5783 u42 42),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R u116 Z2647 116),(R (R Z7205 u28 28) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z287,Z4316,Z287,Z287⟩,⟨(R u84 Z952 84),(R (R Z5383 u26 26) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1866,(R (R u58 (R Z6193 u28 28) 58) u92 92),Z1866,Z1866⟩,⟨Z2860,(R (R Z7524 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4749 u60 60),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u71 Z1167 71),(R Z5515 u50 50),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2041,Z6788,Z2041,Z2041⟩,⟨(R u111 Z3257 111),Z7775,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z609,(R (R Z4866 u42 42) u60 60),Z609,Z609⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5661 u60 60),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2294,Z6955,Z2294,Z2294⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z808,(R Z5256 u60 60),Z808,Z808⟩,⟨Z1759,(R Z5824 u50 50),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7266,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4408,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1046,(R Z5409 u26 26),Z1046,Z1046⟩,⟨Z1914,(R u58 Z6473 58),Z1914,Z1914⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7623,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z486,(R Z4792 u26 26),Z486,Z486⟩,⟨(R u84 Z1219 84),(R Z5574 u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,Z6835,Z2071,Z2071⟩,Z3325⟩,⟨⟨Z652,(R Z4891 u50 50),Z652,Z652⟩,⟨Z1584,(R Z5694 u50 50),Z1584,Z1584⟩,⟨(R u111 Z2443 111),Z7004,(R u111 Z2443 111),(R u111 Z2443 111)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4022,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,(R Z5310 u60 60),Z859,Z859⟩,⟨(R Z1815 u107 107),(R Z5854 u50 50),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2766 u125 125),Z7337,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4548 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,(R Z5434 u107 107),Z1077,Z1077⟩,⟨Z1954,(R u58 Z6633 58),Z1954,Z1954⟩,⟨(R u121 Z2955 121),(R (R Z7688 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4817 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1280 121),(R Z5606 u60 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2164,Z6859,Z2164,Z2164⟩,Z3382⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4986,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1604,(R (R Z5719 u50 50) u107 107),Z1604,Z1604⟩,⟨(R u111 Z2489 111),Z7070,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3674⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4200,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z907,(R Z5352 u26 26),Z907,Z907⟩,⟨(R Z1844 u52 52),(R u58 Z5981 58),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2825,(R (R Z7449 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z370 71),(R Z4675 u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u94 94),(R Z5472 u42 42),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z3114 116),(R (R Z7742 u28 28) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z577,(R Z4843 u50 50),Z577,Z577⟩,⟨(R Z1388 u92 92),(R Z5636 u60 60),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2251,(R (R Z6907 u28 28) u92 92),Z2251,Z2251⟩,Z3467⟩,⟨⟨(R u71 Z748 71),(R (R Z5027 u60 60) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1658 u92 92) u94 94),(R (R (R Z5759 u42 42) u60 60) u107 107),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨Z2556,(R (R Z7136 u28 28) u92 92),Z2556,Z2556⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3761,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z770,Z5041,Z770,Z770⟩,⟨(R u65 Z1689 65),(R (R Z5768 u42 42) u50 50),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2599 116),Z7176,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4248 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z928,(R Z5358 u26 26),Z928,Z928⟩,⟨(R u116 Z1852 116),(R u58 Z6029 58),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2834,Z7463,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z418 65),(R Z4703 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R (R Z5497 u50 50) u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6756,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R Z7749 u28 28) u92 92),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z587,Z4848,Z587,Z587⟩,⟨Z1393,(R (R Z5641 u50 50) u60 60),Z1393,Z1393⟩,⟨Z2282,Z6920,Z2282,Z2282⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,(R Z5212 u42 42),Z797,Z797⟩,⟨Z1744,(R (R Z5788 u42 42) u60 60),Z1744,Z1744⟩,⟨(R u116 Z2695 116),(R (R Z7238 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z292,Z4342,Z292,Z292⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5391 u26 26) u50 50),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1895,(R u58 Z6273 58),Z1895,Z1895⟩,⟨Z2866,Z7538,Z2866,Z2866⟩⟩,⟨⟨Z473,(R Z4775 u107 107),Z473,Z473⟩,⟨(R u71 Z1175 71),Z5529,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R (R Z6796 u28 28) u92 92),Z2052,Z2052⟩,⟨(R u126 Z3294 126),Z7787,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z631,(R (R Z4874 u60 60) u107 107),Z631,Z631⟩,⟨Z1554,(R Z5669 u42 42),Z1554,Z1554⟩,⟨(R u111 Z2332 111),Z6977,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),(R (R Z5271 u42 42) u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1764,(R Z5839 u50 50),Z1764,Z1764⟩,⟨Z2719,Z7278,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),Z4472,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1058,(R (R Z5415 u26 26) u60 60),Z1058,Z1058⟩,⟨Z1923,(R (R u58 (R Z6537 u28 28) 58) u92 92),Z1923,Z1923⟩,⟨(R u116 Z2911 116),(R (R Z7645 u28 28) u92 92),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z491,(R Z4798 u26 26),Z491,Z491⟩,⟨(R u84 Z1225 84),(R Z5584 u60 60),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2078,(R (R Z6843 u28 28) u92 92),Z2078,Z2078⟩,Z3341⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4899 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1590,Z5699,Z1590,Z1590⟩,⟨(R u111 (R Z2452 u107 107) 111),Z7037,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4044 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5325 u26 26) u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R Z5859 u50 50),Z1820,Z1820⟩,⟨(R u126 Z2800 126),(R (R Z7413 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4576 u42 42),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5448 u50 50),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1963,Z6717,Z1963,Z1963⟩,⟨(R u121 Z2963 121),(R (R Z7696 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z548,Z4826,Z548,Z548⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5616 u42 42),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6874,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3390⟩,⟨⟨(R u7 Z716 7),Z4991,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5736 u60 60),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z7078,Z2500,Z2500⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z777,(R Z5054 u60 60),Z777,Z777⟩,⟨(R u65 Z1698 65),(R (R Z5776 u42 42) u50 50),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7193,Z2613,Z2613⟩⟩,⟨⟨Z262,(R Z4271 u26 26),Z262,Z262⟩,⟨(R Z942 u20 20),(R (R Z5367 u26 26) u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 Z1858 116),(R u58 Z6065 58),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2850,Z7479,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z427 65),(R Z4732 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5503,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6763,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u111 Z3243 111),(R (R Z7755 u28 28) u92 92),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4857 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5647,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2287,Z6926,Z2287,Z2287⟩,Z3503⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z801,Z5223,Z801,Z801⟩,⟨Z1751,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1751,Z1751⟩,⟨(R u116 Z2700 116),(R (R Z7251 u28 28) u92 92),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z296,(R Z4364 u60 60),Z296,Z296⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5397 u26 26) u50 50),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1900,(R u58 Z6321 58),Z1900,Z1900⟩,⟨Z2874,(R (R Z7589 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z479,(R Z4782 u60 60),Z479,Z479⟩,⟨(R Z1203 u20 20),(R (R Z5542 u42 42) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2058,Z6814,Z2058,Z2058⟩,⟨(R u126 Z3304 126),Z7799,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z641,Z4884,Z641,Z641⟩,⟨Z1566,(R Z5676 u107 107),Z1566,Z1566⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6992 u28 28) u92 92),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3988 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R Z5290 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1779,Z5844,Z1779,Z1779⟩,⟨Z2746,Z7295,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z331 71),(R Z4490 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1067,(R Z5422 u107 107),Z1067,Z1067⟩,⟨Z1931,(R (R u58 (R Z6553 u28 28) 58) u92 92),Z1931,Z1931⟩,⟨(R u116 Z2917 116),(R (R Z7651 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z514,(R Z4803 u42 42),Z514,Z514⟩,⟨(R u121 Z1268 121),Z5590,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2082,Z6849,Z2082,Z2082⟩,Z3357⟩,⟨⟨Z680,(R Z4935 u60 60),Z680,Z680⟩,⟨Z1595,(R Z5703 u60 60),Z1595,Z1595⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7045,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3656⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4084 u42 42),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z899,(R Z5340 u26 26),Z899,Z899⟩,⟨Z1827,(R Z5864 u60 60),Z1827,Z1827⟩,⟨(R u126 Z2809 126),Z7440,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4594 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1109,Z5453,Z1109,Z1109⟩,⟨(R Z1972 u110 110),Z6722,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3048 121),(R (R Z7733 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z555,Z4835,Z555,Z555⟩,⟨Z1358,(R Z5624 u107 107),Z1358,Z1358⟩,⟨Z2198,(R (R Z6891 u28 28) u92 92),Z2198,Z2198⟩,Z3425⟩,⟨⟨(R u71 Z733 71),(R Z5000 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1641,(R Z5750 u60 60),Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R (R Z7118 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,(R (R Z5198 u26 26) u42 42),Z785,Z785⟩,⟨(R u65 Z1704 65),(R Z5780 u42 42),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2644 116),Z7198,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z270,(R Z4303 u26 26),Z270,Z270⟩,⟨(R u84 Z947 84),(R (R Z5374 u26 26) u42 42),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1862,(R (R u58 (R Z6129 u28 28) 58) u92 92),Z1862,Z1862⟩,⟨Z2855,Z7518,Z2855,Z2855⟩⟩,⟨⟨Z436,Z4746,Z436,Z436⟩,⟨(R u71 Z1158 71),Z5509,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6784,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u111 Z3254 111),Z7769,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z599,(R Z4863 u42 42),Z599,Z599⟩,⟨Z1487,(R Z5653 u42 42),Z1487,Z1487⟩,⟨(R Z2291 u107 107),Z6939,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z805,(R Z5245 u60 60),Z805,Z805⟩,⟨Z1756,(R (R Z5814 u60 60) u107 107),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7258,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4388 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,(R (R Z5405 u26 26) u50 50),Z1023,Z1023⟩,⟨Z1908,(R u58 Z6457 58),Z1908,Z1908⟩,⟨Z2878,(R (R Z7593 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z483,(R Z4788 u26 26),Z483,Z483⟩,⟨Z1210,(R Z5550 u42 42),Z1210,Z1210⟩,⟨Z2067,Z6824,Z2067,Z2067⟩,⟨Z3318,Z7826,Z3318,Z3318⟩⟩,⟨⟨Z649,Z4888,Z649,Z649⟩,⟨Z1581,(R Z5687 u50 50),Z1581,Z1581⟩,⟨(R u111 Z2435 111),(R (R Z6996 u28 28) u92 92),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R Z4010 u42 42),Z88,Z88⟩,⟨(R u65 Z853 65),(R (R Z5301 u50 50) u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,Z5851,Z1803,Z1803⟩,⟨Z2755,Z7302,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z335 7),(R Z4516 u42 42),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1074,(R Z5429 u60 60),Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),(R u58 Z6585 58),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u116 Z2923 116),Z7662,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z525,Z4812,Z525,Z525⟩,⟨(R u121 Z1276 121),(R Z5596 u60 60),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6855,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3375⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4977 u60 60),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1601,(R Z5707 u60 60),Z1601,Z1601⟩,⟨(R u111 Z2486 111),(R (R Z7058 u28 28) u92 92),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3670⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4116 u60 60),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z904 84),(R Z5349 u26 26),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1836,(R Z5871 u60 60),Z1836,Z1836⟩,⟨(R u126 Z2816 126),(R (R Z7446 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4644 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,(R Z5468 u42 42),Z1121,Z1121⟩,⟨Z1977,(R (R Z6738 u28 28) u92 92),Z1977,Z1977⟩,⟨(R Z3069 u107 107),(R (R Z7737 u28 28) u92 92),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z564,(R Z4839 u42 42),Z564,Z564⟩,⟨Z1384,(R Z5632 u50 50),Z1384,Z1384⟩,⟨Z2242,Z6903,Z2242,Z2242⟩,Z3451⟩,⟨⟨(R u71 Z742 71),(R (R Z5015 u42 42) u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1654 u92 92) u94 94),(R (R Z5756 u42 42) u107 107),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u121 Z2548 121),(R (R Z7131 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,(R Z5205 u26 26),Z791,Z791⟩,⟨(R Z1734 u42 42),(R (R Z5784 u42 42) u60 60),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 Z2649 116),(R (R Z7217 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z288,Z4322,Z288,Z288⟩,⟨Z958,(R (R (R Z5384 u26 26) u50 50) u107 107),Z958,Z958⟩,⟨Z1871,(R u58 Z6209 58),Z1871,Z1871⟩,⟨Z2862,(R (R Z7526 u28 28) u92 92),Z2862,Z2862⟩⟩,⟨⟨Z467,Z4750,Z467,Z467⟩,⟨(R u71 Z1169 71),Z5516,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2042,Z6789,Z2042,Z2042⟩,⟨(R Z3259 u125 125),Z7777,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z621,(R Z4867 u42 42),Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5663 u42 42) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2295,(R (R Z6961 u28 28) u92 92),Z2295,Z2295⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z809,Z5257,Z809,Z809⟩,⟨Z1760,(R Z5825 u50 50),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7267,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4412,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,(R (R Z5410 u26 26) u60 60),Z1051,Z1051⟩,⟨Z1919,(R u58 Z6477 58),Z1919,Z1919⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7633 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z487,(R (R Z4793 u26 26) u50 50),Z487,Z487⟩,⟨(R u84 Z1220 84),(R (R Z5575 u50 50) u60 60),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2072,(R (R Z6839 u28 28) u92 92),Z2072,Z2072⟩,Z3326⟩,⟨⟨Z653,(R (R Z4892 u50 50) u60 60),Z653,Z653⟩,⟨Z1585,(R Z5695 u50 50),Z1585,Z1585⟩,⟨(R u111 (R Z2448 u107 107) 111),Z7008,(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4028 u50 50),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,(R Z5312 u60 60),Z864,Z864⟩,⟨(R Z1816 u107 107),(R (R Z5855 u50 50) u60 60),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2767 u125 125),(R (R Z7355 u28 28) u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4556 u42 42) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,(R Z5437 u50 50),Z1079,Z1079⟩,⟨Z1956,(R u58 Z6649 58),Z1956,Z1956⟩,⟨(R u121 Z2956 121),(R (R Z7689 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4820 u50 50),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1282,(R (R Z5608 u42 42) u107 107),Z1282,Z1282⟩,⟨Z2166,Z6864,Z2166,Z2166⟩,Z3384⟩,⟨⟨Z705,Z4987,Z705,Z705⟩,⟨Z1605,(R (R Z5723 u60 60) u107 107),Z1605,Z1605⟩,⟨(R u111 Z2490 111),(R (R Z7072 u28 28) u92 92),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4216 u42 42),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,(R (R Z5353 u26 26) u42 42),Z908,Z908⟩,⟨Z1845,(R (R u58 (R Z5989 u28 28) 58) u92 92),Z1845,Z1845⟩,⟨Z2826,(R (R Z7452 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨Z386,(R (R Z4685 u50 50) u60 60),Z386,Z386⟩,⟨(R Z1127 u94 94),(R Z5480 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z6751,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u92 92) u122 122),(R (R Z7743 u28 28) u92 92),(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨Z579,Z4844,Z579,Z579⟩,⟨(R Z1389 u92 92),Z5637,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2260,Z6909,Z2260,Z2260⟩,Z3469⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5036 u50 50),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1659,(R (R Z5760 u42 42) u107 107),Z1659,Z1659⟩,⟨(R u116 Z2589 116),Z7141,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35376 ok35376)
