import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s36745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 8560081977201117233194) (lf 57349)) (node (lf 2214846487) (lf 116555749425163) (lf 2214846487) (lf 2214846487)) (node (lf 16711688377) (lf 100064014762038) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 7305703361494888349704) (lf 1794139) (lf 1794139))) (node (node (lf 10268844169) (lf 3244363) (lf 7674755369545411149892) (lf 10268844169)) (node (lf 12148056227) (lf 8264961083723387158552) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744801) (lf 1008918475173527628) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 7010501415318493364236) (lf 15504023779) (lf 15504023779))) (node (node (lf 10805715085) (lf 1035911486239457304) (lf 10805715085) (lf 10805715085)) (node (lf 11611234467) (lf 8412535047308448284716) (lf 11611234467) (lf 11611234467)) (node (lf 7047012361) (lf 134702523547656) (lf 7047012361) (lf 7047012361)) (node (lf 16712016101) (lf 7305604289999667413014) (lf 16712016101) (lf 16712016101))) (node (node (lf 13745439023113) (lf 1008906381149601846) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 8412580087702768582708) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 1103509464806129726) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040055) (lf 7305703374689027883040) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335429) (lf 3227941) (lf 936849889374634032) (lf 1335429)) (node (lf 12819095703) (lf 1035951068658057312) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221082) (lf 9150539925943575281722) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 7453367386077380771848) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 11611021453) (lf 3342687) (lf 11611021453) (lf 11611021453)) (node (lf 1368103) (lf 9150449835259330035736) (lf 1368103) (lf 1368103)) (node (lf 5033746499) (lf 8486529211176512684116) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 8781415867995595816972) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10134659219) (lf 954857684640038919) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292621) (lf 7822284272944942678060) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 1103496267310956556) (lf 120410416455883) (lf 120410416455883)) (node (lf 630829) (lf 1071957876451164182) (lf 630829) (lf 630829))) (node (node (lf 101715631349909) (lf 981886979388424203) (lf 101715631349909) (lf 101715631349909)) (node (lf 169328347742228) (lf 9150593965840568942644) (lf 169328347742228) (lf 169328347742228)) (node (lf 123159329734800) (lf 6272523563778688778248) (lf 123159329734800) (lf 123159329734800)) (node (lf 2105589) (lf 7305793446681575456800) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 999903583229689918) (lf 2483101701)) (node (lf 10805780625) (lf 1117019160485757030) (lf 10805780625) (lf 10805780625)) (node (lf 69823350956091) (lf 8265096213702441074752) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913153249393756454942) (lf 5682263784414951669772) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385031) (lf 3252619) (lf 385031) (lf 385031)) (node (lf 11208532105) (lf 8265123213309972791320) (lf 11208532105) (lf 11208532105)) (node (lf 6778691653) (lf 9150612001129799385178) (lf 6778691653) (lf 6778691653)) (node (lf 128108608643271) (lf 7453367388276404027404) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10268876947) (lf 1116987274916986924) (lf 10268876947) (lf 10268876947)) (node (lf 4228243495) (lf 954857686519414828) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 1103478676466827296) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 828753601236353050) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12550660251) (lf 1008911876090232843) (lf 12550660251) (lf 12550660251)) (node (lf 101717107957911) (lf 837769593765707830) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704818709) (lf 8191020976244990836744) (lf 5704818709) (lf 5704818709)) (node (lf 3162371) (lf 8560054952304818077732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 999913478834339920) (lf 13221666949)) (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 864796144299262110) (lf 1026926276613275712) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025212113) (lf 7305586270103599759372) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433759) (lf 105562176487435) (lf 1433759) (lf 1433759)) (node (lf 15637815433) (lf 1116976278525575192) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7305631310497920057364) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 30238650343447) (lf 1026919677798285323) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605713) (lf 9150620983040286703660) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 1103478677137915946) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7674701303260138422298) (lf 1859795) (lf 1859795))) (node (node (lf 14832328845) (lf 1035940071326973963) (lf 14832328845) (lf 14832328845)) (node (lf 106115288719541) (lf 8412670160794827784246) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254830104774) (lf 828750301493461000) (lf 135254830104774) (lf 135254830104774)) (node (lf 3293449) (lf 882806693175001126) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548869) (lf 3293463) (lf 909828291207708714) (lf 548869)) (node (lf 4228112411) (lf 1008926169741606919) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 1558297154224209946) (lf 882806691161735176) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 221195) (lf 3342673) (lf 8560289157077627813956) (lf 221195)) (node (lf 125906229436579) (lf 7084387477402337886232) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 9150621000632472748108) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892579) (lf 828753600296828940) (lf 1892579) (lf 1892579))) (node (node (lf 11879456905) (lf 1116976279800709144) (lf 11879456905) (lf 11879456905)) (node (lf 12550791339) (lf 819749698637578284) (lf 12550791339) (lf 12550791339)) (node (lf 860229) (lf 1103492968507588616) (lf 860229) (lf 860229)) (node (lf 16040681643) (lf 8191075027137100775446) (lf 16040681643) (lf 16040681643))) (node (node (lf 1677910025) (lf 1026920779927552054) (lf 1677910025) (lf 1677910025)) (node (lf 12148170915) (lf 918833287546896436) (lf 12148170915) (lf 12148170915)) (node (lf 6510223437) (lf 1103512763743715396) (lf 6510223437) (lf 6510223437)) (node (lf 2023607) (lf 855785095008075808) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1335431) (lf 3227943) (lf 7305793455477668479024) (lf 1335431)) (node (lf 1318945) (lf 123154631360608) (lf 1318945) (lf 1318945)) (node (lf 12953559227) (lf 8412724206189379584058) (lf 12953559227) (lf 12953559227)) (node (lf 14832853197) (lf 8781532959386884407304) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472325) (lf 3359079) (lf 13758472325) (lf 13758472325)) (node (lf 10847144912193109417990) (lf 8265060162915189489688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14161584323) (lf 1035944470044786772) (lf 14161584323) (lf 14161584323)) (node (lf 9003056068993060733092) (lf 7453277316283856453644) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10403111059) (lf 981879282806915083) (lf 10403111059) (lf 10403111059)) (node (lf 792728653582860428) (lf 864785693971841068) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698520779) (lf 1103478675661520916) (lf 14698520779) (lf 14698520779)) (node (lf 69826438291535) (lf 7674737329858134196246) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 720660063086346376) (lf 1035930175722176523) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101716973625493) (lf 9150611980239078457396) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586627) (lf 7453115184498247565320) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 8560181050895361425440) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630618117) (lf 3391797) (lf 909834889216999492) (lf 4630618117)) (node (lf 15100813457) (lf 136348502524016) (lf 15100813457) (lf 15100813457)) (node (lf 69823216705591) (lf 9150539929242110165056) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 6272559594774731063308) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81605370723245044590002182) (lf 3449251) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637815463) (lf 981868290106933272) (lf 15637815463) (lf 15637815463)) (node (lf 125907840311491) (lf 119855224062042) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777063) (lf 8560181039900245147660) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136283283) (lf 837768490630152203) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 8412697176895033917484) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 1103478676735262756) (lf 114912724033677) (lf 114912724033677)) (node (lf 974931) (lf 7453250302382673575962) (lf 974931) (lf 974931))) (node (node (lf 14698373275) (lf 105562176880704) (lf 14698373275) (lf 14698373275)) (node (lf 101717107859607) (lf 8265006136212335362102) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 6493929528659879837704) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3252619) (lf 855785095276511268) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3350935) (lf 1071984267011932264) (lf 73735)) (node (lf 12013887651) (lf 9150359763266782461976) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 105561572900928) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 6272586616372495335436) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1187857) (lf 774702701744422923) (lf 1187857) (lf 1187857)) (node (lf 1044931881714614408) (lf 7822230229749414133804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503777987) (lf 1117018060370149476) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 828755799856988180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256632915856673923078) (lf 98965375549492) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124826914795126800) (lf 7527091336166825705524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 1103490772168654896) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 7674755346455666966554) (lf 2040053) (lf 2040053))) (node (node (lf 12684894349) (lf 1117004865827602443) (lf 12684894349) (lf 12684894349)) (node (lf 12953526455) (lf 8265123229802647207990) (lf 12953526455) (lf 12953526455)) (node (lf 135254830006422) (lf 8560009900915381501960) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3244315) (lf 7453340383171314171946) (lf 286731)) (node (lf 6375858207) (lf 1035947767908483083) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814563866) (lf 8043699252721969889338) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350171) (lf 999900281473581064) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1269899) (lf 3359067) (lf 8560289158177139441734) (lf 1269899)) (node (lf 12148056197) (lf 8412553050711841521688) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 8412697198885266473044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 6494019602851450667020) (lf 1859747) (lf 1859747))) (node (node (lf 14027202705) (lf 810742500255236140) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131685) (lf 8043618180232095678508) (lf 26941055131685) (lf 26941055131685)) (node (lf 663561) (lf 1103512759717183496) (lf 663561) (lf 663561)) (node (lf 15973564586) (lf 828753600967917590) (lf 15973564586) (lf 15973564586))) (node (node (lf 2214797321) (lf 1116992772206690358) (lf 2214797321) (lf 2214797321)) (node (lf 12282388627) (lf 8412670159695316156468) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298487312) (lf 1103509465611436106) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 141303956299961) (lf 936849888300892192) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597579) (lf 3162411) (lf 8191291214212866113584) (lf 1597579)) (node (lf 10625756950164884619280) (lf 1035953265466703883) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12953559221) (lf 9150611983537613340730) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 8560181037701221892104) (lf 1843421) (lf 1843421))) (node (node (lf 139275) (lf 3244399) (lf 139275) (lf 139275)) (node (lf 15503515811) (lf 9150503878454858579992) (lf 15503515811) (lf 15503515811)) (node (lf 15235342531) (lf 116556689178708) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 891813890684928012) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14161240211) (lf 1026915279751708683) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 8265060173910305767468) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 1103509461987557396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361578709332299202606) (lf 8781695096670051434518) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 828750302635262088) (lf 102263037575179) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9002857885867424645268) (lf 1035926878798266420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 6124985639985762959368) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 6272640672762163413028) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 9463472261) (lf 3522869) (lf 1071964475802632260) (lf 9463472261)) (node (lf 1335331) (lf 136348502573176) (lf 1335331) (lf 1335331)) (node (lf 106115691405471) (lf 981890279399964736) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 7231790286609372577804) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 12416589989) (lf 1008889887871205400) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 8781559983183671934988) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 117108257235077) (lf 918833289358835764) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226795) (lf 8412724198492798189612) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 1103490771363348516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1666396739890462770) (lf 7674638252865355120666) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805797013) (lf 1116998270033264704) (lf 10805797013) (lf 10805797013)) (node (lf 105015642742935) (lf 7822338321638029361206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 7305586267904576503816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3350935) (lf 1044936279626416164) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 3522881) (lf 7674737351848366751806) (lf 1122439)) (node (lf 55528894275619) (lf 8264952076524132401176) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691421881) (lf 954875278705459276) (lf 106115691421881) (lf 106115691421881)) (node (lf 1153045214564941984) (lf 7453178237092054122508) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5435957261) (lf 864774700399067160) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 810742498443296812) (lf 1400875) (lf 1400875)) (node (lf 581701) (lf 136347898544240) (lf 581701) (lf 581701)) (node (lf 8121032807) (lf 891813891221798932) (lf 8121032807) (lf 8121032807))) (node (node (lf 10671562903) (lf 837769590141796363) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 7822257255745224917044) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 134702926594110) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 8781650062872800903194) (lf 2023543) (lf 2023543))) (node (node (lf 846764701211852940) (lf 1008922871206674439) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16711622839) (lf 1008906379606097974) (lf 16711622839) (lf 16711622839)) (node (lf 6510256153) (lf 828753600028393480) (lf 6510256153) (lf 6510256153)) (node (lf 3211535) (lf 7305793449980110340134) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 855785096081817648) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 1117012563684425818) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276715) (lf 9150503897146556252218) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887652990688889487364) (lf 3539291) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 125906229502117) (lf 8043645190834743672856) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602263833815416992) (lf 8412724220483030745172) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 57731139018789) (lf 7305676342096147333132) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 864785695515344940) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 837764096207568940) (lf 3020251173) (lf 3020251173)) (node (lf 12175202411205714526218) (lf 1103478675124649996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 925773) (lf 855785094336987158) (lf 925773) (lf 925773))) (node (node (lf 88520954929289) (lf 864793392365174842) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 981883682330198068) (lf 1482805) (lf 1482805)) (node (lf 1008921229322190992) (lf 5460866824533992112136) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 7305766425083811184672) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 882809992917844030) (lf 7158066364012550996100)) (node (lf 15100813471) (lf 1117018059967332363) (lf 15100813471) (lf 15100813471)) (node (lf 1548469) (lf 1116994970625966138) (lf 1548469) (lf 1548469)) (node (lf 1826911) (lf 8560226073697495678984) (lf 1826911) (lf 1826911))) (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (node (lf 127005875298467) (lf 8486457120597125791768) (lf 127005875298467) (lf 127005875298467)) (node (lf 1613893) (lf 1008926170815397978) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7453340366678639755276) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46732801122323) (lf 94565516541963) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 918828890439909420) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1103496267982045206) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211049) (lf 6272631660065350516762) (lf 7584211049) (lf 7584211049))) (node (node (lf 10404368998033136959498) (lf 954868683179196480) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503578662) (lf 7822257256844736544822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569923) (lf 7231790284410349322248) (lf 14698569923) (lf 14698569923)) (node (lf 17249018081) (lf 828755800930730020) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3473719) (lf 1044943977549987910) (lf 10000375941)) (node (lf 3422871587) (lf 7084324427007554584600) (lf 3422871587) (lf 3422871587)) (node (lf 105015911309471) (lf 1008911878103760960) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338129) (lf 8191020978444014092300) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695883) (lf 3408255) (lf 1695883) (lf 1695883)) (node (lf 15637880997) (lf 1026904286380720152) (lf 15637880997) (lf 15637880997)) (node (lf 1026932878448541828) (lf 1117015860944175200) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 7010438369321756573716) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14295670933) (lf 981883684142137396) (lf 14295670933) (lf 14295670933)) (node (lf 16040583343) (lf 1026915280557473836) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 134702523793446) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 891813891624452122) (lf 2007219) (lf 2007219))) (node (node (lf 10403094669) (lf 981896874993221643) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361651925142) (lf 918834387058524214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 7231817306008113594376) (lf 16577716423) (lf 16577716423)) (node (lf 3178761) (lf 6494019617145101828134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3260743) (lf 8560226103384309628990) (lf 1122313)) (node (lf 10773132750418740527108) (lf 6863008534118911098904) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389089) (lf 9150566957436944203852) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 7305631306099873546252) (lf 1859683) (lf 1859683))) (node (node (lf 3288604689) (lf 981868287690473483) (lf 3288604689) (lf 3288604689)) (node (lf 10994520702000933650442) (lf 7084369473998944649260) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7047094343) (lf 1103469878763061256) (lf 7047094343) (lf 7047094343)) (node (lf 8121098345) (lf 8191246162823429537812) (lf 8121098345) (lf 8121098345))) (node (node (lf 12282224791) (lf 918834388870463542) (lf 12282224791) (lf 12282224791)) (node (lf 12953460881) (lf 837768494254080052) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 134704134553680) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 828755800662294560) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282450497676) (lf 1026937269984591883) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 136902151184565) (lf 1026920779055136822) (lf 136902151184565) (lf 136902151184565)) (node (lf 991329) (lf 8560036922513145774088) (lf 991329) (lf 991329)) (node (lf 3326223) (lf 828759099868315690) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 8781442906086034505770) (lf 90117)) (node (lf 4228128799) (lf 1117009264881107028) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184537) (lf 1116992771602710582) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 7674638242969750470664) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 684626317392527492) (lf 3342667) (lf 8560199085085080240196) (lf 684626317392527492)) (node (lf 15369281699) (lf 8412535036313332006936) (lf 15369281699) (lf 15369281699)) (node (lf 106115557171377) (lf 1026932872743518284) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876195) (lf 7453223273088327909388) (lf 1876195) (lf 1876195))) (node (node (lf 11879456909) (lf 1035911484024225803) (lf 11879456909) (lf 11879456909)) (node (lf 12550774955) (lf 8486322023603420708908) (lf 12550774955) (lf 12550774955)) (node (lf 663621) (lf 1103486371437723656) (lf 663621) (lf 663621)) (node (lf 136355080093924) (lf 828750302432985110) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1677910037) (lf 1008906378532012043) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 7822338320538517733428) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1103490773510832196) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 7674638256163890004000) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597573) (lf 3309861) (lf 1044936280431722544) (lf 1597573)) (node (lf 14966579351) (lf 1035951066443415563) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 954865384040333370) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 7674728314962298044424) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 13758505101) (lf 3514795) (lf 13758505101) (lf 13758505101)) (node (lf 56628540137507) (lf 864774699795087384) (lf 56628540137507) (lf 56628540137507)) (node (lf 5570617411) (lf 1026937270790029396) (lf 5570617411) (lf 5570617411)) (node (lf 128108474179749) (lf 828759097855049740) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10403094675) (lf 954857688062918700) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 8043645201829859950636) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 1103509461450686476) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 7305766419586253045782) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 981886982677020730) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973740181) (lf 1008905281033994292) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 828739306377019400) (lf 1728595) (lf 1728595)) (node (lf 2105565) (lf 7674728328156437577760) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630585349) (lf 3260721) (lf 1044939579503476798) (lf 4630585349)) (node (lf 12953329817) (lf 1117019159478976523) (lf 12953329817) (lf 12953329817)) (node (lf 35738356211743) (lf 8412670166292385923136) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913288357932668928030) (lf 5903624713299868942348) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (node (lf 15637733541) (lf 8412697165899917639704) (lf 15637733541) (lf 15637733541)) (node (lf 6778560517) (lf 1026940570264436826) (lf 6778560517) (lf 6778560517)) (node (lf 128108608643239) (lf 7453376395475658784780) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 117108257235091) (lf 94567060717612) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 9150539918246993887276) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 134702523744288) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161841) (lf 6494019610548032061466) (lf 7584161841) (lf 7584161841))) (node (node (lf 14698143899) (lf 1008911878976176192) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091751) (lf 9150422830154240180278) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531270608053633044) (lf 8559955857719852957704) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 8781415881189735350308) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 1044949475108126800) (lf 13221798021)) (node (lf 11476983971) (lf 8412490000317058220056) (lf 11476983971) (lf 11476983971)) (node (lf 864796144030826654) (lf 1035933474928508992) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345490641) (lf 7453160222693544607756) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1695903) (lf 112159246352395) (lf 1695903) (lf 1695903)) (node (lf 15637880969) (lf 83571340345368) (lf 15637880969) (lf 15637880969)) (node (lf 6912860231) (lf 1035953267077333092) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 7674566191972782178324) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84022336846697872777953286) (lf 1026919680415924276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446957) (lf 1116987273641852972) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731147) (lf 1103509463463952426) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7305793443383040573466) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 112157702848519) (lf 10805747853) (lf 10805747853)) (node (lf 12416639157) (lf 954863184077553718) (lf 12416639157) (lf 12416639157)) (node (lf 122059885166742) (lf 7231844327605877866504) (lf 122059885166742) (lf 122059885166742)) (node (lf 3178765) (lf 891813892429758502) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155655) (lf 3326231) (lf 936849888971980842) (lf 155655)) (node (lf 6375596059) (lf 1008926169741606923) (lf 6375596059) (lf 6375596059)) (node (lf 34638576050203) (lf 8412580091001303466042) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558295504352788506) (lf 891813890416492552) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 352267) (lf 3391829) (lf 8560199086184591867974) (lf 352267)) (node (lf 12148121765) (lf 7527109335172172431384) (lf 12148121765) (lf 12148121765)) (node (lf 141300197695649) (lf 1117004865827897420) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 7010510422517748121612) (lf 15504007363) (lf 15504007363))) (node (node (lf 14026940553) (lf 83571944439832) (lf 14026940553) (lf 14026940553)) (node (lf 12550758563) (lf 7084387488397454164012) (lf 12550758563) (lf 12550758563)) (node (lf 565257) (lf 1103496267042521096) (lf 565257) (lf 565257)) (node (lf 15235375275) (lf 8560009908611962896406) (lf 15235375275) (lf 15235375275))) (node (node (lf 18143619751945) (lf 1035927976698888203) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 7583965261) (lf 1103496271203270726) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 882806692772347936) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 3260711) (lf 7674737344151785357360) (lf 1597575)) (node (lf 53330676293657) (lf 1117015861950873696) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107381) (lf 1008908578629353530) (lf 12685107381) (lf 12685107381)) (node (lf 1810651) (lf 7453376393276635529224) (lf 1810651) (lf 1810651))) (node (node (lf 112711552835717) (lf 3424615) (lf 112711552835717) (lf 112711552835717)) (node (lf 88859811120685952352403462) (lf 8412634115505134338072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15235326147) (lf 9150621005030519259220) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 7674638245168773726220) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 12013723795) (lf 981879286095626284) (lf 12013723795) (lf 12013723795)) (node (lf 846773498580123788) (lf 9150449846254446313516) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198019) (lf 134702523645972) (lf 13893198019) (lf 13893198019)) (node (lf 69826438291503) (lf 8191246163922941165590) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828750302635278484) (lf 102262098051083) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857885867424759972) (lf 1026919679543509044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1745107) (lf 5682263782215928414216) (lf 1745107) (lf 1745107)) (node (lf 1810621) (lf 8560226086891635212320) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 936856486981271620) (lf 2483200005)) (node (lf 15101075617) (lf 136347495825419) (lf 15101075617) (lf 15101075617)) (node (lf 96114251522628260181950494) (lf 954868682575216704) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195679) (lf 6493920523659648335884) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187979) (lf 3473785) (lf 1187979) (lf 1187979)) (node (lf 12416508041) (lf 8412724187497681911832) (lf 12416508041) (lf 12416508041)) (node (lf 125908377182403) (lf 1117012562812010586) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805324288199) (lf 7674755338759085572108) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10268876933) (lf 837768496066019380) (lf 10268876933) (lf 10268876933)) (node (lf 12819243183) (lf 8486484153190006341676) (lf 12819243183) (lf 12819243183)) (node (lf 121509793800333) (lf 134702523777060) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7674611231267590848538) (lf 974899) (lf 974899))) (node (node (lf 120409073901723) (lf 105560632983563) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 8412580088802280210486) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364884) (lf 828744803935240200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260675) (lf 882806693040783396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3375425) (lf 7305793463174249873470) (lf 188423)) (node (lf 15235113123) (lf 774702707247513624) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 1116998269160849472) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345375905) (lf 6493947545257412608012) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1140957193) (lf 774702708119928856) (lf 1140957193) (lf 1140957193)) (node (lf 1044936279761125512) (lf 8043591158634331406380) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15503843527) (lf 1117019159479058534) (lf 15503843527) (lf 15503843527)) (node (lf 7047274597) (lf 7453250299084138692628) (lf 7047274597) (lf 7047274597))) (node (node (lf 10256632915856606773254) (lf 1116991672695062580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11216124835161333678096) (lf 8264961099116549947444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 100949364644900102929465414) (lf 1103496269726875696) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007269) (lf 8191291202118238208026) (lf 2007269) (lf 2007269))) (node (node (lf 14832377997) (lf 1117004867103031372) (lf 14832377997) (lf 14832377997)) (node (lf 106115288719513) (lf 8412697182392592056374) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568218308758) (lf 6272631650169745866760) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293453) (lf 1044936279760633894) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548875) (lf 3326235) (lf 7674701312056231444522) (lf 548875)) (node (lf 10805829787) (lf 119854284357639) (lf 10805829787) (lf 10805829787)) (node (lf 1414162721943142426) (lf 8265060181606887161914) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510733373595) (lf 1044936277747367944) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1400971) (lf 3391835) (lf 8560226109981379395658) (lf 1400971)) (node (lf 15369412773) (lf 837753101091291160) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595545760) (lf 8486484175180238897236) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 828755799320117260) (lf 1876069) (lf 1876069))) (node (node (lf 7674638256168252833928) (lf 819749699241558060) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 26941055131661) (lf 8264979109117012951084) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094281) (lf 1103463281961631756) (lf 7047094281) (lf 7047094281)) (node (lf 15168258218) (lf 7674593214670058078230) (lf 15168258218) (lf 15168258218))) (node (node (lf 88520954929301) (lf 1116992772475125814) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 954862084565925940) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573325) (lf 1103509466014089296) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905775456441) (lf 999900283084193824) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335443) (lf 3195179) (lf 8560226095687728234544) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 125351842578439) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953559213) (lf 1026922978078392378) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 7674755336560062316552) (lf 14832804045) (lf 14832804045))) (node (node (lf 139271) (lf 3285391) (lf 139271) (lf 139271)) (node (lf 12282355879) (lf 8043735262827291246616) (lf 12282355879) (lf 12282355879)) (node (lf 14161633475) (lf 1117009264277127252) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 909828289194442764) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7748434236364146507923) (lf 1026915282369413164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 8412634126500250615852) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1103478675795738646) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 6272613645666841002010) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 102263910547514) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1116991671688364084) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 6493920521460625080328) (lf 1794259) (lf 1794259)) (node (lf 1720444884563640382) (lf 828753601907441700) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 909835988728627270) (lf 10000343173)) (node (lf 2617548835) (lf 6641602569237720039448) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372719) (lf 8412724209487914467392) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967070879) (lf 7305577262904345001996) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 11879620745) (lf 8486529178191163850776) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 1026943868799320160) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 8191291194421656813580) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136316053) (lf 954862082686615563) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 1008900882047959084) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989720716) (lf 1103496268921569316) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 8191147086930162090010) (lf 2023669) (lf 2023669))) (node (node (lf 10805797005) (lf 105562176995392) (lf 10805797005) (lf 10805797005)) (node (lf 135802505322647) (lf 8043699250522946633782) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967005383) (lf 7674521149379438624776) (lf 14967005383) (lf 14967005383)) (node (lf 3449251) (lf 7674701308757696561188) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 3547567) (lf 8191246185913173721150) (lf 1237127)) (node (lf 29140078338053) (lf 8412526029114077249560) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691421873) (lf 9150539935839179931724) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005126304) (lf 7674539165976971395084) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 2214731785) (lf 864774695634010123) (lf 2214731785) (lf 2214731785)) (node (lf 90067113590792198824411146) (lf 9150395803058917769260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047012421) (lf 1103458883646619656) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642341) (lf 936849887495585812) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12282175639) (lf 837769595577647158) (lf 12282175639) (lf 12282175639)) (node (lf 12953460909) (lf 8264979113515059462196) (lf 12953460909) (lf 12953460909)) (node (lf 16040730831) (lf 134703329247300) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7305649331493499338784) (lf 8523817079) (lf 8523817079))) (node (node (lf 990879889287708812) (lf 1008922873824018516) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 136901614297241) (lf 1008906380545622070) (lf 136901614297241) (lf 136901614297241)) (node (lf 991317) (lf 7231871349203642138632) (lf 991317) (lf 991317)) (node (lf 3244303) (lf 7674737338654227218470) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 882806693846089776) (lf 1106053)) (node (lf 10671579287) (lf 119855223881739) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 8265096210403906191418) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 7674701293364533772296) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9887797105876965343236) (lf 3211615) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 125905692565637) (lf 8265006119719660945432) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 1008922872280514644) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 7453250294686092181516) (lf 6778560549) (lf 6778560549))) (node (node (lf 5570207763) (lf 864785690750451723) (lf 5570207763) (lf 5570207763)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500821782538) (lf 134702523580428) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 925741) (lf 882806692101259286) (lf 925741) (lf 925741))) (node (node (lf 101715631349911) (lf 918836583665713163) (lf 101715631349911) (lf 101715631349911)) (node (lf 29140480991253) (lf 8412724202890844700724) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912791199888) (lf 5534653800828964536328) (lf 114912791199888) (lf 114912791199888)) (node (lf 1153058410315284664) (lf 7453340377673756033056) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1089541) (lf 3326251) (lf 891817192172601406) (lf 1089541)) (node (lf 106113677910169) (lf 1117018061242564708) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548461) (lf 8412634137495366893632) (lf 1548461) (lf 1548461)) (node (lf 69825498701915) (lf 8560289124092278980616) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 253963) (lf 3359091) (lf 253963) (lf 253963)) (node (lf 8486322024707295297670) (lf 954846691403137048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704818755) (lf 1008926171754922074) (lf 5704818755) (lf 5704818755)) (node (lf 108203214782563847118798918) (lf 7674701295563557027852) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 29138736029701) (lf 94567329038380) (lf 29138736029701) (lf 29138736029701)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 1103509462121775126) (lf 5167996941) (lf 5167996941)) (node (lf 7584210993) (lf 6493992588950267789338) (lf 7584210993) (lf 7584210993))) (node (node (lf 10404369013426299748362) (lf 954868679756480523) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11437512784544503578646) (lf 8043618185729653817398) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569875) (lf 7305577260705321746440) (lf 14698569875) (lf 14698569875)) (node (lf 17249018049) (lf 7010528450110397169700) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 1071965575314260038) (lf 11074117765)) (node (lf 11208532131) (lf 7527046284777389129752) (lf 11208532131) (lf 11208532131)) (node (lf 7084410014100092207262) (lf 8486529200181396406336) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338081) (lf 8559955859918876213260) (lf 6510338081) (lf 6510338081))) (node (node (lf 1302663) (lf 3441023) (lf 1302663) (lf 1302663)) (node (lf 15637717129) (lf 1035911484695953432) (lf 15637717129) (lf 15637717129)) (node (lf 1026937276495052932) (lf 123153758945376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 8559964871516177481748) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 117110136283269) (lf 1008905279020367879) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 9150611975841031946284) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1103489671985922086) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 909828290133966874) (lf 2023651) (lf 2023651))) (node (node (lf 12684845205) (lf 1008918473160097803) (lf 12684845205) (lf 12684845205)) (node (lf 9076626847213796245654) (lf 918834387998048310) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 7305604282303086018568) (lf 14966907031) (lf 14966907031)) (node (lf 3211529) (lf 828755801064947750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 7674737355146901635140) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 7084369463003828371480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 8412724216084984234060) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913040483) (lf 7453205258689818394636) (lf 6913040483) (lf 6913040483))) (node (node (lf 5436088337) (lf 981868290979348504) (lf 5436088337) (lf 5436088337)) (node (lf 102816082665643) (lf 7527091331768779194412) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436399625) (lf 1103472077786349576) (lf 5436399625) (lf 5436399625)) (node (lf 136904835916005) (lf 8191291198819703324692) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6715326495144419672198) (lf 954863182198259723) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864788446912544912) (lf 837768495193604148) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 134705074077790) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7010528447911373914144) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282853150860) (lf 1035944469373550603) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12416622745) (lf 9150620988537844842550) (lf 12416622745) (lf 12416622745)) (node (lf 794649) (lf 6494019600652427411464) (lf 794649) (lf 794649)) (node (lf 3178773) (lf 7010555475006696325162) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 855785095679164458) (lf 155653)) (node (lf 6375612447) (lf 1117009265149542484) (lf 6375612447) (lf 6375612447)) (node (lf 16711622809) (lf 7527136375461634375738) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275530) (lf 8560081958509419560968) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1138699) (lf 3490127) (lf 8191291225207982391364) (lf 1138699)) (node (lf 99517413499043) (lf 819738702581776408) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557105825) (lf 9150611993433217990732) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 8781388846397831544844) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940557) (lf 83570400100363) (lf 14026940557) (lf 14026940557)) (node (lf 102816082649251) (lf 819749697698054188) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047094341) (lf 1103489669972656136) (lf 7047094341) (lf 7047094341)) (node (lf 16040878283) (lf 7305631311597431685142) (lf 16040878283) (lf 16040878283))) (node (node (lf 18143619768329) (lf 1008906381418037302) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 8043699249423435006004) (lf 12282405043) (lf 12282405043)) (node (lf 6510223439) (lf 1103496271069052996) (lf 6510223439) (lf 6510223439)) (node (lf 2023655) (lf 8560081971703559094304) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1138823) (lf 3162407) (lf 7453340386469849055280) (lf 1138823)) (node (lf 14966841503) (lf 123152819290119) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 8412697184591615311930) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 8191237149027105013768) (lf 15101305051) (lf 15101305051))) (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (node (lf 10846928735012479320070) (lf 7822338305145354944536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13356277955) (lf 9150611997831264501844) (lf 13356277955) (lf 13356277955)) (node (lf 1099005867797004484) (lf 7010555458514021908492) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 12013707411) (lf 954857684640038923) (lf 12013707411) (lf 12013707411)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574823) (lf 7674701301061115166742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715631349897) (lf 1008908580441292858) (lf 101715631349897) (lf 101715631349897)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 7231754255613330292744) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 7453376406470775062560) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1071961177267748926) (lf 1409392645)) (node (lf 15100813465) (lf 126452293746699) (lf 15100813465) (lf 15100813465)) (node (lf 69823350956087) (lf 8486457142587358347328) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 6051198665889813790732) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (node (lf 12416589991) (lf 8486484142194890063896) (lf 12416589991) (lf 12416589991)) (node (lf 55531042086981) (lf 9150621008329054142554) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726957799) (lf 7674737324360576057356) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12147925139) (lf 94566456066059) (lf 12147925139) (lf 12147925139)) (node (lf 7449600047) (lf 954857687458938924) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1103509462792863776) (lf 112713566560397) (lf 112713566560397)) (node (lf 7583965233) (lf 828755800259641370) (lf 7583965233) (lf 7583965233))) (node (node (lf 12550627475) (lf 1026926274868150283) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091735) (lf 7527136373262611120182) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 5903633718300100444168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7010555471708161441828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 1071971072872398928) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 8486276976612030644248) (lf 12013854883) (lf 12013854883)) (node (lf 860289795624386718) (lf 9150620994035402981440) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025113761) (lf 5903651734897633214476) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1695919) (lf 126452897726475) (lf 1695919) (lf 1695919)) (node (lf 828759099600830600) (lf 6715425585324827770924) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 1117018059967430756) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 8560009907512451268628) (lf 1908841) (lf 1908841))) (node (node (lf 10256524826167014998022) (lf 1035926877187244043) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215908654132681342992) (lf 94566456623148) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 134702523875376) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7674728324857902694426) (lf 1728691) (lf 1728691))) (node (node (lf 12684894357) (lf 112157702848523) (lf 12684894357) (lf 12684894357)) (node (lf 101717107974297) (lf 9150539923744552026166) (lf 101717107974297) (lf 101717107974297)) (node (lf 135254830104726) (lf 7305631303900850290696) (lf 135254830104726) (lf 135254830104726)) (node (lf 3195149) (lf 909828290939273254) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286727) (lf 3162395) (lf 999900283755282474) (lf 286727)) (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814629418) (lf 864793390553235514) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12765570287405265141786) (lf 909828288926007304) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 614411) (lf 3424597) (lf 8191291226307494019142) (lf 614411)) (node (lf 11611185285) (lf 7822257240352062128152) (lf 11611185285) (lf 11611185285)) (node (lf 141300197630113) (lf 112158642667596) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 7305658327697637818380) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879587985) (lf 83571339624459) (lf 11879587985) (lf 11879587985)) (node (lf 6862972516324592599178) (lf 7527109346167288709164) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7046995977) (lf 1103503963624030216) (lf 7046995977) (lf 7046995977)) (node (lf 15973761226) (lf 6272631657866327261206) (lf 15973761226) (lf 15973761226))) (node (node (lf 2214797333) (lf 100063074762763) (lf 2214797333) (lf 2214797333)) (node (lf 12550856883) (lf 918833288486420532) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192781) (lf 1103503967784779846) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161192) (lf 891813892027105312) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1204363) (lf 3309863) (lf 8191246178216592326704) (lf 1204363)) (node (lf 53330676293649) (lf 1117015862219309152) (lf 53330676293649) (lf 53330676293649)) (node (lf 12685107373) (lf 1008908579568877626) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 7674737322161552801800) (lf 15101305045) (lf 15101305045))) (node (node (lf 13758734477) (lf 3457383) (lf 13758734477) (lf 13758734477)) (node (lf 11745419427) (lf 8486421091800106762264) (lf 11745419427) (lf 11745419427)) (node (lf 13624729795) (lf 1035944470984310868) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867796758692) (lf 855785093665898508) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14161207443) (lf 1008900880973791243) (lf 14161207443) (lf 14161207443)) (node (lf 846771849111306380) (lf 864785694911365164) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698537163) (lf 1103489670777962516) (lf 14698537163) (lf 14698537163)) (node (lf 13503521126143398363182) (lf 8560181045397803286550) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 828746454143238280) (lf 102263910432826) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 1035926877858742324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 5903624711100845686792) (lf 14698586323) (lf 14698586323)) (node (lf 140753864720572) (lf 8781587015776552484896) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 4630683653) (lf 3473717) (lf 999906881764573252) (lf 4630683653)) (node (lf 123708011454617) (lf 136348770959472) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405495) (lf 8265123235300205346880) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321423) (lf 828743704692031500) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 15637880999) (lf 1008889886931681304) (lf 15637880999) (lf 15637880999)) (node (lf 125908377247941) (lf 8486529217773582450784) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608413863) (lf 8191264172823892541452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12147957909) (lf 864790088797028363) (lf 12147957909) (lf 12147957909)) (node (lf 16040468655) (lf 981879284283686956) (lf 16040468655) (lf 16040468655)) (node (lf 990906280989769924) (lf 1103486373316771876) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 8191120065332397817882) (lf 811059) (lf 811059))) (node (node (lf 120409073868947) (lf 105562445316160) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 864791191529979958) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098995421161226388) (lf 7010438362724686807048) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293443) (lf 891813892295540772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3408193) (lf 7674728344649111994430) (lf 319495)) (node (lf 8338730055520019054755) (lf 7527082313574408159256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 8265096220299510841420) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564942032) (lf 828747003226963980) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2214731789) (lf 837753097467133963) (lf 2214731789) (lf 2214731789)) (node (lf 1044936280432230536) (lf 8264952087519248678956) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1035941177349128326) (lf 126452293828710) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 8191120062033862934548) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 100615582834835) (lf 1116991672963498036) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702701) (lf 819754095744565300) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 1103509463866605616) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 8560226083593100328986) (lf 2007253) (lf 2007253))) (node (node (lf 12684796045) (lf 112158642372619) (lf 12684796045) (lf 12684796045)) (node (lf 136902151184567) (lf 981884781841825846) (lf 136902151184567) (lf 136902151184567)) (node (lf 794709) (lf 7231862342004387381256) (lf 794709) (lf 794709)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286739) (lf 3178785) (lf 8191210146121038413866) (lf 286739)) (node (lf 10805829783) (lf 119854284357643) (lf 10805829783) (lf 10805829783)) (node (lf 11584834533905444192282) (lf 8412634134196832010298) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066955) (lf 1071957875511640072) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 1663115) (lf 3440987) (lf 8560289163674697580624) (lf 1663115)) (node (lf 15369281669) (lf 837753102030815256) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595480224) (lf 981901274516242516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806309) (lf 7010528436916257636364) (lf 6778806309) (lf 6778806309))) (node (node (lf 1204243) (lf 819749693805658123) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 8412553061706957799468) (lf 3288703019) (lf 3288703019)) (node (lf 860169) (lf 1103472078054785036) (lf 860169) (lf 860169)) (node (lf 130857051963562) (lf 6494019608349008805910) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 84122774184073) (lf 100064014286859) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 9150539922645040398388) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 1103512764549021776) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956185273) (lf 1044936279357980704) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1597587) (lf 3244331) (lf 8560289146082511536176) (lf 1597587)) (node (lf 10805829785) (lf 125351842578443) (lf 10805829785) (lf 10805829785)) (node (lf 1581245) (lf 9150620990736868098106) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 8560199052099731406856) (lf 1810645) (lf 1810645))) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 15503581351) (lf 8265096191712208519192) (lf 15503581351) (lf 15503581351)) (node (lf 15235375299) (lf 8412724223781565628506) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 918828889500385324) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 134702523662358) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 7453205266386399789082) (lf 16040911023) (lf 16040911023))) (node (node (lf 50031738740763) (lf 918839882200645643) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 98964503134260) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 828743704423596040) (lf 1728707) (lf 1728707)) (node (lf 1720444884563509310) (lf 7305658340891777351716) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 11074084997) (lf 3408183) (lf 936857586492899398) (lf 11074084997)) (node (lf 2885984291) (lf 6715389545532692463640) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 1008911877164236864) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 7453151215494289850380) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1302667) (lf 3359103) (lf 1302667) (lf 1302667)) (node (lf 15637815461) (lf 1026904285441196056) (lf 15637815461) (lf 15637815461)) (node (lf 1026937276964839618) (lf 1035951067114553440) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726941383) (lf 8781587004781436207116) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12147925125) (lf 954862086377865268) (lf 12147925125) (lf 12147925125)) (node (lf 12819226791) (lf 9150593961442522431532) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1103509463061299236) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 855785094605422618) (lf 2007267) (lf 2007267))) (node (node (lf 12684894363) (lf 105561572507659) (lf 12684894363) (lf 12684894363)) (node (lf 7010591510958326464662) (lf 8265060179407863906358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005335) (lf 8559964864919107715080) (lf 14967005335) (lf 14967005335)) (node (lf 3547567) (lf 8560145024297365651492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3211591) (lf 8560181067388035842110) (lf 1368199)) (node (lf 55528894341157) (lf 810731503327019032) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 8412697194487219961932) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564843680) (lf 8191048000041778364428) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3288473609) (lf 954846692946640920) (lf 3288473609) (lf 3288473609)) (node (lf 10994466657705893576714) (lf 810742499382820908) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4765294601) (lf 1103463281693196296) (lf 4765294601) (lf 4765294601)) (node (lf 7584161893) (lf 7305793440084505690132) (lf 7584161893) (lf 7584161893))) (node (node (lf 10671546515) (lf 864791188308672523) (lf 10671546515) (lf 10671546515)) (node (lf 11879686289) (lf 8412553066105004310580) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 134703463465030) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 828753601639006240) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282853200020) (lf 1008922871206674443) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953526453) (lf 1026920778115612726) (lf 12953526453) (lf 12953526453)) (node (lf 696345) (lf 7305658325498614562824) (lf 696345) (lf 696345)) (node (lf 3260687) (lf 8191246172719034187814) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 891813893100847152) (lf 1138821)) (node (lf 12819095707) (lf 119856096591962) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 8412670162993851039802) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 8560145008904202862600) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 81000834017446539126980612) (lf 3277151) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229436549) (lf 8412580072309605793816) (lf 125906229436549) (lf 125906229436549)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 8191120057635816423436) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1812127763) (lf 918828887084204043) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 837764097147093036) (lf 3288703013) (lf 3288703013)) (node (lf 12175256455500754599946) (lf 1103489670241091596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 827469) (lf 891813891356016662) (lf 827469) (lf 827469))) (node (node (lf 101715094462601) (lf 954865381221548043) (lf 101715094462601) (lf 101715094462601)) (node (lf 169328347856932) (lf 8486511179185817124916) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008921229322190992) (lf 5903588682303826657288) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 7674701306558673305632) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 872488965) (lf 3178801) (lf 909831590682116158) (lf 872488965)) (node (lf 123705863954585) (lf 125352782102539) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 918839884616663104) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 8781695088973470040072) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 385035) (lf 3391859) (lf 385035) (lf 385035)) (node (lf 11879637157) (lf 9150539907251877609496) (lf 11879637157) (lf 11879637157)) (node (lf 5704884293) (lf 8486529214475047567450) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563847118798886) (lf 8191210129628363997196) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 46732801155093) (lf 1116987274648551468) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 134702523695130) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913489) (lf 7453223280784909303834) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85232590957989897410068490) (lf 954868683447631936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512780695877238806) (lf 8264979114614571089974) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 7453151213295266594824) (lf 1744981) (lf 1744981)) (node (lf 17248821441) (lf 7305676355290286866468) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 936859785516154954) (lf 13221601413)) (node (lf 11476967587) (lf 7822194189957278826520) (lf 11476967587) (lf 11476967587)) (node (lf 864796144299327662) (lf 1026926275673751616) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 8781316788803793485836) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433735) (lf 3506559) (lf 1433735) (lf 1433735)) (node (lf 12416589961) (lf 9150620972045170425880) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 1117015861346893920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 7453178241490100633620) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7822230218758660702340) (lf 1008905281637974068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 1026915281496997932) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1103496269055787046) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 936849887898239002) (lf 2023635) (lf 2023635))) (node (node (lf 14832328853) (lf 1026932871938015243) (lf 14832328853) (lf 14832328853)) (node (lf 9076653869361651826838) (lf 8043735279319965663286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716375) (lf 7674539163777948139528) (lf 16577716375) (lf 16577716375)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9731907717) (lf 3342663) (lf 8191246189211708604484) (lf 9731907717)) (node (lf 88255274414894044026257412) (lf 7822239225953552613400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691323553) (lf 1008918474234003532) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806339) (lf 8781370831999322030092) (lf 6778806339) (lf 6778806339))) (node (node (lf 5436219409) (lf 1008889888475185176) (lf 5436219409) (lf 5436219409)) (node (lf 11745468587) (lf 7822239236948668891180) (lf 11745468587) (lf 11745468587)) (node (lf 860231) (lf 1103473177297993736) (lf 860231) (lf 860231)) (node (lf 15638257893) (lf 8781695095570539806740) (lf 15638257893) (lf 15638257893))) (node (node (lf 1253401) (lf 954863185889493046) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 7822284277342989189172) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 134705745166440) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 7305676353091263610912) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 116555749425159) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 1035927978309894198) (lf 16711622837) (lf 16711622837)) (node (lf 8120967193) (lf 7305676339897124077576) (lf 8120967193) (lf 8120967193)) (node (lf 3195157) (lf 7305703380186586021930) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 891813892698193962) (lf 286725)) (node (lf 2080595991) (lf 116556688949259) (lf 2080595991) (lf 2080595991)) (node (lf 9150449853405433594008) (lf 7822284280641524072506) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224275482) (lf 855785093397463048) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 106507) (lf 3178833) (lf 8560226106682844512324) (lf 106507)) (node (lf 125905692565667) (lf 819738703521300504) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 1026932873683042380) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 6272640659568023879692) (lf 15369789603) (lf 15369789603))) (node (node (lf 10805715081) (lf 1116976279532273688) (lf 10805715081) (lf 10805715081)) (node (lf 11745452195) (lf 9150404810258172526636) (lf 11745452195) (lf 11745452195)) (node (lf 5436383241) (lf 1103490769484300296) (lf 5436383241) (lf 5436383241)) (node (lf 16040878251) (lf 7674566193072293806102) (lf 16040878251) (lf 16040878251))) (node (node (lf 2214797335) (lf 1026920777309929483) (lf 2214797335) (lf 2214797335)) (node (lf 12550840499) (lf 8412634130898297126964) (lf 12550840499) (lf 12550840499)) (node (lf 7583965263) (lf 1103509465208782916) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 8781442900588476366880) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1204359) (lf 3211559) (lf 8560145030894435418160) (lf 1204359)) (node (lf 8191210140627843104918) (lf 123152819290123) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855786745484361882) (lf 981886980865081402) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853205) (lf 8560172030501967134728) (lf 14832853205) (lf 14832853205))) (node (node (lf 11610988677) (lf 3457381) (lf 11610988677) (lf 11610988677)) (node (lf 10847144907794593103878) (lf 8043699234030272217112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713411) (lf 1026937271729553492) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004452) (lf 7305703363693911605260) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 14161191059) (lf 954857688331354156) (lf 14161191059) (lf 14161191059)) (node (lf 846773498580123812) (lf 8486367059599694495788) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13758980291) (lf 1103473178103300116) (lf 13758980291) (lf 13758980291)) (node (lf 69826572574767) (lf 7305793441184017317910) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6789122479188201341064) (lf 1026922976333217803) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 1026919678603984948) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704933443) (lf 7305541231908302716936) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 7674737335355692335136) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 891820490707484740) (lf 2483134469)) (node (lf 12953329809) (lf 136347495825415) (lf 12953329809) (lf 12953329809)) (node (lf 34638576148527) (lf 954868681635692608) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321435) (lf 6124985642184786214924) (lf 15101321435) (lf 15101321435))) (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (node (lf 11879637129) (lf 981868289167409176) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 1117012562409291866) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 8191246158425383026700) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14295408787) (lf 819754091852234763) (lf 14295408787) (lf 14295408787)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 1103475378200330276) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454063665) (lf 7010528444612839030810) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14698111123) (lf 1035933474257109003) (lf 14698111123) (lf 14698111123)) (node (lf 135802505339063) (lf 7822284278442500816950) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510330671253) (lf 6051207670890045292552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 7305703376888051138596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3326271) (lf 1044957171689521246) (lf 1105927)) (node (lf 15235080355) (lf 774702706307989528) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 1116998268758130752) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 6051225687487578062860) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7600842271574581133446) (lf 774702707851493400) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1044936280432230564) (lf 7527082324569524437036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893165251) (lf 125352782200932) (lf 13893165251) (lf 13893165251)) (node (lf 62129454243941) (lf 828753600833699860) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256632912558071889926) (lf 98963563118603) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124835161333678124) (lf 1116987274044571692) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 1103489672657010736) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 8560172040397571784730) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14832378005) (lf 1117004866834595916) (lf 14832378005) (lf 14832378005)) (node (lf 136901614297269) (lf 954863185017077814) (lf 136901614297269) (lf 136901614297269)) (node (lf 135254024700054) (lf 7674566185375712411656) (lf 135254024700054) (lf 135254024700054)) (node (lf 3244301) (lf 936849888703545382) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155659) (lf 3195163) (lf 1044936280029069354) (lf 155659)) (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 1414164371814629402) (lf 9150449853951027707962) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350219) (lf 936849886690279432) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1155211) (lf 3490133) (lf 8560226107782356140102) (lf 1155211)) (node (lf 15369347237) (lf 8264979098121896673304) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 1117004866230616140) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 7453232280287582666764) (lf 1859779) (lf 1859779))) (node (node (lf 14027071633) (lf 810742494416699403) (lf 14027071633) (lf 14027071633)) (node (lf 1417261) (lf 7822257251347178405932) (lf 1417261) (lf 1417261)) (node (lf 860241) (lf 1103509461182251016) (lf 860241) (lf 860241)) (node (lf 15973761194) (lf 7305649325995941199894) (lf 15973761194) (lf 15973761194))) (node (node (lf 1677893641) (lf 100064887177270) (lf 1677893641) (lf 1677893641)) (node (lf 12282388643) (lf 8265096207105371308084) (lf 12282388643) (lf 12282388643)) (node (lf 7584096337) (lf 1103509465343000646) (lf 7584096337) (lf 7584096337)) (node (lf 141303956300009) (lf 909828290536620064) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1335435) (lf 3326247) (lf 8560181059691454447664) (lf 1335435)) (node (lf 10625612834976808763408) (lf 123154363039840) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1548475) (lf 1026922977138868282) (lf 1548475) (lf 1548475)) (node (lf 15101305037) (lf 8191246156226359771144) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282290339) (lf 918817894384107544) (lf 12282290339) (lf 12282290339)) (node (lf 14161600707) (lf 1117009263874408532) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 882806691430170636) (lf 1892455) (lf 1892455))) (node (node (lf 12013756563) (lf 1008900883859898412) (lf 12013756563) (lf 12013756563)) (node (lf 846773498580074636) (lf 7822338316140471222316) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698504387) (lf 1103490770289606676) (lf 14698504387) (lf 14698504387)) (node (lf 13503584177088541343790) (lf 8781587010278994346006) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 828750302635278472) (lf 1116994971498381370) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9002857884217955877012) (lf 9150620987438333214772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 6051198663690790535176) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 8781695102167609573408) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 4630814725) (lf 3506485) (lf 1044942878038360132) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 8456634379) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691405487) (lf 8412697187890150195264) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 7010429357724455305228) (lf 15101321375) (lf 15101321375))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 15637733513) (lf 9150593950447406153752) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 1026943867859796064) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 8560199054298754662412) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14295441557) (lf 918833285130780683) (lf 14295441557) (lf 14295441557)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769868) (lf 1103489671851704356) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 828759098794573850) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 1116998269764829248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 100617327796375) (lf 9150449851752004452406) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 7231799291609604079624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 936849888569327652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 3440961) (lf 8560172060188781084734) (lf 581639)) (node (lf 1351717) (lf 7822230218754297856024) (lf 1351717) (lf 1351717)) (node (lf 175926222913568) (lf 8412670172889455689804) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714698912) (lf 7010456379322219577356) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3288473613) (lf 837753102903230488) (lf 3288473613) (lf 3288473613)) (node (lf 1044936280432214152) (lf 8412526040109193527340) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5436399685) (lf 1117019159881777254) (lf 5436399685) (lf 5436399685)) (node (lf 7584161895) (lf 882806691967041556) (lf 7584161895) (lf 7584161895))) (node (node (lf 10268893331) (lf 98964502642699) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 7084387492795500675124) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 1103512762401538096) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 8781587012478017601562) (lf 2007221) (lf 2007221))) (node (node (lf 14832279693) (lf 981901273039798283) (lf 14832279693) (lf 14832279693)) (node (lf 12416639129) (lf 8412724203990356328502) (lf 12416639129) (lf 12416639129)) (node (lf 8120967253) (lf 7305649318299359805448) (lf 8120967253) (lf 8120967253)) (node (lf 3162383) (lf 8560145025396877279270) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 8781695107665167712298) (lf 548899)) (node (lf 12819112095) (lf 119856096477274) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559963) (lf 918836586081779770) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 7231979435594699227144) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1155085) (lf 3490139) (lf 8781650092559614853200) (lf 1155085)) (node (lf 99517413499013) (lf 7822284261949826400280) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933327044768) (lf 981901275455766612) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258149) (lf 7231889365801174908940) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 837764092583575563) (lf 1543675923) (lf 1543675923)) (node (lf 24741897609229) (lf 8486340038001930223660) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 925797) (lf 7305703369191469744150) (lf 925797) (lf 925797))) (node (node (lf 101715094462613) (lf 864793387331960843) (lf 101715094462613) (lf 101715094462613)) (node (lf 6863008549520194945170) (lf 8412697181293080428596) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159329751244) (lf 1103512766159634536) (lf 123159329751244) (lf 123159329751244)) (node (lf 1153058410315284712) (lf 1071957877122252832) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597603) (lf 3260715) (lf 8781695110963702595632) (lf 1597603)) (node (lf 12953329823) (lf 125353654616164) (lf 12953329823) (lf 12953329823)) (node (lf 12685058221) (lf 1116994970223247418) (lf 12685058221) (lf 12685058221)) (node (lf 1810637) (lf 8191291192222633558024) (lf 1810637) (lf 1810637))) (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (node (lf 15503646887) (lf 8412670144302153367576) (lf 15503646887) (lf 15503646887)) (node (lf 8338874188302428700867) (lf 8486511200076538052698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 1044936278015803404) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 29138736029715) (lf 94565516541959) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 1103490770423824406) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407076245678) (lf 7674566195271317061658) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10404224882845061103626) (lf 954868679756480519) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437260579116744491030) (lf 7527109351664846848054) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728659) (lf 7010429355525432049672) (lf 1728659) (lf 1728659)) (node (lf 1720444884026638398) (lf 6494019616045590200356) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 999907981276201030) (lf 13221568645)) (node (lf 2886000675) (lf 6862963498122637312024) (lf 2886000675) (lf 2886000675)) (node (lf 105015911309487) (lf 9150593972437638709312) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 7674512144379207122956) (lf 1843297) (lf 1843297))) (node (node (lf 1433739) (lf 3383707) (lf 1433739) (lf 1433739)) (node (lf 12416491657) (lf 9150611964845915668504) (lf 12416491657) (lf 12416491657)) (node (lf 954875284410613892) (lf 9150621011627589025888) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941351) (lf 8781695091172493295628) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14295408773) (lf 981883680853491723) (lf 14295408773) (lf 14295408773)) (node (lf 16040452263) (lf 1008900882987483180) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 1103478676869480486) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 882806692369694746) (lf 2007251) (lf 2007251))) (node (node (lf 14832378011) (lf 954875276826345483) (lf 14832378011) (lf 14832378011)) (node (lf 9076653869361651925158) (lf 8412634131997808754742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161600663) (lf 828747002958528520) (lf 14161600663) (lf 14161600663)) (node (lf 3383707) (lf 7674737337554715590692) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3227975) (lf 8191291221909447508030) (lf 1630343)) (node (lf 55528894275589) (lf 9150395792063801491480) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691389105) (lf 981896876469731404) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214430625952) (lf 8781343810401557757964) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 5435957257) (lf 981868287690473479) (lf 5435957257) (lf 5435957257)) (node (lf 10994520702001000833034) (lf 6863008545114027376684) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 663623) (lf 1103464381204840456) (lf 663623) (lf 663623)) (node (lf 8121032805) (lf 7674737328758622568468) (lf 8121032805) (lf 8121032805))) (node (node (lf 12282159251) (lf 918834384642424843) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766673) (lf 8486340042399976734772) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 134703731900490) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7305658338692754096160) (lf 8121147447) (lf 8121147447))) (node (node (lf 990895282853200012) (lf 1008922874092453972) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115288703129) (lf 9150611981338590085174) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120868889) (lf 7674593206973476683784) (lf 8120868889) (lf 8120868889)) (node (lf 3293455) (lf 8560181054193896308774) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 909828291610361904) (lf 1204357)) (node (lf 14966579355) (lf 1026943867054456843) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221098) (lf 954865383100809274) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 7305793433487435923464) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 9887797121270128132100) (lf 3318163) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8412526040113556504708) (lf 864774698855563288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 1008922873220038740) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 8560054939110678544396) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5570224147) (lf 918828891312324652) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292645) (lf 7527136367765052981292) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813212455107) (lf 1103490769752735756) (lf 113813212455107) (lf 113813212455107)) (node (lf 827437) (lf 936849887629803542) (lf 827437) (lf 827437))) (node (node (lf 88520954912905) (lf 954865384912748602) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856916) (lf 1008905280094470196) (lf 169328347856916) (lf 169328347856916)) (node (lf 123159329751184) (lf 6051162634893771505672) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058410180968632) (lf 8191210140623480274976) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 936853188446388286) (lf 1409359877)) (node (lf 123708011454623) (lf 126451354222603) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244535) (lf 9150503900445091135552) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 5534689831825006821388) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 647179) (lf 3424627) (lf 647179) (lf 647179)) (node (lf 12416508069) (lf 954846692342661144) (lf 12416508069) (lf 12416508069)) (node (lf 6778626117) (lf 1026940569324912730) (lf 6778626117) (lf 6778626117)) (node (lf 108203214755541699262988326) (lf 8560145011103226118156) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10182981044251920580612) (lf 1116987273641295883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082885) (lf 1103472079396962336) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 6272640667264605274138) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671579283) (lf 981890277923356683) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503480342) (lf 8412553067204515938358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704933397) (lf 7674512142180183867400) (lf 5704933397) (lf 5704933397)) (node (lf 141303889002688) (lf 7453250307880231714852) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 1044946176573243466) (lf 11074183301)) (node (lf 12013838499) (lf 8043555118842196099096) (lf 12013838499) (lf 12013838499)) (node (lf 864796144299327646) (lf 9150611986836148224064) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510223393) (lf 6272568601973985820684) (lf 6510223393) (lf 6510223393))) (node (node (lf 1695879) (lf 3539327) (lf 1695879) (lf 1695879)) (node (lf 15637881009) (lf 1035911485635477528) (lf 15637881009) (lf 15637881009)) (node (lf 1026937276964839556) (lf 1035953266137808996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9076870068535266394278) (lf 7674539170375017906196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 1008905281906409524) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 1035922479812231212) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214727) (lf 1103509463195516966) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7453340374375221149722) (lf 2023603) (lf 2023603))) (node (node (lf 12684845197) (lf 1026932874555457612) (lf 12684845197) (lf 12684845197)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577519767) (lf 8559982879317617229832) (lf 16577519767) (lf 16577519767)) (node (lf 3260681) (lf 855785095410728998) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268778629) (lf 3195211) (lf 8560181070686570725444) (lf 10268778629)) (node (lf 11611185315) (lf 8043600154838469885976) (lf 11611185315) (lf 11611185315)) (node (lf 141300197744817) (lf 9150593979034708475980) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024067) (lf 6272631652368769122316) (lf 6913024067) (lf 6913024067))) (node (node (lf 9731940489) (lf 1008889885857349643) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 8043600165833586163756) (lf 102815948431523) (lf 102815948431523)) (node (lf 581641) (lf 1103478674856214536) (lf 581641) (lf 581641)) (node (lf 16712016103) (lf 6272586621870053474326) (lf 16712016103) (lf 16712016103))) (node (node (lf 18143619768341) (lf 981884780365135883) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 8265006135112823734324) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 134706147819630) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 8191120068630932701216) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 116557293158484) (lf 2214846491) (lf 2214846491)) (node (lf 12953526425) (lf 1116992771199991862) (lf 12953526425) (lf 12953526425)) (node (lf 991257) (lf 7231916385199915925512) (lf 991257) (lf 991257)) (node (lf 3227925) (lf 7453277332776530870314) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p36745 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195490cc5b30c45470e087859a892f1e8c3d58490891f125c3d2848e910721a4441480d919e20328d1c08701de0c6c0238098905b00648e1882c8f8703e404691a30cbe1f0c3f75217822e05fc0b152158122087c9035213842a039a908c0572171454e18d80ef22a50a9e03682a6819303f42ad80c88feb1fd406451a38aae468a907c119036d473e03691cea41b01b41da9174a4170444904c56f01cd481e08892058ae2039a3f1c7e30139480e1b880e6845f11a41175201811645da8ffc5330b3547f68e38232a3f7128428e5175a2ea03228aac33b22a947e60c88230a3ef04448f951f590ea21fe468887ea3e7024c1a380e68c8b1ebc32251f181ce023c0fb48018f8620028f7c3d108c947b603a834901cd47ae13d871706d147a61da9160a3cf0ed48bb51e5815a154a8f1c03d01391fe63fc80c888971ebc22551e180d206140b251df8fde0322469d157054d22f646988bd0ea147260c291c8a3b701a48ed51dda35221028edc04100f547660c280f3066a45828ebc069229d460e234836aa2c301a48c1889f105a0a9400a800722c1460e03487e11012460a8bad1750551473e08e82070116102c1da81b7239e47564028810a3a70974195487d90d221f23f1c7e301911fc63f880c8a2db102c064916d036d46ae8d5822ea3a346a43f351cf823a058a179c08b05e54736220846aa397236442fc8d310bd472603480f3040208bc0b191c7900a206241cc839113e1faa8e2c8c710dd1f463e88888a387227c3e651c18ee61e328dfc8d91127234c44948c79192231a3fbc7f70191222e469888aa37b05fc1cf50f787020e7a418c83121ee0d9242ec46b0faf1f5c42e51bb857a0f5a8dcc381073946de10e8464a36b0e0c224840e91ab235c46a9142a36715cc07351b18afe19528d7c07304420f140bd51a1870246828b5c2f5019245ac41951ad919e20c2414c8c1105146ae40c91a991821f728cbc06d232d469e0c2822ea2ef01ac064917702d5469641e836aa34703f406451a1873a4484207519f91ae21728cec0e308c9466e89f878ca33320cc41f8368a1d7014c8755197807e01ea8a0d1410f191f9646887e4a2a345441b45187811601b412b918705ea4656413919391a220ca8bad175105146460369186a31f07fc064809b0fc71fbc46787e2a31b03bc18d8368a317014402981f88fa303243e887f88fe71fcc0644877918221da8c4c82d113e21ea8c3c257054d461625084e4a30701ec0028162a30302641b2917f8fca20fe468883ea2fb02548bdc56d01cd45e68bb80c8908b21140644805918220128bbc80522eb23043f948458fea439c0b147cf8f9e21128b2c8cf100145760359164a29f01ec064914f0fb120968ae8824a2e7081c0b15171919e2092407c8d1101d45be064916d901e45ae46887f0a2d311f423047c38f86459e40a8230a2cb04743e4c0c90fe61f244028164a2c704840bd4807900e22cc415516182c601ec8afc80122bb233c3ec515b902e1ff646887fca2b31f3c4165157905a03243e787f6839f02440e7515584ae0a920e7c129039d454e1b29151819220f48a7c8cf0fdd45360688464a2970a4c87f50a58122073a22fc7732149117622f80e108b9216e07184608fab1f5442d5121a24221728a4c76d0f35099e13282670ecd442e21a86372215451e0b983daa28b028c2a951438ee61ed288ad11510b945061cf913f918a21264698848a2771dbc89d47d3918e1f4c437846aa27b0d6c235513b870a0eb289cc135073d44de3c187690f760fb43cd5135a1be00e23ebc7d710d544b63b485ab225944ce2d28606a2631dec3da512f845611b2896c1590b9544ae23683bb225321ac429c8d710a5449e120814f03e944963b685ab0c6a053c2e5484b909611b43e9886ea2472354890c8d7108d447e1bf839ea23b18a43d648bf917e1d42446c8c91119446e0989119825e1d9a88bc8971146218a448c8d71121445646b88c2a2271f4c42b83baa2231d4444a88c9117d443e464884aa21b18dc051824903ed442e12380a303ed442621a87ac8b430d4418645978b2e034c2d046a58ed61a92883c77b088a0ee2882c01f006a135a881c25f04ba1092880c5db0ba604ca2f4c4ad0bd143fe3b783f508620eaa87ed0ef1c7213f471650fb86d243e641290f7919e20f287ac42d084943ce06780d30ca943c621987aca1df143c27b8e30a1db01dc3c284eca1d701c4083819f010543a643c90e79166201a872c4ed0d821b2c3b350e388560e1c1d550e181b2037c01c50df84be09843b350dd8f021e5a86dc57f01cd4366317854ea1af1d6c3b085e48f3f1eec3cf50d58efe1e72869c5570b2143463178552a19f1994866c5710b3d432e086837aa1930d3439b45e9812a15d429845e38bd21d742f146698cd619a43d650c78cc619843d650c58bca178c3c290c2a16f025425390b6a18715bc860c077094a13b285fc56f0b3d42f610c86650ae2195285dc0710ade13b285cc0710216020a85bc53f0ada14c285ac5b50b6e1d943ab83ab05130a741448038a16718dc858c43b0f5942be31b87aca15b098c18648a591a62292855c7650eba0fbc15b83daa1531b6484d50a7824e04c40fa50a58f1a1ecc46190a391ae2352850c5af0b6200e284fc74b073942761c1843f0819426e131834f057542662c5858f18fd) (ReplayFast.packedGroup 6 0x10f42208965138e0f8421c87bd2603092c24952ff887a108297bd2f70bde27ea97ec6290a52187297dc62b25e94be63c481730bc94bde0a785fd12054bd60e4861ea5e71a1c01c52f18c6a1722304c63b0c114bbe1a88460a5db1a0c05687a506061c4c1968e690a4e0a6c14381c500714bae0ab85cea5d31a1c3428038a5cf1dac3d652e5885a1eb2971d1c508d94b86124823901cd4b7e0ac83aea5bb053c2e552db8e3214a44f052d9887a11b296bc9e10e3228fa96ac7550e194b4e181870ea5a328c438b8a3ea59f1c6c51f52cd8d061a9a965c303083d4b261c08412a58f05642e544158706112420a52c58b4a182a8dbc351083646da961c06d10f621dc8ac87f300220a9a960c08d0ac6228a8f8c08f0202039a885c637221610d48f852058c52188a874c219021e4812464c06b119243a40b552bf8d121c3295ec63103f540a627f850b205119d676886b91d85194632885b30c3919be33a87a30cdd49d604c927504614aee0cb817aa2c711a41019162a57308341da8162a56f16cc31286470c394666188825523314ad610b824ea43f1a4490f52b38d9e1b543b352b18c6a1eb2957c34b06f54ab625884af0ecd45b6045833d22d94aae21c83aaa5530ed408b9155100e058a242c48d090a1eb2953c56f09d94a960ae863503ed4a8e2d585c8a5431694302529f84a6476c41282a4a53b1d6c3cc529b870a0eaa94cd1d101354a5e111817aa52b0d341bd529388ee116a948c6830d494a1e2308463085e4a1a909c07324254a3e299809aa51b03ac01e807aa51718cc3d6528988160cf440691ad2512005417c5289881608240db5287871a1092942c43b06594a0e22880e6a5030d2c1129206a4ff089486d518184aa0bd48c0827aa4fb1cdc93dc6890e2549e6434882ea44308840399220a4ef08c404d92758fca205a939d18709b549c62bf922ca4df0f4c1e68766a4db0cd4359873f0e59436e1ac90daa4d71a0c38952698ffe1f9a933c6890dc1499640382a8a3bf0c5c8ef5263900a0592930c0f9008a20e292fc3810819497629e809aa4b70ecc22d52598c66172a41cc3131071495e1ce884910da11aa92ac65f0461494e0b290e70f9549462b78598a49f04041ee524d81a2033c230524b88f61eb2924c4a509ad491e01b84d8a48b1f7c40d8230a38f196c11891c702c9490e19a86b30e7e43ee87d82a6a48305948b287faa47f170409f51679146459a91ec225230948ee0b291d5037148e6442872ea46f1c4c3418691053d48d630081b8a467437c14f52318afa4302917c76f0ed2101a916c3590e6d48ae1109229824205ea531c71714c5489e0228098a3330ccc8cc82f4a44b0d6423052178d46136a905c40908ce116a8fdd1a900f5478e0828549015d478625284daa3bf011c12a8839813220e417a51d981160c4412a8830a31f21c42365187895612a43b3518586b2118a8c1c853108d46064108834a1fb03bc023831b21f945d60878598a2a703bc19a804704a60c6c15288270fca02621eec6690b3d0f561ea875f07b9032607e80c890630ccc41850fd810e4602877c08722a51f8e04387e291a701b446950e580da45d286ec0ed231d235e03b90e491a30cdc8c148cf811a47ea322c5690c8923262b0918491831b9487e48bf8402485a45dc077241522e610091e0916f08048ec48b5810e478a459c33b230d22be28890ee80f701a403d41b7811206da152c06d05490276043809c813f021c04f42f581160bd20dcc089037106f604481bc8133021c04c4519811a1462272c06f09c90aae03682aa855301b4154416b80d605aa0b2c06b02c9059e035816682d301ac0b4416380d6058a28dc08d0a35026e043809a85f3022c17c451d811a147217bc08b05ed06ee04481ba915b1da486e48ab919222fa454c8c91155215e46488568f8f23043e34821918220823ffc8c10ffd228e46791de8f83233c3e04873919e22ba438c87310e12196439886490a321cc428456b914615aa44bc8a3112d223e451888e914f22e445648a19172229a3a8c8d70ea1227e46b88a890d321a445b489d90d22282444c8691111221644f88b49047227c411481f9166227240dc8b310351f1646887c48f9b234440f475191761d422b5c8850ad500663e680188f971f2c00c47c78f8e00623e2c7c500311f063e08018a2c703cc0349162a2ab01b48aa5173823a01ac8b951278c6a449a907c1ff241d44b631a912ca2931e048a445a18126168286ac76921a91e7e3b4879ea447042c85f50cf821e433a298c0950a6102be04780ae8d4f1dac35343af8ede0eba854c07521510aee03a82ba861b024c18650ad812642b23cbc7690f2d172e3b685ca89db01dc276417b80e605ea041c07101051ab63b586ac8d531dac35446ab8ed61aaa2e8c76d0ba117363b685cc8b931db42e445cf8eda173a1d6c76f07590ec63b783b087571dbc1d547998ed21e623cec7690f391e6e3b4879aa1c71dbc871509b80ea426a910c359236520c641882f4a35701cc10a819b02f5458e8d5807a83270854039819322c5483e044920ea43f1a3c01c521d8a92166a8cbc7bf0f591f763ee88c110820d9438d836a910f0c5441941f381ea465a0f8c1f30f5607c241fc48b0f5920ce19b80f908d20d923f7c83f10650326064855b0cba1fbc4678815110e08cc1b18590a437)) (q (ReplayFast.packedGroup 6 0x49ac38f8a3692cb0eec4b2878c92fb49ac4ef497986e60caa4b9c28b065925b688988da92cb1f54466495f8ede25924aac09501261c7c4aa4951899a0a7a4a5c59f0a9d244631d8606911f02540489218909f252c01680d502f6057c047809112da213c4a8888f0f461e944884951909e00b406a817b224a252c0af80d901ae009404a808f0126024421e845b086a090c885899303e204d40a6895112f21c744aad26b131125464a889550bde257a4a8c77707060e7c8c183ba911f223c21a8243092524460fb819303f1223e892808f0122244421c814d132607c4114897d111e2662488c095224a023c049891108760cac196899306b609bc4b989991d5a40f46b887ad08d618dc43688490a7646e44a8497d92fa17bc4c24999937a17bc4e14993811e0244318824503ed24468928993122217cc4de49118eee0e0c0478093012210fc44790051d5a0eec114885510ae07c4424886f026a11ac1cf83131221264e89285f312f925ce4b985ef137a10fc4be4973938610fc4c2488f8eee0e0c21f912a909f00b406a817b12da252c06b884f0f4a10ec21a843908b6223a4b6c08f0122066c0cb81f0911f0254047801d01264df44c989d1128210fc8028ead062e48dc7e4484f805a03540bd894b01ae02540478091109e090c0c991ab08b607e43d1863726fa27ac4c989d1087e3ab429d903c909f00b406a817b224a023c04881f103ee04d40a681970f4618dc315937d13d62864502896d0b4a025404990f7109e223c2e184c524d628ea4a5c02d01aa05ec047809126fe065c0c9894b135e4df43d187a503ed252e01680d502f64dfc0c99125133e023c048894b03ee18c42f789a4929700b406a817b26fe05344a589730eee0dfc09a815f086a0e7c4cc884710a626cc1dd537f805a03540bd9125133e023c04881f1235609144d293810f4a4dfa9c0c08f012207e43d1937f8bde26bc9bec7810f354dee45588daa6f31eac24c53778f021eec3cd49b3888a26ca9bac05d015d4dce0b985ab0b924dc62f285e70af643029b7c7a126db09a41358766a6d710ec98951f58abe128427291f50a394da603682530f814d9e2b184a10d7213929b2c08d0ac2228a6cec0ef01f236729b1c05926b9190e32c8642a6bb040c19080aea6b71de43d95359821a4cc610b80e6a06f0434798c21901cd3bf62b7859a9daf0d1c18f8e3d84ba0c32676c0550105338e9ac935b26ba085c22e8407266210e421e822908c6035c06e835506960d4421281d103a607141d791ab05ae0a44140828b052600e477e8e3d1dae338c67686f70df2337a676d1c1119a21c4676871708da318a676c46d18b5338e671871719d93b5e3ba86f11dae3cc43c688cd10e21c5c2368c609e632d9438f8ce69daf1dd43c6845f119a1c944388ed708da317276bc71f08da2ca271ecf3126c640dc76b8e3ca6c733c438d8b66a06f1c9467290178e3e2d8a798cce10e3e2d8277ec7850d161b7a76bc6ef0dd6339271ed0371dfa3b5c7988e3d202e0c4c0c08a6891ab235446153618b6a17642588766a6a701cc9a952f58b664bd29afc631258f16ac963535d842e46129add359080e4cc410b843908ba0b641d781d113f610929acc217049e18c43b487b908ba4d5e21787aca6ab062471f535380ee178a1dfc10f0202395a1dbc3b70e960efa9a8c74123314d3e01e853701354d3602f815ca6971b6415d53498f721eb29a3d1fb0fcd4d1694c807aa6871f9404d528f81d600f4332928f0b3148fe026923ea683024c1a880e6a67f03d403d533d822e0474720533b8696118a99cc12f21494cde3e287daa66b085c23147c980d61f220dbc207036e47540b2533380c600e2998c38708b94cbe34587870ecd1fbe19983650fde0bca996c33304aa0c4417a532b8e820daa967c575259d45e6100917902d14ca61c2843907594c9e10e841b06a2116a992c41b0b414c8e08180aea643443c437531f8926079c3d6531d889a0e3420f531b8c6e02b40fd53198696119298bc499250219da986c14d07594b5e14583aaa5a31eec3d64a438c5a1722511c5b30c3d27ee1a88462926b15fc39b488d820a167226fc88d148624d43dc8a2309be17b44fd52cf895a13b226fc9350f46137c9514935926a4c3431a89fa926b4b3c49a843b111a290c3b487ac89bf4b5c26f89fb099a4b4298ac0ad065d137e9678935262a4c344468a430ed21ee485844d589aa008c26f53158bda288a989c105015d4c4602e8545094e135a987c7630d554c362f6863114454c2e31385ad0b9528fe29492b694630e1c212488d947e223438b8a30a61316b42e753078882104297bc299075d4bb626685ce911b22342fc8a22a5b71e242f54a458f120f62508c5ab0b99278621882930761223644692d693530dfc22283ba931716ac2e5488d911a18bc2f989fb099a17424b2c4310f59240e26686aa911b04d497b8a2325b628444818965111a26a44c588e590c2443c87b488d8c6223940428089010e022c217888d13f61db43d68a3f0e321c6c38b89e1126a4bb4518488d948a1dcc044808d258a169444a910f118e22341d0878d0b8609bc372869709721ab451853058f1205cc1ec490382b205344fd85f712054c0e18190f4a5b716cc97b8a230c4a191c30e92db147d271e341870c93172914044808b082646d420883811316) (q (ReplayFast.packedGroup 6 0x3bda6d7c07100ee33d46dd8ef9272a142c77a86650056006c4aa864709ae36bc2a481f099eb13fc67a4daf81be036c0668027214a10bc90e92bc9b5b1bf426d4dab81be03342cd4cf580e236d46e08dab27721e043dc879709ee13c46d88dbf19ea36e26d5c77100e237046d58dad272a4f9a6d6c07300e24fa40d44dab80e236d427b84fd09e236fc6e18db91b6233d447e85ff145533d60388cf500ce00ac00d864712aa4fa433190b7242e135c6d68dbd1b5e14cc2a493cb011a157c6cc90dd1b5536c603880751b620cd416f8db2a7d319949f3c4f71b7d1dc606f80cd00e2195c0d0877127ce167c6df53e78cae4ee42fc85ed0bf6280c0a78906a7c313cc7114951887625429d1c6810d4d437602390dc94a31d843ad85e69483009c00d815d13231dbc9d1496b868247a23b8d3e127724f9c2fc85ed0bf62904501890702a64eec4b58a510ee21e244c8911f108e428c3d8872514914f9e9dc85f90bda280c9f2c78527754f8e42483a0a7c3068406f80cd00ee13fc2cf8ef6a7bf18cc4c553dd9c86080471f53db8a2a4f6627f9058a7af13d482552178056006c90b41a180ee01c427b81a10a22382a0d0c51103413b8603b80731e0a060477052ed8c664bb29eac7730f614f4e294870c93cf0ed41a09178834313dc2c493b900ee01c42fc85ed0bf6197c4f38a03120e379431981a113154f461299392a79f11048a153cd840e45729e5c0db004e48ec85253c981ba036c2388462a78f21241ce5269813649a409f53c5a786382a9d3c42f274d4f0e27d8507208d4f063c183ed1331495e1bf9256a77f1e049dd53bd80ee01d403884f70a2237d29dbc0df01b601dc03993b70ca94eee03b80730b56179a9dcd35301be036c03b80730caa1e049dbc5b30bcd4ece9d9807300e24ed60c38dcaa76701c46f053b18556201c0b553af886a093a9d6c44522624eae23593a990e2237a98dc43b26354e9e31581c903e94e961ad82e8a74710e485753a1885212529cfc62b0f594e760c28f8ca61f0a6498783aaa73701dc03a93998d021b829cbc70109b54e5606f80cd0b3d4e4e19a88d2a7230e342168420a71f18ac0fd538d84a64e2e1a182a6a7134bc40ae538780a203fc0415385a1c213b29c1c57d09d94e063448714a6ff1ccc34486dca3df0d548f7531d8a8a4b062538530a54b04640dc527b867203bc3f946178c2e429291dc42f215d469630181bc889708441a2844aa25701ac10787f6a22716d425a8766a217033406584a700c200e2878c6190bd1401619d82aaa007018426c5001841a05aa290c6290a4219427ffc207023a05fc91d4ffd90d21cb27fdc4d300be1aaa7ecc10f0ce13f1621d81f7257a048c8524fc388524c727e0c4290f593ef62d58fbb8f121d9a7dbc6f323813ec63de90f09e8716bc26c4f3b8f060fc43cd4f398f12179278ac3e526513c3610b93409d4307dc0fa8059015d3a6629485509d231a0c17e870e9d0f1e242f04e6b8f46148c2a74e5f8c7618126fdc43b015a0caa516c0a30a9d2866222846c940b0254049927a93d71c9482249d18efe26663dd8798930b26142234989811e024c14c832c930b023c049837305160ca2450c28b0761111e4508447131225024bec4310755111e223937692970254048862b0c4124ce06c80cb012a023c4a5492f849a1262477c095012649ac0478031003a23ba493c6370a9d247e390897c9143261445048eb812a024c93548a19142249c4d285ef125d228645088eb134a17f44974909909243da450c8a1011e024421a814f03f12286319883f9142247a223c4011212111c4cc83ff107e18d449988ea907f0ffc475883f126717dc493483f87ea0ffc3b68435107e277a477c4db0aa1228604a80930e3a49ac499484d91422132223c4011212111c47749a5886a023c0488a0491df0ffc1fa88ee92ab18b44c548ef91de10d44ef824b0bfa2692223c4011212213c047809301220ffc1fa843513be121c23c89d112aa3ce41ff83f5086a277c243847913a2035c04a808f010a024c01789eb1432111c516831b1cbe0ed47434a2d9e2a0ed47ec4447859a0aec16584469433023c0498ffb06363a52223c6af0412111c2248a2d1d36397c7488e9f1b4201ac28080f51d321b64750873f143128b6357831b1e2a37ec8008fff00d603ac2808ffd0db2400c37c8a198ac61cc444287f693d70ffc1fa843513be121c23c89d108ce035c04a808f012600bc50c8fbb13d63c3473f8fbf1f6e082422382cd05760b2c03580ef1f8237ac2808fbd0db23f0c39f92c1234928661878095003a024c0178f3a93a30c3c04a808f003a024c01789d1081639ac79d8a1893a30c3c04a801d012600bc51689d11e7749ac14f4f399cd23bfc7a18f47076a0c6c79f82bf1e713a96224845e9cd70c5c1888ea4946f231442491b8945b023c0488317062239aa50cce8106263f12502c631049607da4bec09501261c7c4be49eb9f763c341da8fb0937b025404886271379242621a808f005a007404883ff07ea24244ef848b049628b44f581f902ba1db43d649eb8c6a17c450249df811e00b400e8091254a07c24e8c08f012602447338f3906263cea4e1c08f01260caa4dec5ad0c4526ce21a89af811e024c1964973886e25ca4cfc40526f92666219808f012625e24c4c71b1499261604a80930e36) (ReplayFast.packedGroup 6 0x6a44c588f4924704d4501807100ee01cc6e88183022e081c0b288030ffa02646d38135027e01340258e1f1bde248c0d488f5137318d44c5492380e201dc683802b003607ac0f487ad09160b44700898b1372135c0568922813301c403b80731ba2045c04c8ddb040e490477c4099808a01c403b80731ba2045c03a8df501b6009c852813f0ff61ffc8b287e72572059470c80b5083602646f68dfc940701dc039930b0bc6191c9dc89f393e617e45014ef9808a04fa77bc13f1d1b1ffc40848bf80e201dc0398dd10402045c03a8df501ba036c03382311032205c402880f117e4ae41d98e1908e2116c2048417241e376a6ffc04501da49a26fcc7610b9d37de35a833501f24b0c2728013002e4e4a6f6c3131b830c5c70082d11bdd36fe27c93e09b7b0ed445b4db9863602726cfc6810d491f46320889d101516463e885909b3b094c15246bb8e4a1aea6c6c725088a4d6a67ac7650ebe17aa524ca2f1c16142c8234a2f89fe13c470449ff81ea0cd445187c90fb2001403d49e789fa142470f415382a6274e31c9352923301dc48c89cf89fe144482a495d80ee01c427f88c109ee38e24a8c50b0a2a41fa478c50b1b050e9e1ad807700e20b7c45783a711e238b21d3c4fd09fe38e20a9c3a709fe054a4a1c04101e623860c282010905161e12b88d28907491403d415399ea054c1d3858700ee120c285851120f6362c4a1895c8a8f0cec8c8448382a633d41d385470cca161c03b807300e2142c24193db208e06bc4a88dbf1b551986392905a89070e9c28a815319ea151c33286610b0e01dc4708fa91b1e120c3d689cf279241d24e7c07300ee3cb4100818501e601d44b58ff6890701cc03b8f2d1b1e01d47fb80dd019a0ecc45b902f0f5a120c7eb493d8f124dca470c3a70a16054c67a85470cca19842c3807711c23e8449e82df205124f603b80731e4e360c03a8ff1116e0ecc1da906b127a11c43d6493d80ee360c06e80db26ae116a470c0cd01be166c299815319ea0e9c2a386650cc2161c6dd82d90a921eb44708435087624f46df8950927b00ac00d814f09b6273c49184050be624f24e7c9b90be61c044e749b993720d8c4ff49cf94920d8c4e749c981ea01dc03a8fb51d1a010418d93471169242e178909c91c301dc03982df1e2e3e047538fc7031203cc01e929923b5151e2c380771b1a142c288907d211a151c6dc458780ee161c27f88e111e2198c816851505be4242478c0771b5e0b7c288902a8b0f13fc03b807511c2161c7fa86631b65238682b85110cc641522c3c33511c203d428a81890a22161c10691e88b0f1ee43de80dd01b601dc2c3846311e223541f7890691e30fbc48548e180ee01cc79585110cc63ca22c3d0710cc641ca1d3c15319ea01dc039807126a60e9c460891913a636cc7168dd11c62140c70f82d91bde094c4f387bd0f72199c16f8de51c02061c07d88f1145e11a44708587139128be038807701ba036c70c83ef08c5279e03880771286341c4ae48e1866a080403383b508d20a94470915693a7246403b807111824d4c06e80db00ea01cc27b84f11bee374c71c8e23145e1ef43dc866705be379c701818711e2274c4f38d9d139d274e06e80db00e2274c6cec46907de118c70d49e781f2019c3b991c11186428c3d887b50ace11a447089e691e323c4485890708d2235646a91c0945f250c0388d0b12bb28bc33b49518056006c4ae49438056006c2e3862f09ad246603b80711227382c27b8e0e874f054c9a9807700ea01cc03886630cca0e9c7058df1035e4ecc27e937d1216241c3b991c10be6230c47a90a327ca1ec435c8900874f037c06683a70b351dc671884f11c4d0e9e3b88cf502a64d4c1d38d9d12a21994331866100ee01cc03889131ba237946f78e1f030e013c28487ad00e201dc71882df1c0203e40398dd1040207b42178da71b3e49d2489c66500e601c427884fd1b9e378c6f68e27030e0b7c6ff90c7087601c4489831b03da3692489c07111ce0ffc1f793c91286246448984451c2d367603b80711a0e13c4682495180ee01c416c89511a1e290627e8d0692a30b641d4801b0052431c21d9291053d0e9e0a98cf526a61994331853f0a9236ec6de90c7074e3bdc77c82d11b82254406e80290876076c217830d1b39254600d802912a229026cec0711b3a037406d817d07de116c6fc8fa29df3054c9a98dbb1b7a3bdc86380dd019a3be46e08fd788760dea7d1c07700ea01cc0388dd11bea376c6fe91cf1c31370603b80711b813be66de807500e24e926fcc07500e601c427e8dd51bf237a471a8ddf066a0804046855f22b93bde21a90c69b83381427e8e009b3f03740388029061e0c346e08d9f062236826decdbb02a64d4c863842f1b793bd63bb8deba336447a6decdbb02a64d4c29f8dbd218d3706189831b1bd536f66de8dbf899a4f949df87029b7b0374015801b0052136c21d830d24d536ee015801b0eda1dac26d45478056006c2a385c709ad36e63388a2f83ca1eb2510c1c9071a10824c0cfa109f63e8a4aeca4109ad054e4ae8771277228ac9f28a210de2054a4aec771277228ac2f989f282a71dc49dc8a2b19ea17fc47e8153277625745178789238226046dac8c51092447a6d9c07700ea4ef47f94db18a223f5a6d7c5110a2a423a67accf500ee01c46dd8daf0a22)))) (q (q (ReplayFast.packedGroup 6 0x100c9bb4de3869e42b26edc05b053d374e6e389a69b9f07243104dcb8392372630f87650849371e044808b259137162bf8dc186a6039a6ddc6ed0f1936ce37d87969b630e341eb4daf8856107a6d5c82500f5338e23c8ce29b4f0e1c21584209b4b0c444194d9b8afe34de11286549457095c8024a038c5a172a377c6f50dde1be467049f389f6121a460c9f3118122be4f988af1c7127ce27f8dae8c2f04c430b49d380e203fc86d49c9900e05a24aec25306820a9248cc5ad0c3d241e3468038920311942318429084923f6363938291eb04c430d90a491e315dc30c865491cf04a48d748e3886e4c3a470c68f0a4e1c32454c03f267d198e01184a722260e149c443c182420f0495d44bb8442118a0f9c25b057506f6181832682a71c943d988db10ae22a41dc874d0d7902668ea81bc80e7015c04140678d724e2a00dc15300ce026400d84ff00e601c427b84f109fa374c6e78dd503e60b7c6cd8dc9272a4d4c039807119ee04d433290c70352371416c818d1b8e0c6c21d88e6890718dc0fd44178fce208413d43dd8c66173a06fc04524ed037610080f90f9102761d993268037019c27f806702a604d403884f709e2027471180dd01be036c03b80730056006c2f183dd09ae4c2c32a40dd80ce13c427b8071013a388c4ae8153030604d420b80dd0056006c4aa939681bb01c409a807301ba241a20bc07102a6060c09a80730be6255447a80dd848a06a204ec15300ce04d406e809d01be03342cc83dda7be4ee44f985ed0be628aa06ec18309e2045c09a807700e601c40d485e30906198c4aa8647082e378c10081651006202c40287e510fa20641ee80dc882f00ac00d8dbb03e6105c9e584d6890723f49dc85f9120d105e09a81f081bb13c406f80dd00ea01c46f9841712021ae439b8e28882f037c06680710d5e13942cd8009094214cc04f8e210a8236921eec0b909c624049f288f50bda08c204cc1530132060c033807300e213fc6e54099923201c40338a2f01be03342cf83dd0a66054c038809903e6368c02280731b96045c04e8de10402027c93187e687bb054c09a80df019a00ac00d83a78b32255426b41f381be033490e41a1841e059204cc4ff00cf026403b80670342273c9ca809d8cca4d4a033c1a10132054c06f80cd00ee0e9c1ee8067031e1444815859b00ee120c75380eb007e14cc04e87db00f50276075803f2685019e1ee8dbb0342054c04c803f00ee00ac00d809d0302045c0338417090636cc0f987db0ffa1f3416c8db104a6238426d8693063a09ea20bc07701be033400d84171b5e16649b5866880cf02740c080f5026a037c066807700ea019c4718daf11e2272428a8ff721160cd40f987d90fb61f9494784bb21212726015801b130314fc85b8923a616135a478c5151d91238e04e818101ea00fc03b88e31b6607cc3ed87e50f9a0b646d888f10a223b12478c2530056006c04d831b0a6609ec34984d891c7037c066859b0a7e14cc0c080f5007e01ec3ec87db0fca0b644e483350136433c03b80671d8e3b0c25dc20f26c9027607a803f00ee01cc288818f0a2a3ca403d8f2d0fb61f942418e611b5614cc04e831b05b23c3a241cdbb01be006c927854926d50f760d0809902a601dc24183a700ee40a4478807701be033403a8073031e142c7938ff1022e07cc3ec91650b3e01dc0398f270cd219940ea907d1ec6082c0b243a787ba0b7c1d34487890e141c286908e890f41ec289907e89071444285907a87bb0b7c03b8daf07ba10ec24143dd81be03341ee4483890e0374066837a882f36bc2a48950874f01dc6dd8d8f0a1a360a0d0c09900ee06847c683a71f02145416f8fa8874f054c03b81a11f1a026403b80731e0a045c09a8ee100ea3ddc0f987d922ca4ae47cc87db0f9a1ff43f280f5007e04fc2de83a71f4e105c7d0850d097a12ec7d4809b1cf20b647b99369011a238c2a08fa4882f01dc015801b09ae14cc2a4809b1cf10e9e03a80771eee03d406e802b003600a42c185070a2626047d4921709ae136c7b985330d26094c04d827b1cf20c3c188854b1efa0c34992842f03e9068604c807700e6105c1d381a10402144479441a18132054c0c5807700ea01cc0d08ff31e5240ac08b81f30fb2459445c41a18132054c0c580f3007e068424148e18b7a04fa1d3c09901e6054c01f807700e60e9c0d0892311c23c72491c3a703420264289815301e600fc47089228343195c0d0492380ee01cc16f8f2c874f105c03b83a720a922fe314854e882f037406d807700e622fc10081ff04063c747808f23124611c420b8460924722fc100807300ee08147958d37218e4e5245fc0df019a167c04c8153031603cc01f88bf23f6206245fc6570132054c0c580f30461026603b807102a60264705409f81da026a04cc0990b7a00ac00d807700e2170470f84d70a6617cc2f680731ba2060c08b813501ba00a431b89231b4e011445f89d31bb607e4103842f0876059418688031bfa1f9404d809f01de370245fc07100ee369c09a8de503f603b445f49d380e201dc68381d50f5a274c03b80711c5e199c9dc8a2a924700ac00d84d700ea01dc0388df500e6374498885491c5638b404688af0aae0b7c700833501fa1f2410082071bca074c6ed409980e201dc0398dd1030604d450180991b4e248c6ed81e103a6) (ReplayFast.packedGroup 6 0x7243158dc908464edc93f53ef8c623ec2015c095087643d420f81c10392113c073802b0a624fbc23f8dfaa92710ec0508377065552462fa8ac8a91f17fc537548d8be617fc52e547b805a51eaa22c7850dbd4a5e2f392970bc1485e3b2921703925112a45c7730eee30025d6c6e90de62eb2a44c1c90c45521e11c81d113f5521606880cf08c551163b289bd288a188aa41c2af07b552061768ced05cd1bae3758ceaa8ff51841d5547d888a11aa8d2c42f234951ee00e815d280551e63238deea8ef2d8c13a8bb2a8eb0fc46f6547387f2124aa38d3a90f6551be31891a4a8db16542c980e6a8d718d42e54b858e3a2e12a34c71d1671519e3c28767120f1a2c4835465839210828a1c5a5118a230c44990a32286181aa31c7171929518614082910071517e1bf877b1155509e3c49426a8bb16d434593baa65f16d4997545b8c7624448df9130a8b30a441d7545781fa1d0419c9150a8ab1fd440f8640a8a702a4241545186fe04f41cf544f836607d24e8c40113a1513631a92a2a89710143ce54499be6448c995544787e61e6aa22c5252809510e8979441a6420e7aa1fc021006605720eec1dd0f5950f62f285e70af61952a1dc05902b9170e2d283af0d5604d42e15439821e093c071859ca86f0e1c8a543f787ee38a2354c2930d5150d62da8766a867055414e83aea8635074a17c05d03f150b61f8879c93f710944fd842086bb0d841ae87f4a8570d1c20f54299196229c35e542787de451aa12c3eb2609508e1bf83baa8430ffc0d8541f845611baa0ec1f503f20404057541b804200dc26b49118b4a2442a0cc3630fa5505e2fa8acea82b1dec3d954138bf2327a0a9c77b02a550461bf8777077143160c990c4a81f17e46204bb18eea2ec25c7cb8f174217b45ca4b8f8bf217cc5c74bdf8be62f7a567cacf0bda2af2012c091004a5022a06d405083d0c16014826d060a039a5fec7730eee1dd45fe51278c6a053c893937503f1502e10b81f4a813108421180932809501e0488093084541de06580d5049e277a7cfd40720ee197c7cf54078cb619647ce540587260e5401c54038122023c0fc54018d0e09b29ffc24f03ed4ff60fa81f90202093a9fdc551020a167a9fcc13f22b608c29fbc76b07261a1c3b353f58df61e729f3c63527cd4fce3c382b727e31a0437e86dea273168c3a79138a7574eac3d953ef8ed648ea9f6d15d088a4eaa89cd1390b9d274637f89d0a1ab1bfc86a53eb8e021e729f4c31d26554f9e0a785d0a7cb1e1c3468766a7c318cc05484cf0aa54f6e1c68ec4a797143c28484fd20f54f263b1841ea77f1a1c14186a6a77b0bfc19653bb8f0a1d9a9dcc6270b5a4bfe031805f0b9d450e8a181b325fd4ece3b4838d0f061d9a3e9c7d30f194e96231841ea4af111492b534786b64d1a8a2c63722894e5e03184daa61b0adc98653958f021d9a9c5c7530eaa1b729b9c78307da0f5a44fc89f11854b6611492d8a6d30dfc3be8750a5e71ab435384d125e54d6e21e913ca6b34cac18e846aa6af1e1c1ed53538b663a1a9a5c11701b94d2699083a0a68f08a4237479987e21e6295dc77525754cfe13a932b86fe0e726e5c62b085e372a987c429071a1134210530d8f0e36c297ac35b064d4bae137839ca5a316ec0e6861ea5771ba43c6518fa31e237a95cc28f064d4aa62538f98a5331dcc3bc8ce0a51f15b42cf527b8f0a1b8a93ac37305ce0ba41ff80829f8b10cc7e25269812a42842e485cb094e051c01c52618e7611aa92ec5f90bfe2b2a922c0e308c549063a487b4a42f18cc26792eaa3f705c42f151f986a247be10e8460a3cb06cc96451d5806a008c0ae51cf806642928e3c74f0c1546be21d80ad1ee546963b49348a32316d401c517984524c6a8b6c135263545763bd84450f6508d611a80e6a2af04d40d981f8a243448492f51158882470488a925ea27f43dc89f91c0896b12d425386a49f4f3e9c46d50dd8ec21d6c2f050dba2461eca856d08d07754246087859ea11b057c2f145c38972170a6cfc6fb1b3d3dce1b98f72a1171de439287b0a0fb1e042f050738efe1b72817c5a51cbd40b601c8395118316dc3b348af918222ba815c63b11a940a6990846ea00b1bdc46a4ff7a21e22527fac377065d3fce3b492d09fe303841274fd7a59244848dc4fc7888230c27e2c373065d3ef637e86a69f6b13447d4c29b0d553e9e46391c09f4b1c949ad4fa38426039a7d0c06b22f13e6614786aa9f0311048d04f7d851e1a9a7bbc373091d3dce147832e9ec70dd41974f2d889246d4795d1cb0f653c9e3188fc49e4703b493a4f17840a471a41cc0ef10713c56104916c9063022c41840df81da037a35dc7790d753c3e043927a9e0b03f49954f0181e647e2321c55b0c85232610788c89df308349544ee1866649824f9c58313e5274e04789d29d93046477c4db9808e36e26dfc5011b7d254627f89509d8f082c8d24e998c523a62762c76d1f793a9e107816a9cf303c492e4e6182223bf2717c34b26b106de08e81b691a303e44684e2b8abe233a322c2110c89373e3158dce91e3087c4784e2988724c3204fc045013d380631b91e491df18bc4774dfd844247ba6fac357269537ce22291309bdf18ac97a49e187ea278245ac0eb116936be1c38dae8c2f087c30b4989886e26226f6c7b926f937960a68f148807)) (q (ReplayFast.packedGroup 6 0x4a761fe82932b720eac3d2929d0d4d56e63b186a6ab6f0ad407355b588560eba345c68b09d21b82ad9c15926514dee9bd87b4ab6315dc29855af8eca1d7c2f255abab5629842f78a5cab5b2d0c5aa85f114d156ae2fe85f71679226e32081b9101e226aad4c7250dda3a92ad3d0a10b91569622a848eab3310c4acc4fbd8d063ef2ad1c52f0c3956862db85e6ab3f426c173559d87d6090c247559b87c244eaaccc3e12535565e03194f6911b150444655958f721e5a8c1c77b230525b63bd896d2261564e21784210eb248ea8bdd0e90ade17823e5c2130122043c8bd404f893e013c3e55169842e45a2ac8c6cd2181563e08c81ff037109ae186826b0e193c0632d82051e015636103816488eb120423a87acab171a0c387557faafe21b248cc6271231562621a95878eda4ac2ac2c68925a5560e8738164a08b411435c903aab0310bc210557f90be55f61c0840eaaf713d484355798c6617228a1c63b228537a60bf846c830306040bf8de8aaef1d8c3ad83daaaeb0e043a855739be21ae47055571870610fc1dc52cb885a4b2aab7d2d306064f22416c253105a25727b9c4331ee53c1619c8f04aadb05fcab654a1815a5282a5ac439296952263159488a5bb18d496e5433887250ca4e9c22513a506f621681bc9b7303bc6dc522781da489aa8cc6252a314aa631592a8a9ff10aca7f54478f061ee4a2346638966198a931c18324c5032610280c8908b01ac422531f886a4c7a6d9c77f1b6555b610094f4aad720ac3ef807b000e0a9a9e6c089279955a602a9134a05340a487b556786ee0dbc0735565887651baab1c05301054b5e21b92d6aac3018426b555f87160eb2aaec10f23654b8e971878ca8835104a76555b8c7644c27fac0a11fe9556602e806103e14ffe048808f27fd555e04780950aa1555604880950c45554e96792a70a9955460bb954f8bce30e42f2554da992535aaa5c3c70ecd55260b992f92a8f1d94522475d8eba1d7c09955458ebe50f2aa1c4cd0d49009621780910126035406b928700495486a028039028207142db9520aa8303fc057553f8d0a132c352552f8c5654baa9ec68705060abc1c7826caa770abc1365539901e1f6aa9bc6d70ecd54d621a824b257954ce31c867094f3110453c5531844a1182a97d49f0c46194410f80e6aa5b1e1c370552ba5de085c10e81f69fe303447f8552984264292a93c1fb03ee048c9a64c6b80c20572601cc0318d5549601c81c52811548e2da84b6aa4305bc099551f871a52ea06dc091214a036c01c54358f1250d2a71c14f048a19c40f886170b950a7614e94e2aa2b10e40fd81f7028a545286dc44121b646e2a8ec5fd18d9546e323951903aa19c2a8cc6471445545e26585af0b9d23063c288c0aa2b024401c55138122024c21255118f4a07ea8e7d1cf0619414681c904d0f5e41429ffc0cb01aa4ffaa7bc09529ed543e32a88f12a1b0894210550b85e24c1aa84c44508822bdaa83c441081d3eeea648fbaa553071c9544fbb8b663eeaa82d21b0c41540e1a3834d0e1d40661a3830c9f934064756831b1f91540603186a49cf3012473c54ff870e0eb2a7ec21b025205eaa7dc21d214953e61c383f6a9ef129c01c48678bf217cc60d472f8e5e21a443354f5822e0592a79c4b30a6137263418dc897bf17e45ef484b90960e72a71c43929c553c60e981d9036130e62bd84ec93531dec4d44c03987210fc60154efa14a07d2a76c44108d953ae1c28fbaa9d314942a65183a656460c4d454e78386187aa71c28929a6538a5e7c78729921d9a5e1cbc3179d53961a486dea9c705141d654e1822e08043e454df894a4e12a6ec4a529a5308662484411841536e1ed812d0ecd536627c85131c15535e3c488c0a9ab051401c54d387120e2c01c54c9871e5322a68d49f2149478e02e91e2a99f2d542f68b42a99b038c27654cb8b66527a6e4cdc90e1d53261c88038a94715c42cc49ff80da27fa607d4a327f92f3e6078449179d531e81f865f1f11505e0bd85e2959f505c56785fb1939531622087b523961042a61c159076153063c485b707221d9aa5fc635214200e40a385caa97b18e47d34cdd99ba504e2f99412844f05c411354bb8f12451aa5cc0ad124d52de0b983d4a96b05341d8540f8f121d941eb4f2b88823cac2084c57a81e31242f68c56a81f17cca074cdd996617b466e54b3848a19baa58c44108192a5621f8a94a95f301c2248bc6978711142208bc2a95b2f9c611909d18954b6e0bc92daa957110420691cb0f6d52a62c48c8ca94f215c46d4125824a049c3b3424181a6038c1274235848208d2a52c21708c1528e10c81f4a94318dc2a8549f8c561872a4ec3f307ad526e8dc8441224128de51b91c0a933048c0fb4dc98d061c4c2bc828f1b91525e2208fa4a92b02840fb53b7a5c2039c0508f26a55316ec30f4bb18f1a47045d84dc988761a9c19386fd219100ae21d868306061c3c01592a9039218ac6e4842306b2089494352a9a76e4aa29eac44528b54ede181843b015a0a3c1964fa79f4e4f529cdd1ad102900ae34183030e1e1c4c2bc80950ed6524c015875f27de4edc954876b27de0c0c34187130e1e15e4a49802b0ebe025421d80ad0c6e3ed46fd8527065a5014864939b0d46167c2a952a986061a0c389870f0af24aa42985283889e4a0a9dbd4930876) (q (ReplayFast.packedGroup 6 0x462455e8183031a063c9a593872a6a07e4adfc40729fa34d29a5c7690ede3404adf8cf8a313006437a85ff0eda1dac55b84e1957e19ec8e084e1157536ae38b8ca69b23092c3384d898e2e32a235dc3031f85138646190a31196229c3a987570d76422c27086390bc135de3b78d3d8e2e29d269cc717157520966528717195d0c166c3806314ed006637a882500fe006453b876d0ed6136c253830509361da469c870305b60b3c17086af1a9635646b28d751aee094c19a855f054e46242724d398dea209403f801914ee1db43b584db094e35f4182c17d05c60b740d282cb033a363c6c88d6d1a8a357c69d808d0abe0cd49a54019904a05f437a801905c606940ce8d871a8a34ec08b956d10061ff491f40198dea35f43b48825010201fc3b5870305b60b3c1708d4b00961abc03887a70eaa1d646b984f10a0635d46bc8d591aca13ac27492230b3601b41298335047a14ccaab82a7104e45643f28db91a3615046bb92b7011a127c00c8115022e046401c8d351a7a0c140e748a98a1614446c24825ac5a36ac69c817d0dea1dac3b4966b0a16361c38186cd0d8e0b6416f86af1ab636246a78d67271a2094454566bac5a36ac69c964eaccb094cb2fc335054d593eb2789509a731d4c3ab8d392cbe066c86785e4acc71f9404f565f8f521db43b584d50a92597a69cc5111a724cde27f8d8a9a731db43b584d52cca04d43d387a914ee0174031854f259e34e40fd40df840a037a69cc17d0dea066c28886af00d2364c69c8d531a421b3436382df022e021c0758d5d1b2a35ac03d825306864e3400493369b5758b4b32817d0dea598c3b587691afa35cc3818dab2cd313fc6ba4dab8d5e29dc36386cd00ba018c6bf8d591a36352c9c680eb1b55598e285962dacd2598c6808d050b8233ec3b587690dea343c38186af2cca1ea43b682cd05be33f467f806d066a094c15388270fca593c2818d0b2c5a33cc197831b1b7212fc59f562d8ade1e9c3d081050b3e166c2a08d09011a127c3e2811719ee066cb165663acd233ec3b587690dea343c38186af0eda13542998d01059a0b7c67e8cff066a094c15388270fca36e4679805d2cc559a637a96679a1e0b6468056658ed61db401d803f008a01346828cf32cc713548f085491a0e13dc6854c7d98fa31ec38c8cce98fb1c7438b8c7cacc3151426e565f826a1e9c0fd565d8cf64da2b2dcb930e2e2e42b2cc20d29e9595e3b5876d19361c5c64c5655821a0cba11ec7a70f4208f4b29c64f0ce159463d387a1047a0894338564fac9e360c6b984ff05c63412b27c4f10a1635d41718d06ac9b1ddc971564b83520b8c0d556498ede1da43b68b8f0ed6533c13a9647994a17b466856458be617e464c501780ae478253bc76b0eda478237ad6452c8629dc09a87a70ed61ea43d087690bda1bd46728cd1048a19c433b92bd0c9a04142cd85410a92528438d8b5a8deb04d43d387a90f421da437a8cd9048a19c433b92bd0c9a04142cd85410a92528480b56438ed61da43b69642ac8b1dac3b685f32c831bdc37c8ca294ef29dc2f9876b0eda17fc37b8ab694ef1dac3b4876d2c8229dcb21cca50dea32ba53bc13d14ed59063b587692c7f2b5c37a8ae094ef1da43b785f514ed58f61f483d6ac6f1d4c3ab8219042a1792b15c76b2c5617dcb1b8ad32c771bb456a563994ee09d456b5637ac561bcc3749630ac6b17bc2fb8accac67329465786e7195558c62fb8adaac5f1c5c670542184865082b16c5db0ce158ae3b5876d2c561bb43798ca0ac571dac3b68ca30dd232a2b14c7171765589e56e813d175d589608181fa87bf1e1c1ef56238d121c3a97ac43f213a11ac17892f4ac43145c95f52b18eda10ec9585617824a00e2b0ad6150be6585ab0fc2ff21e9491e0109246ac3b03d48ed561b95961c5c56656198c6613342e456178b922ad2aa6d54d007158562f985ab15691e663c187989b9f14a46e7550d843e54326e8c0691ba1584e5968b271f4a2ca26e8c06b00de3742b08c4692c1f0cdc87e4029806e00bc0148021085e50328eed1dd23b558362d5960b8f1205cc2f353f9822e08049fc55a78c6a569aaa0c0512a814be62d592f8ac132554316960780c217228f5c44907061032004c31b01de005c004882710521f3442091eaa5370f8c94d560581260d4caae560386820aa242ed09d087e2172b00c2b705cd57fe31985d0a7534ea450c4fd99fb219b2933d2670e6d0f4616383d0882f011c18d84171b71208e41187ea9087206c42153b583224ed2afec11d02c957ee39a83070e1d57e621a81f6abef4db418655f58aee4b028eed1dd06c957ce2b6859aabe304442cd55ef819e038c2cd55e1803e5782207c383081d57b657890f7163157ae0318039099656f21e8c3d10792123aaf4c08b011239a2af3c80f102d579635095bc8fdf095418887eeabc7392c72291d91c91578601a84d8abbf00dc01a8397230d47f610091fcabbb0804aed91fda3fa058aaedc17f1c9957662b8859aabaf14fc2cd55d5820e085412755d38f7219da92ac0fb24a9574634086fb0d4d573e9fe821503e95736029815cab97041c12755c98026571e00b88d2877b01ac03683bcab8b4e1c17252058a524812ae1c4290c3e188c2bb84a725065022ae0c173035d56fe1258406ab7b018c14f55bb8f7222b2adcc7810f39) (ReplayFast.packedGroup 6 0x142472856c99c965aee16f8e4ca4cb49940b442ab841a01ac1da93b10fe645dc414801505554ec60078011276143e63a080fd06620d541a88e471c925aec722854721f25b229c9c08b04ae4e4ab74d20b04655b9e27b8e56adc31b64b7056e58fb245940b456e389f6395a905c17d030a47760bd8e3e85e70ccc18891dd24160bcab70ce530d925b7e2808e5aa233176c72c4ed78e820da22ecc41b00ee08942bd934101d20d442ec8e4b02123b5c6cc8e45030a4464723929f07664a4e9498e4ca2330dd46f147c39c9a0afc72245d98836185c1128d130f86395430c85d9214a1c2c88c47c380d6061c3e143a78686042c1d38e530ade09e4b6f86b32da909e603888271056464c3e690e702d205941da8005023a4cf47268e4f01220b5c10e93411c8a039c724834b04f2392ab6fd38d10f75ae472243a782160d0c35c856710f64d9c24e84e51caa394424d856d0a7e015c1d3487b90f221ec873915902ca5b7600a82a6adb71abc39b56d980e2042407356d784060cdc45151f7866a0cec72591f71c914cce8c39332adab51a472d56d389ee0efab68c2e11c955b3e0d28e4cad9b392cb65c2dd1c995b261888368ad8f0f2472656c589e63942b61c3c31c99161e0458586ad7713ecb5d56c1862222cab5fc2250ae201c4085934106b249fc04a927c9ffb1cfc35983352d7a00447fe82a6ad7b0cd403687f7110a1cb2b5dcd992d730b5c7264ffd9ffa20ba8f4ce3f26aa47a2b5bc42f090549e693c82a6ad6b0afc72656b3859a3932b58c2212d3605ec00f84f709fe395c85c8d98ad3739340ce91ab89fe3662671c3592d35066eb588e432356066c0948e410412393c23c948519c55ac60ff82051c823964a7e819d2d5f176c6cc961589fe394aa84c0671ca551a61718e4c9f8f593c39e873f1cae392c1a588ba893b1ae424e856709c909e612a831104f20bcc7bcc8e52af93c2621d80a103f52b3e5678ab58be617fc2fc8ab49e0f17e4b0a4f038cba3de25c6c71d1719378638f946898c317dc2fe8c9898673f1c62f4bf99886110460e4b2d95f22cb438f8bbf97f2318421f8c32965b1c7c585cb0b179611246054b0b888a11045df4af9963a2be4585844916592c76a848b09087e2c7254aca79152a2a8a0f9c1f305dd302678386591e1129e653c8a86980737840c48f0297872f0c6014bc99792112460451a781e6469a53dc42d14f556b638e8b36ab5756acad656ad8bbe1d9ab55c1791e71539e31594e6ad5318dc2a656a788160be2b52c0f923315a8e1008168ad43045c422569f80c61372b30c05d0ed61db4b30569d90fe1462b30c4a72cc143d602e8a7694f743d410e841e94f329e453d569b8ec61c1c48056998ece1064389569784de06f25dec441088a2ef2b4ac6552a0a039ab49c10b2ac5308e5f38c23087e312ab48c4fb09de389ab47c5430c1e57d2b46c021006e136ab45c5ab27755a260ac9688acf7035c065967aad1310e431a9402ad0f0534a01568585263ef2b41c0950126024421184270f561d943114973811e024c4b956818c661334aab497981ae03542328978a7534ea46f9550581b2035404a80912a0959fe3d187a527fd59f62149512930b28c44c2567b85d60bb4145837aa70302540499380acf32934b3bc71711d628eaa20c3812881121e3728501090d50b63c1942caceb0e34a8949df8876277ab39c09301220e3487a567181ae032c1bd566f9c8a1a64728566d812a024c38948ad8f4622b24bcc08f012659ac223843312f159ae04980912caf10a42114a31812602442158a30ac9f024c04a80d901ae58b693e8710ac534b3c953854eabe700dc01a8396ab7f0a2ca5a4df98c6613346fc8902a8e310b4190834b084a087407352178eda072490b95f908ea10827d4c4d31f514f1e343828712054d2e21b828b064d4746220947129d9466e220957f29d946263d387a10ced454e6878ba5974a364a6bbc3590e1d34e62bc922c916b474445a4c21820e33b2182c4fb0a0e0c125d6c6e30e050c161828d8e974b13ec6c74b95975a2e943768ba6957b22949e3874d0d392ae607b80f51ad520968f686de8deb045c0b3425984a609641ce41378eee466c995401983924c3a004c019001204dc09e85f30ed21dac56b84e18e2e2b82237c541020a57ca09bc76b0ed21dbc09b9629175104de3b7876b0bee35dc539400980321da43b6876f001229bc2ff8b94801300243b587690eda04dc2fe8824826f00643b5876d1a722ada004d65700321bd409a876d09c2002455f8ab90ed21db455e876b156e1e9c3d491c10e3e233452e8871026e07eca9a8229152e11bca76835b151a04ee181832a826f1db43b58ab7270e02840568aa509aa12fc68288a92c9e13ac2cd400980321bd409a87590f521da43b68183031a063c09b813b0bfe32cc00493871a0233e467b934b07d2074c1e284211842340a004c7a70f521da43b7953503f200241d995be89c3006437a91890ed61da43b69153156e138455e515387661abc09a876b0ed2060c0c78137027600249c387031a1d00263d387a903f258b48a98d0f19ee33cc16682d905be239c0438cfd19f633fc681806d068220b4004895ca2a70b7416b82e3059635b46aa8d2322a6357ab16cd7d1a02346c17082db059e35946a591531ab1462600c81350f4e1ea43b4876d0ede))))) (q (q (q (ReplayFast.packedGroup 6 0x3974724870729ad2576013802d02164822409c51706ee0cc401982bb1bea4afa368c3392ded1776368953686ef391c19d8e490682393c1bb841b006a00b4013801f280a0d0c72e80331a261c1c4098e590b6e40b42ee81329027391c19d8e49068639743848e550682393c1bb841b1c82102419a8e4b005a25740138e2f1c86211472b80c70186045432e86031d8e204c44e864086ef391c19a8e4b04f200b4198895d0682393c01380e70676392401985a106ee4bba4aec0271c8e211472b833b1c920cd472583411c9e0d0c72e80b70662045413c8d130afe39644ae846522d211841d983911c86119c23b87070cba536c1e995dd1c7d25761a18e5d0af239542be8e53094215fc72c833b1c920d0472780c7022a102420d8e410c063b1c40988830a3921161a18e5d04f215cc8fb45d98db205a627d8e528027391c1298e5300ce20bc414887d0ace0d0c35c817d00da13940098169055239620b4d6cf1c8608143f980f91c960b840b44585869a46ca154c07d1ca651a40b4c4fd1cb501f6b6a807d094a5baa03ec57b00e209e461c807d1c8e1b3472d964f0a1e395c08595b680fb01f40b48e570af65b3c72182792c9e0aa419883352db2392a154cc390d5e176c71f82010552393cac68587279a39242ec8e4080fb05a472b96cf1c86176c71f82010ba630e4357807104f2344c063855d0aae397472a92b3012a0aa4727927f06b249941d9846500fa5012154c3b51392580a0b4d6cf1c8615ec2ed8e3f040230e4357807104f2042c1548e5d2d7e393cb2783b501ce05a41a988091c920e9e8ac8a2a85535b3c7218e3f04020e9a13cc1fd2c3a391c13c8e572b1a25746cc96cf1c860aa472c8223044a087c71f8e4f1c824cf41a083b5011259bc422858523f959be1548e59044638fc4ae8d99241b5b3c7d0c1871c850aa64ae8d9904f2395cac682a91ca6587472381fd01c6033c2ad8fa102fa33b40418e450046015c2768e510d5e1414b3793d12da13e8613c8e5712ba3664b678e430cba156cac6961d1c8e01b40fe8fa11c7e088410d8e4f1c820d0404487f510365b241194fa184f2395c2ad895d1b325b3c721958d0552394cb0e8e472d9608747278341076a483435792cf1caa02347d056cb92ba3664b0e8e472d960cd4b6656cb9c8209e472b855b2b1a4f328fed1fd2d9311a4b66520dac3a391c13c8e572b1a59bc0fe8341241959be13c8e572b1a58747238089017a390410d821d1c7e0aac727558d81ee03ecb7a517381160234b828e488f9b0b8caed42a9adce09e613c8e4b12ba5b2c6cc427992ba36648b98e5b0f9a0aa439f8e5d04f2587472383351c9a587472380e301c20b5c72282532db60a9a13cc17d2c3a391c19a81fd01c6033c726819d04f238fa3e6c0e3019e167caf7862f2c3a391c19a91731cb625746cc9211010633b4b3786ad004600ec72282532b1a0a9c41387cd04f60c4472485510e121c2c72e94450e7e337aac6c6af0d6a42ec72942a9ac3a391c4ae8d9922e6396cb5c8e4504a60d6c17396cf1c8603e419a806d03fa038c067817d033a38fcac6884111a2393c10e82251c82396404487f304f20aa42b082a71ca6395435792ceab1b58747238335100a20a415283b51c9e0874ac6517392ba51a46cc495d92ba393c10b8221043a390c71f933d22e65a9e87388b8a2e7145472d895d1c9e089472c970b043a085c72180f32d4e394c8b98e4101125874723806d03fa1f7c8ed8e452d921fd28b9c5690ac239748b98e54ad93587472383352e195a9e4ae8e4f043a390404482171c8603cc1128e59044238fc99e970b0a2a396cb0e8e4703fa15940d089ff21ce392c3ef91db2e21257628a8e5b12ba5b228b9c4ad11f92576b7e895d1c7e085472180f3044639640fe846922e6196c119517392ba38fc10a8e4301e6086c720808904463964b0e8e47068201b40fe8817102a464c45197072d4e3972419c8330e3623424aed6fd2c3a391c1da83410a2a396c4ae91731c8603cc6de929f2e1d5c4616a8e4492bb20248ac961d1c8e0ed428a8e5b03fa25ac4ae80f52e1f3914b86c2d51c955c2e10b82211c86061471f558d9c824cf4ac657098d121c2436f57078172031cb0e8e4703fa15a472c8223044a47a472742a9818e587472386b50aca0aa472c8223044a38fc1da8e4eae0b1c2472a56a78172031cb0e8e4703fa158472a91e9043639043848e4904ae5a9ab7cd3551b315876b7c96fd2dee5874b7fc0f901ea5bd672196cf1b315876b8281fd1c9a0b2c16682bf1b32396c72280692c3a5bfc3f08e590f9e5c1c727833726ca3954b7a8e3f042a390c2348da506d639243848e5cadeb39341659707059a396cb7f8e592e0a4594b7a8e4304264cf40d05707ae0a45940fe8221043a38fc99e8164ae0b1f64b0e96f886d70ce41b5561d8a2a396c16482c31c96587472257039ca2430c7295173842a084c71f91731c815c06b618e4eada35b4472d56ff844a0864b7a8e4290f3207c43c56fda6aa064410a8e42adf70b3472356f9adda3662b7bd6f31c955bd6b7a8e5d1b32038c07087370db2140472956f59b3203cc72796f31c961cfc46888412d6a46a48ed8e44ade70b14726436b8e7e0daa909c10d24255bc624f8518addf0b3c27c8e5aaddb0b2c72656cfadda5b3c02b810701055bb6a348e5b2dd7) (ReplayFast.packedGroup 6 0x7c013802d006609e4689902d08c91b4e1a583511c963924b7f85868c87059c00b8e3f0e0a1b6c13c832900fa005c71f96cf1c860804321895d1cae56343578d131c9a0b7416b82e31c96391472d93d11ffa022472e8e410daa1b3c88d46438d5e0d2c15a83511c96391c72496ff272501f63218d9902ce005c71f86d300fa1c1672783b50db75bb4723407d8c8636642aa8329004e00b413c807d01ce4d041ac962280fb042c03e8e570ab63962369c6431b325b3c7218017030e38fa321c01726aa02e406283290d5e005c71f8377022a190c0b246d19c9e4d0472443d3802e38fc013802d04f20f4a194c035065213b21e9d2810222393c8f683b51c8d0ca600b8e3f06ee04542aa857b0aea15bc72c8e551cae083c046958d0f9208261048e3e82cf005c71f8377022a059c2aa857b0aea15bc72c8e551cae083c046958d22ed059e00b8e3f06ee00d400f827909da1abc1948e5702ce3664b67895d0216390c0418201056a05f49328e4682cf0f4c72596ff006a13b4357801706ee4d540b38643a1ce55ac723851d8d9a14721e9c3291cae00d42768027005a09e4088858523e6588a194c0171c7e0ca472c83d3084f14446cc43d3ad9e3e8403e4329ab1a00d427686af0b6e005c71f8377022a344c107855b22ee02249d88e411c8e04bc36442a5ab22396a0b3c0171c7e04549aa816684134834b7c419b900e28aa096c3b50549005e1bb81151a2604a4095812d1c8202240cd83d3002e39741a6835906a60d5c7258e4f1c92391cb7f840b00da082472985db1cb21b4472a8ec70ac245ba104c19b002e39741ab8e4704120d4c724825706ee0d3472582a70d6a396c1ac8e4f22aa39341d981291c82102cb7f812b084e0b64722832906222c743f742098336005c72e83571c8e04a472083591c9e0d4c724840b04ae0ddc43c40178336005c7258347069239247238209104e190c35785468c870824413819b002e392c1a48e47068e392412b95090336039401a84ec841304a4720819b002e392c1a58e4f068e392420583491c8e095c1bb881e802f005c72382091b3201a40948e4103360d54727834f1c925bfc08a86d31e2908260948e410336005c72383551c9e0d3c724840b1c9e5b3c72184692dfe1fbc1608e44802f5bfc1e9819b01ca04a47208089006a082472c8569002e36643828e530c865bfc36d4705adfe1ae436dd3d110f5005e1e9806d0252390404483770fe621dc3fb91590db6394c35c8067002e139236dc19b01ca04b409580351a261b0e46b851d8a2a396a104c6d3054201b4b7f83d3033603940948e41011204b40958377006a007c68987f70f9e456428e8e4f04123664b678e4311a21cfc3a08e5b1cae0b6c85c8e4511ae004a28ec3511c92095c03385db1ca50f4e0948e41041607fc72c8e432d9e5aba104c5db2c29066e0948e410412394c0cd820b2231066e016802704f2066c073851d1c860efc1e98e5d2426392c3a0855d01d21b0c72381291c82022436d96bc8a3b082472983d31cba14742b491188db70824729819b006a190a28ec1291c8207fc0cd82091ca600d428e86438d5e13b228ec6c31c8e0ddc016802704f2066c07380e90412394c3218e55025a04ac68985871c921c2cb56420987a63974016802704f2066c07380e90412393c3618e47025239041bb86b90ace1472321c3d31cba158c016802704f2066c07380e90412393c3618e4700da04a4720808902560ddc08a86431ca605dc88084651cb21024105916f1d8d190e1e98e5d0d86391c35c864287a7066c39b8d1304f204a4095812d0412393c1e98e550d5e4acc3218e5287a71c1438483d30ecd190e016802704f2066c07380e90412393c3618e47025239041bb855f0a3b14740ff96d31c85147604490e507665ac21e9c3d31201066e0cd81292b1a395c2b78e5323565b3c0f8419b8412393c28e8e4d078a066a28ec51d0aea15b4b738e528a3b04a4720808906ee15543618e4700da1fe444186431caa39742aa808906ee01b43fc88830fee22144e3851d0c0639642bd85711ca6395c35c84a10e5a162c28c451d8aaa00d400f851d0a36127c29984d91ca1190e2aa857d0afe15e47298e5910263952104c6c31c8e01b40948e4101120ddc10486430c8a1b6c2aa857d0afe15e43fc8e531cb2395444188138c06233a36dc643025239043618e47025a04ac68986db0d5e38bc4098e489c5f0ddc12b840b0a8e21e6413881fa3260be2409c70727751b6e39b86428da31c14b564645804e00b413c80e92b1a039c2b98e568c8704a472086c31c8e009c01682791cba190c074958d01ce395c2b785710ada394c72c8e550c064d9c43c86448c8739740948e4104121b0c723806d01120ddc36886d30fea1fcc40f88770c86394c35c95c709c9190e0948e41041200d42ed8e590f5e190c9538e568da704ac09485690ace39648808e528da31e14096812b1a261a243b346c3ad8e04b409580331a260aec3618e530d931b4c36d87668d8704b4095803305765bb46cc8d130f0a1d9c36196de86ef00b4198802704f21b4472e803306ee38bc15d873301ce1b2472d88131ca613e472b810b22d314046cc4e2f86ee5bcc72583372e01204e1bb8d131026395471786d11cb938be0198df50e0a5302368c6d106ed204e1bb88132e020e446898345067a)) (q (ReplayFast.packedGroup 6 0x397472a835922f9031e3088e53002636642ed8e590ab615a472b8e5d0a2a031a0b0c3b3002e09e40be816123b9190e2b695d68b0b1404063434f8b0a0d3c72483571cba0f4cb7f96b31cb61cfcb5a91991c8916162c286111ca516162c28e5700ea09e42b7964f01cd184600991aa8b0b004c6cc849dad6611e62898e5a87a7392c0b3c3d302cd116e9058e4287a7004c28a8d98874f05f40bd4013ad9a5ae41e98e5d2c9e01c41d38e57021609e4009856f01ce391436d94691cb61cfc19896ff2d9e390c3598253054e490c41483111082392446883511c9d0f4eb278071074e395c0858279002615bc07396ff06b65b3c721835306b2393c23496b92bc5004e1d38e570216593cb678e4300e209e472983d3002639742b980e706ae0d4c1ac8e471c92393c2a388291082369443d40139ca60e9c72b94691cb65ae472296c524225bb400943d3821651a472d964f00e209e435a86b11c8e39741ab91b2874f51a42878e5a86ef46dc24743299c7e08348f442b589fe142cb8142a98d061aaa063ce4d1cb65bec72d81671c9639341548e432dfe09e4036833505c60b646cc8e4504a6064494f91db07661f643f091ad22e21f3c15382b510661abc727927105e6396472480c72e090ad61ac83531c9e221c72442a9ad9e36642b9850b09fe394472986c72181066e00d960482d3129447e4167ad76396a08ad0a51c81031e1029364817304442c240278036009a03ec96b1c8d009eb278279004e0d3490340279c86366472580270aaa01f472396e10e6d026636c873680fb009c0c280b9018a031c00b8279116e36f472683b31c9e48f4232846708f6102403e933d1c82026432b96e924e2206c05ac6af2ad502660628d9b0c02026445c407d9a2654d46cd86111f81009e1ab83591c8e36f4727401784f200b40138035002e38fc03e8e53056a390405a85550ace15942af85591cba396472a8e570c3214c485e88f11c8651b41ab834d06b2061c7238e4b1c9e0aa46de8d98816b0ad472080171c7e0ddc08a8027005a09e40b38e59016a05a472e91730afe039c0cd8e57077e48540858e431c9636640c280dc833701f427b8e5282d301f472981691c8e1ae40b38e59016a066c00b8e3f06ee009c01683290402390cb6790e92dc6366205ac1691c8e01f472980171c7e0ddc22d80b508f2397435c82ab1c9e0d2c1a88e4b1c9243e42a38e57105e21f49b3849d1caa42dc72840b581ca05a472381671cb201f472980171c7e045405a958d2dfe395c72583d3069a0d1c0b58e5d1c92202435c83a688f305a472380171c7e0ddc08a835906a6393c724820d076a480222dc1691c8e059c72c82b51c82005c71f8377022a186472a808d08b611e472e83591c9e08348f34479856a39040b38e590c32395430081691c8e01f472986b923e9116e07281671cb2005c71f8115016a5634b7f8e571c960f4c0b5880310fe11e20b4c169069e392404583770692392cb7f80171c7e01ac1aa8e4f041a1fcc402811508b6390c3e488b92bb60b2c6cc4479856a390403e8e530c0218647158e5488b75b3c6cc81690692392cb7f80171c7e0d54727820d069e3924045837708f105a622d86431b3201f40b4464380fa5bbc729445b82ce39640cd80171c7e009c01682791cae43a42b88e4301ce08040858d99030a059c72c82b51c8201f472980171c7e0ddc08a87c9011a13d472a8e510c3242da0cdc027005a09e4074958d01ce15c472b416782ce391c03e8e531c9a0b3416591691cb5059e3218e4b00fa394c22d8e5d0d72066c00b8e3f04f21b04322816707660ed49498e4e8337005c71f8115068e0d2c7248e4f076a066c75346c1856a0714720464580fa394c22d8e5d0d72005c71f820f06ee0ca222dc6431c96005c71f820f056a39041bb811504f20d34322917322ee1b041d983b51c86393c23e81c508b51b063218e4b069a191400b8e3f041e0ddc08a87c9030a576c16e8d988c87005c71f820f00fa394c1bb81152dfe190c6cc96cf1c8637dc72d86c11cba45cc3e687c88d835bfc00b8e3f041e01f472983770d720ca2321d6ff002e38fc107807d1ca60ddc19486b91cba45cc00b8e3f06ee083c23cc11526aa1f22194d2c32b92139215ac01703661d7403e95a082cf01f472980171c7e0454013802d04f203a4ac680e71cae15c42b68e591192395203ec0171c7e01ac1bb8d1302ce0ca4357807d08f2391c36c86cd1cba396c3218e410112081c15a87f70f9e22143608e4f2de6392c39f836b0d87111439846c1802e38fc035807d1a260ca423c8e470c863904103837701120ad43fb88850d9a396c36c8e5d0d5e09e47e3872c856b0ca423c8e47056a009c016827901d25634073856f1cad190e09781310d9111e63218d99002e38fc01a8d1308f2083c1038e591c8215ec09781310d8511e601a802d004e007c00b8e3f02ce0ed4727837706521abc03e86d3076609e472684791c9611dc22d94051176395cac685871c924c9c2db813288f3005c71f81671c9a0ed472786431b320ca43578377022a5bfc36084791c860614ac1956a8d830ca436086cf0daa0ddc03e86af002e38fc0b383b51c9e1b4c1d98035003e009c016803304f2344c816845a8d830ddcb7f807d06521abc00b8e3f02ce0ed472786d31cba3ff472d83290d961b040b383b3006a) (q (ReplayFast.packedGroup 6 0x2ac22accac30aab1c5c56345478f56124a28ec21f2149146e5528aa90bde2ac224ec7bd086a4c0223dc6890d061c0a104c7bb27824dcc164849080eb01d410444798222433222dd3b51805109e2d5961887a710dc1c5814525ed0f1e391958a877f10e496f436b81f245421a7c71717dd0ca6669871719b50bce1818712856b0f1c23d8462854b00e4348830b04f314a43894167850a4ef20b1c4c70b9905862179586822b1d8c3ad83d6819b0a3c7de40c786b24cc2062ca79152a11142248a88816b045c1da882c813b10d424a407d8f465442021c4312b35009e02e94f6802f1cdc2bc8712802b023c21780a92a49004e29192be800f15149ba4003804e391cb7980131b32005c00180071c96044c19c80151cba161472940279c9a000c00380cd108a395c19a8e4b0026366416f8478802b000c19b8e4f0666392419c8e5d066a391cb6190a88007001c0b080030026059c0038113004e395472180431ca602d471f8d99002a391c03e87d922ca45c496786af2dba22e2013c0b51c7e004c2b18561004d01f672180151c8e02d471f80131b3206140b38007022601f400180431ca603a403d8329000a394486186af2d4e55aa00ac7c3016a38fc0098d99030a059c725807d000e03a4068827923b61f643f091ad0f9e02747248da5002a393a04ec7e10f9e059c725807d0006010c729800701d2426c85486cd1cba396c39f836b11a2119ca428e4e80fb000c1d9807d1c8e031405a8e3f000e03a40098d9926aa458203ec3b3018a02d471f800701d2004c6cc96b51c8a031c1df8e43030a5b948ed4043816a38fc00380130ab2159c2b28e57077e009e72e80271cb101061c395b480070454001401782c2001a001c2a50005005612a82f28007005403e8e470006001c07480131b3201a48a7803b008601041a78e50800702d471f800701d203440098d99002e09e4689808b011a022405d8003001e392472a8e4100f6098c20d87d9264a42948b2861302c63c2423a925a80fb02d40098d9926aa001c07481671c9601f423387dd000e03a40098d9900f60a94001809c80fb005403e809d054b001c05a8e3f0402390c0b0c0c7077d02760b38e4b016a38fc00989ff1b3101f605a8e3f000e03a40098d990116022405d8e491c8202748b04015816a38fc00380e900263664727820d002a392c0868e43030a01f4b7b8015800e03a40098d9900d202d471f8e4f041a0ad43f98829100a058472383b5025a0054800416182c202d471f8e4f041a004c6cc8069000e03a415a88a30fb20ca472882a5007601041a7ce4504b6001c06680cb0026366400b8039094a0b0cb6f8e52854b058405a8e3f1c9e08340098d9900d2001c07482b511461f641948e51002e09e48a7920b1c860a941df4329802636640218328856b058472780b51c7e001c06680170116023400180111c92395415a8e4504ba565c72883290fb245c409696b51c8d0ca600380e90026366400b82790a0e01ec1df845a856b02d4727800701d2004c6cc82b50652391a15ac0071c9e058415a8e43077e004c6cc808b1c9202d471f909b03121abc0098d99001e02d471f820d000e03a48ed83a70fb21f8443987cf1c9a17641668e5d1cb61cfc3618f04856b004c6cc8003016a38fc0c2916282c3393c0b08e47056a0d3c728801701163924131808d1caa001c06695971c8a003c1d980b51c7e083407480131b324d541d342a58026366400380d305490e9e0b1915f23b50d3e00380131b320d3c72581110a0e395a1a7c2b5001e0ecc05a8e3f000e004c6cc834f077e390c23491c8869f004c2838d98856b02d471f820d000e03a40098d9900d2228c40a849d016a38fc10680070026366472b83bf0222390c7258469234d0a96b698e530a260a92104c25b2665058605a8e3f1c9e083400380e9002636644b58115841202d600380b50222045205ace4b02c2391c19a80131b32001c07485111cae0efc1a78e43056a206c0c880b4869f184472985db1cb2392c0098d99000e03a40878e430322081432d82331c9a119c2348e4f078a52120b0c01704f20584b63817a82c3001c06880131b32344c0b9969b1ca6175c2ef82670a3a0aea003c007022b395c063c013084d001e3088e530ade01dc0098d9907a60d3c72396ff04f2001c32293411c92045435790c31ca2010c0638881235220a403d816122a9031e3088e530ade045435784ed0936155472a8007018e344c28c853324a20e9c72c82050416390c72081d50cd10e9e2ed866527b904562aa8e550c22394c2b7827900ee001c32293411c920d3c7238257018e0f4c19a80170a8e209c8c9887f05f210242cd85330a3618040da8114800f155472a808d0c22394c2b780c700ee0f4c1a78e47066a5bfc13c83a70b0e001c36843a78026366435782b4800f031c1e9834f1c8e0cd40098d992dfe01a400b827911a6439400383b3076a453c1d38e3e8c8b393c10882031cb2433c72145558c22394c2b780131b32575c2858e50818f18447298645018e39742b192cf1ca9031e13c86111ca601dc322855507a60d3c72383352dfe004c6cc80c70652393c9a096228c8b191472c83d3069e391c19a96ff0026366406383291c9e184472980772c9e49fa322c3d3069e391c19a96ff0026366406383291c9e1844729807704f2156c2b485611cae) (ReplayFast.packedGroup 6 0x5376216841e94a31e242f38a510eca52eaa6dd0a10b9d535e2248c0ca97750d4aa654698b7651a2a39c2450c621b4aa34c5b9007146a63b091a8a8c31a0c8f4d1e91c7d1e663808798a8af0bcc2bc92d29f331a0c7cc544f84ae0cec17a544bab1e54e499453e58d220c0438749c9a1361c3a09dc42d0275228621b88a0825b08341da89c9025937160498dc4a7bb033c071859ea5171db494553c58852107a8fad1f521ad01c603880532c2d4ef62d985e4a76b2d6c38b8b62a7271a3c2978714a71f1174a0289faa6e75324aa5536796c22d8c3738b5aa6cb036429686210c4649fc3b08714a6ab1d84386533da59e1e142f25325a64a07c2998c1f103f618aca7d5329807e03cc0c5807aa64b4e3c0e753178222167a982c3032b154c061f19328a5ef1d942d785b128c20efa8c7d18f1f494b7e3af87630dbd4b0e9618c850e422d6a961c71f2b594ae613791b8a54b0c04348953aa53f0c0413652438366490a94ec69104d92a5654a846ca22f445c304529b8e2e310a8c6c7170b0d45fe6dc917f23194a4e2d5898b2c1a050c25285c8a4d3532401c86911d89499638b8c46a4c72f8438b8be2a4b711048e252558d021aaa921d57f08d9484e8b2956c8f571eac3d2866d0cee18e490952418af214c291ed2410c0d484e11493a89db3193cb554db79b6e062476c520d88c255228e2c46d238a4702905c73b239948262f98b70a4031d8c3b091fd82ee04ca8fbcc170e3a30ba8facc3914a147a639a92bea3cf17a4a7985e6a3bb018c35191e0a3930224301856128a9210e13f828d00710d9607c8365108608ca8ddc0d708c146ce2d58a42a35708a4a9951a98266241a785c43f081d3b9677281811e153e1e7c38f830e7e3eb27c3c7470e7a3e1a8d3c7171711464e2fb951ca3231a0c3808f7c92db10fc1c1896d1be52aae5558717155d45de3858766867b0d0419e8fda9f03426c15d83572b152efe1378f8096172c2c5df5173888255f20a8c4492261050e0a18151007140d60ff90349ca7043c729412d868204b28b7c1872d4545ae27c9690a2d31db4b454ff5886a3fd2872c63121c9391e0888e469b231ef46c85163880a43528b0c3fb2b7d457e34695fa84c30984af2515b83325752345c7850d1522362b6888c804b00c4012514f810e57a28a3c5ab2c11073e10d81cea2771c0494e51358c5a1742331c7890cc544a60389568a247045c931511b8aee543a88cc42f2a4944062d9952ea1fb0e44a6d50f98aba515a874c63129c543963d2951aa18b18d49344839866620e2012c01d004918a631494e8a1731dbca7550a9871e4f923e8c7d129e9370638687130afa37020f9c1f305d93a369528e8d1d9141ee02f9134a06b03b41185031880a37b2800c2072bf93ffe0d196929ffb01ac10687f69fb3017c01c934d053e132cad34fc780ba129c2a284d89f43106c06780d129f6473c0918f089f2f08749a0447388e611fc3d64f17830e3c5a798cf3109fe13dc2788e229e633cc428585031c593cc683d85111c3d3c869e290549e2b055c0a389069e0b2c748a44ec790ae0ee2753c70128950ae615c826c8f371ee43cd4e5d8f7a18c421a93170939396e09a944e9cb31c9422f4e5792061d84b0c4e55aa4e0cba6c8c6311b21394e2b980c69bef37dc5214e5186ae0bb2727c43306e64ae2726cfd90b3619b2725cc032136107a724cf971e42061470a4e478ae6167a722c82710521f944208db90e324632721d52f0a5a039c329c65329cd390609583969c7f1c4c3868e2f86a61cda715c08b22d537de33690c50ce136f6086824e9b3357cc9564d138bce048494b4cdf861609b2669c7012781102e7ed840b1fbd33261728c0386aa0aea5f7c70125992c762d5898b0b92018426c8035095612942f085e70446065c0bd83c11d892a5689483b8951311341c6930494f316cc97e4a2b8cae17b42fc94cf0e021c5c59f496d92da236446f884910be21c487b94ed1ffe541a2eec3f326f9045608a86de84cf0adc36b85dd04ce0e5a4ffc4c1097e31c24b5c7bd0f59257610082309203063492a48d3831a48fa468c7bd0f72101a467c7bb086251ca03bc07729b923262b196f0917301848ea84da916f00cc01b941b25e6136a443c155028a241a43ec06124e521ee2b6853090f3063492a915b247d21de0fb805903e921ce02f805b03f1213615794ba908b049c8c8483387de0acc22994b6905f1934337856f0bc5207e1f781730f120adc02a90ab07b652dc2f387590ec61154274943d179e093403f81ae90270f9c89d48078ede534c3b340558f0a0adc8a394b702e6547c3b287590ec617942f3924d0af6089427480e7179e0d2c03f805505c91fbe389832d0af24c72377c6ef0dd61bdc3788cde8dd71bbc3758ce48c97192ca7346eb8d261bbc37547e1806e0c341a988e08fbb0feca5a47cd860610b4196461182aa18423e1c3e907b11d76995912322b91cc621b94d3075d0f7626783dc8e0b1e8c2a946db8862566402f959a8da710ec0fa46d1909a1a72364c71719911b0e2da84e90bcd015602f805503590f961c283e529751b0621b92f68c8b10dc145929a87c310c41c2959907c246ec2484611852e01022efc0950aee3cc22ecc34521f916162c290950e7e40c22c3cc770e3a32fa2c2c73d0e8240d22b3c7190e2e31d22b2cae10e32)))) (q (q (ReplayFast.packedGroup 6 0x5b3440f5631ac6232a2b1ad635193617f455d56cd8f121dacb2786e50d064b3494894c11efa4efcb659597266612a41c68e30ad970a541418038925f093449796c9892619c49408676824f049c63546878d0a1a1c0a4524b81a203942ce447188e2492aa83c5f92a0d5b1ea6a9300a9831dac34194c096e72dcc2208b7eaaa31e24aa856c5894a1a92912c21d24494bce26486a48d5b1ab426492f2a5b31a148fa4c8796ba1c846434c6f967e1c846374c3b964a1c8461d4a21826a4b645104acb959617bc55b4aad8e3a2ab2b61c6250f59194e2d98652ad7f09ac38856bd8eda1d9ab5dc76d0b5a1d9ab5cc0530b9d116622b845901cd056e3b283cf0bd505260ad8148ad4f53540fd5607ac0e172a420c84106d1207e37b881e80ab0fbc02a52d9a5b24e9a40fc78b103e1bba5e7c14724d1207e15b86f92d4e2f3c651881f0bee2b525e7c6e50d16593c3b685ab12aa451c78a8bcea6a7191c9a9481f8f1205cc9de964f103d05260a48038ad6b42840a18a02ad670fa4b58c379091d04563c3834b069a0452990d1b926424732b57c3e91b215a9eb5386f92d5e17f456a56af8df217bc8928ca2ad5b1cfc235530d889a0fa498656a78df2333aab7c71b16b94eee38d8b3e96a3333c38d8b50a1ff10b4ab7488787ea53fc1c390ff05020a443b78887108a4eeab51c5b528cd5a6e09a85ccad2b0ffc6c8569187fe24ba1b5c33906d55a2e1818422a7f305fc9fc566f870e184498181c52b6d58761ad947c9bef16ac3168df712a94ef632393bcac3318bc33b533da67a178ab0bc43b2c2b02b431b81f6881f1124851919f226218e420781b3123158263168fb0a5ef5a2497b55dd86e657147e24e5dab9e02b4aee409d8f7a092c04e492f8f7a24ba450c3f522c22284145837302aa0bbc7fa80829b23092c4d28e5d1b2158160a68631048a07d40e781aaac070d8ca3e55fd8e661cd407355fb89aa136c25390d8a6ff1ccc9bf8575257d57deaf094daabd742842e555e986da0dd407355e581a20d5c04182e8abc70704ab355dd8c6a4c2c2e585b12afd576e90f87148a6b576caee85370a6a3abaaeed0490a7a3acaaedceb520ba14e4825557faafe07e2ae7c6352616172c2e885b10b5e1364ae7805d2afd575e0ac94feabab4cac88f826f026a4d1aae7d42f09b14d1e98d9347262956d621d95b4ab9301cc1725539a9fa573a97bc63502b24bdc2e54e51869a3942a05c2b100714dae10e940aa1d318d487492dd029e091450886770ce201742a4861726d5480e1bc92028037006ca9c551d80365472a6dc01b29b5371600d8dc49f47006c7d14a5180362942a34c01b28d146a600d91a8a977006ca5d53f780364fda949c01b252549a600d9268a0f7006c83d52f780364bda421c01b1085050e00d8142a6cb006c9b2537380364dca9c7c01b271d370600d8dc09e2b006c78a4e438036390a729c01b1ca53e5e00d8f969cbb006c72e4fd980363f62398c01b0e61207e00d881e8bbf006c2ef48b7803622da422c01b1089241e00d8906a8cf006ca3348878036221a02ac01b00a9201e00d8806802b006c00a517d803645f2013c01b004d4cce00d9332ab2f006cacb40b9803602e2063c01b018d51c600d9470979f006c5e752178036485a974c01b25d1571e00d9694a05b006c81652038036480aae1c01b2bd5503600d940caacf006cab3555d80365572adfc01b2b851f2e00d87caa2f7006c8bd511980364462a90c01b2a4108d600d8234a203006c88054f7803653da7ddc01b1f75545600d9514853b006c14e528380364a0aa5fc01b297d534e00d94d2a8db006ca3654c9803653229dbc01b276d501600d9404a813006ca0452f380364bca862c01b21893c3600d8f0ca3e7006c8f95037803640da9a0c01b268147c600d91f0a5c3006c970527f803649fa940c01b2501485600d9214a40f006c903428980360a2285ac01b2169039e00d80e68073006c01c50a180364282adbd21f25a556d6056832cab5b11ac178835b1bf542262f4870ca10704142cd4f67a112420c3018f66aa6710b4a9953c986064f2417955a78e161092ad1d5032b43040c1bd5271a4e2106c902559b8afe486a938c52904f21c443449270854b006ca3495a30071073600d84d9240a073415255918ece487e00d921ea8ff006ca3f558d814204ea1e3c2f1078d561e1ff848eab07006c6e592fb05fe51a2abfd52903f50e9e263957881eb03d41d354d580360554a6a557b85320cba1dfc159077e1d942e553098c4e4c22510c42f144155ae3008530aad30564508536b83ea4dac0f8554d84de4b3298ac43b2629552e0ac84390b9a1d941d6553b85260b92a14c67b285152561239494aa731d94a34953786161092a17c061285d54ce181930308461d8c1c68225230a4b4a20ec767083a57daa97cb590e42320a4f9c9f31c7255ec847516b85862eb2718c70d0e260d4cafb49f393e645ac71855258b12163c60b4c15982a1c8458a4ea78f023a9a9fbc76b27ee40b2a8ec76d024a171483d469b8d36413a7d1c0911f4519b63d087a70cd93a8ea8e8eb501fa3a8aa8ec0ef01e24082a8dc7a50ce154463de8670aa1f330431d8cd0aa0f33642f98c9aa9d7541c9ef94eaaa1310ec1975507a746136aa75d3a309b139c6043808d1ce153a630a857729e5538e06a8a3108c1) (q (ReplayFast.packedGroup 6 0x1c0a38accc905ca4a5c366870282930e241c387630ebe1d941fa84310ede552c0a48e308a43111c38a89d10a420fd41fb82d50f3f1e7c5674c83a46222ba290c4470e2a27442904c7b9906328a4cccc99097a31ea290c3a5070e0e2c3af83f508620dc41bc82d5052226645678243034e05c499280e7064a148431b94ee93a30fd4218863502b2552caeb83ad2e220f7426c84a706e20de41c58325220255fa467c4bf09822cba38ac3f52556111ca6194b521c65bb4567838920321d8c4e88371119e139c25687370e294c6625f84c118d9233e1fa92ab0ebe10c4a6194b521c60ec456787bb0eca1dbc467847d263d233e467922b0bd6089498c56db806a5b6a98cd31907f15d7e502975aaebb089423256899e3e40fc1da8fe6a6334c64467555f987213b4b4485e492fb25f4175838905754f6626a8486a493064c2f34ee58326178a03bd71100ed3b6e0c9955f02f538d69ec84da9c4f180c71a418b9dca062c0c28eda9c4722bc92489e79c4e1454284850f1c4525463418dc08ee325444f38770aeb71a24460c8c12d4600e2960d2cf2706271a8b4d2c11c7d38e634491689c4f389c28585031c71389e7138511210d5236a469745968617d4534568981c648a2998c03509b530866109744a58f01f4998849487bb5a240ac83dc9047375496384d484fb011c18d91a3104609f2a10c14d2841375631a863709a906060c08dd4aeb342842e64149ae2202542538148955f1d7c7184aa9955e2b342c58aa8ae9f5d3c6f844479462111a0a4d4d302912abe2c4858f155d5d5e3198550aea34a0cba8575583123c4235ad7550d661ad482d57559fc61ac47f64cc98f7627446645753855253dc93555db8b3615cc8be80d92bb55d462d08712ae9f3f8c27d8fe6802f005c387574d86a60c32ba5d7492192005c34790e0ae931c3c3888095243d0fe621883f90f761262ba2d0eb0761536603084daa7b31294457514da33a4f748a6859e93e715bc98b4487890e27ca664ccc909211dc64a88770a7af15c433853c3a7b2384a82cd74520b2144c2828e08a0b3384c283904e9e43536482c49cf9e424f0c9eb8e0e87bb131c1ee4913939e244ab2fc2530fde597a82cce1320c613ec82c44b78ec612da0a4c14907595d1e2c48c8aa7874f0c2778e08a33b03948ce5745a0c6383c286904aae8718ac9735741a5d25cfea648ec4ae7b134c0ab9308913f227c3c6573ba5c221da7a1c14f1e852eee8dc8bbaae7311247d253c79bf213349e3829b29b55cde3c587beae6b1c5c62857338b5655e29b4c5a526d1465e21d876b0c56465ab94d1192e5200e2574c71b15d11cc61428730851339c414486acae635b2c7de50e98f4a10bc8744f43848a18c421d81fb014e4c6c96e8f4314210f761ee83acae5f08148b34629899218a2b96c4e9252d5cae6fc890302ae051c9745729838a4dac9c757279c0253dca5c5583819a0a3cac156d78e362d12b41c4d32dc52dce5b98ba296032fd438d8b00acdf2c3c38d8c1eab8b2a7438f8a58ab070c9c197909b2b892bde38d8af68d0f240cb4086871bf13c1e2ff8f06a2f703948bd43dd8eca0f72a32d68328c94b6634092d8822b0d2408a48879462221aa4aca312cdd056e3af815a9297252cac153c98866525245bc02f116d4ec605e93b0877f5a241df41278b8a049a979c42d279139c634292f29c8b022473841638b5e058a3f7c3351c890fb63f7870e84130fb410440b580da02d290bc633242d20b6036882cab7f5554adf4663806a198a782c7811e0951c60479470a2f703648bd489b8416226a721c5b31c8522de01088b6a76302ec9d854cf81f25b5a155c34105550c162898304809f0234027540dae46533aa03d40728190a7614e96ecae4b413c82c84ef20c54e9621693a4ae4717cc2fc8b3c952f17cc2ff8a96ae4302947b153a594f64e92b8fd0751c3a13d483757138f0a1d8cb8994d2ae3b13a4a91571b80c213728c3c767230e1714ab05719965a410ab8bc5f30bfe2afab8ac78b15972b2c38f95aaaa0f1e2ca8355eb85020a441d495eaa98710e4a6154e381ae538ab89c4e90dc5519e44785b328cd5c46148806107615c3e3b2816307b95c361c3876f24e621f41488040ade300d427496f0ae1713a4b7743dd871205241ee94d2ae0f51fc2158460940742845015705829e18d436953238f4a0c9a192c32526455c0e5f885ef17c55a4621983732d215c065cf85ef17255bfe56c8a83088a2a72b7ecf190312381ab7dc21d23095be60e280389b5f369c6d796f783820c24073550d90e24bd2a25c6032895072e0e596f70c421d94a8656f78396188ab7acca70bee2b62565cc6115955bceb76829105025baaa32c42f280a5192b78c5b5252d5bbe3b2838b252d5bb621c92ab07620554a6956eb88725354a6983ac9c5b089411085e29c3f0d2ca1543bf8c6a0564a8b83bf0b9616c414447dd85261f726dfc5ff0bf22b32243c4871b7e387c2828e2ca9b35364707850120a9050e0a1898aadd31dcc3d956e7908e214c8834c83897a320ab72c5ff0be62adab71c4cb297d5b8621d92e6adbf034c1bd405f80b6017c0fd56dd846a07ea1e1c2ef07860ba2b6dc5b72aa15b663729290adab16bcb69c5b12d952bd638d8af497131c845c456d18e3629aa884c6310f7a4422b67d4690c395b16b6296ca903f) (ReplayFast.packedGroup 6 0x1c6c53440db8ede036c51883870fb9036e0ee935f0c62010c3b7896b25ae4aac71483ad2d0a0a04148814528ce273c4f096f301b6023c06580d703ee0dec5dc8aaf29012ee606b80d50196024c3c292490ec21b8447782c117712786018975a939f25ac1d692ab05220a04b42878503ba18c44e780930062023c04a80d701b254544f086c7270127866f692490ec249f48b549cf8ede5d6a4b5c78503ba1d944ff960503ba1e143b289ff139e0e2402189e12de625ac06581492cf62abe6fa938093ff18c4aaa92b70c8e5bcc25685e0939f0774b0289cf13c24e04b7949cf8eca1e140ee86c7139e191c2f049cfac0a0e2c3b28785252d25ae3b296f3109e179a41fc1c90c5616e42978622888f27fc63d43dd81ca49120eec3dd21c60a4c51883872de64b5c0ee83f791c20f820eec3dd14620e1c96b94ff21c60a4c021876f107e423c1fb84211b5e07740ec8573088d20fe86a83dd29fe0e1c021876f0f7e07741fb83870ede28c43eed6f30d1e438c1488281118107760ee84208d53423c0a487dc87ef48b41ac924487bb010c1ee96f3216a18dc41f43dd87ba23841ee86a907ee12c438644b78eca12da354c3dd0d1e1c34354896b2b7125ce4b98cc920d614148384973a0ea369c83c496b87ba1a3c35486dd094e00dc4b982db296a05244e7896a92e7165c79846dd8dfe41ca354c4a718b20f7435485970e063b92354c4a70d1e2abc36e86a912e52abe2cb86fd12e61b8c1678f3092e71d7c84392aa87bb010c1ee83f712e618dc85a96f3094a4c7a4b9caaf2de620fe4b9883ea16b5a1c9ff4aaf87ba2abc25883f70afa435471f4c5985260aa2557cc5922c21dbc1ee83f7096212bc5578e2898b30f74252954b159d0fde04a84ad2de50f7662c83f7216a44ec98f971107ba136c01b80350956321414597271c8e4c5298fc6372aae52848a6d6f322971a3c870c7e10b4142d602183f70f7e264262cc3f7012a149cb794c2d985a316421f8bf2a11f03440698736a10f165c411908e9ca34bdc56747dd9ca21cdcb6f81f287ef0fdc8b087dd07c10fde1fb908725ad0fde84383f72555423e79882db1dc9421e3af96ee9d8f1dec3d98ec711b541feb2296469fe75b5c6584fa186121682711ce232be20bb2772d3cb1dca421c27b907e98df31bc38e871f165d3b9628184f1211d12f677284bd1949308e5e185f3123d2ee6aed93d8923f308ca578441088a2ee2314c09301ae18a241fc91f107d3216389974d0e1912f625e84c119093b9625f84c118e53b6e15494f71c61298e14b8a6314cd38d638b96349bfb1b9c57043f987f21c6438b8c849b4f13bc8374cc989f213cc8364c21984258fa555caab0e321c7456a4c218df21bdc56a4b5d8e3a1c5c5ec4b338dde1c0c70e84ff20e927863af970a939f05249c3898982120cba4c2cd13095a139c2748e3e8f3f0e1ca6987e10f3d25f62769383259e0394b5f496b81a20a62471c0e1019e0dea450d4fd24561082443c597139d1e7e3b185a129a51c560c88f948db737f41aa975d0bd51946b3694ba8c531a3cba490e10e6d168629387128a43334456b848d8be23292223ce6b07c110c6296865087f3322c38e8ce487ef0a4c1f043ab83820eaa1fac7a3091a57e21f0c3e107cb1c6c38c871716650f86a97871d0e3e2cd21d5c4511b4d0c969da871b0e3e3392186cb650e2e2d7214cc30d002d0a5e38d871f15a90a263b1801683cf08942f2414d97fa1e320a4cced0106014c1d8404387ea010c218876f0292566436d83850f120b041f283db010605dc14080cb28fe1a3ca5d4149808610c44c296f3006e00d40a4824329f20534a5a916105b60b4c1608499091e1a2c3d185a103ea4674a7d922d272505264c296f3004600d40218431270e308404180d1019e0de424c848f0f4611940fb888703923e8490f801680ef132c355404388621dbc021863112d5010e03b878907ea56cc3b780432b32379456787bb27820f8416a83f903ce11d203bc3f51b220fd4218807702920a641e988e3131242d4a5a92ab2dda1294142c75f252d05264c2807722c2052403b41a7adda0a1414b96ea82930fd421896f305164b5c1b988a1006e00d42da875f0e2901de0a49437088e0fd40a4829d006e10c485a807704860eac0d382931f020b920d3c3f50292111c2188243046e3b6c12383712296039c3af95af0af65bba03bc44707ea052414e8023006a10c485a8077091e126466487a3034e4b1c9b581f508ca53ec0688629015d069e01b814d0756300ca9d4077888e0fd40a4829d004600d421890b500ee0a241fb814d296a069c192932487ef0fd41d58371052625f203bc14913c2111c1fa8149053a1a14218814d05aa452c3af96ef00ee1aaa1d5c0350f0a5cb20a4c521088e0fd4218814907ee0eb41d5814502b205543cf921f159e0554218876f0f020fe43b381d1220621123cfc43107ea05241d6815502b214843cf89d119924244867856f1dc933268a6848e93a338d44f3479f88620fd40a483ad02aa051429084470a4a0fe40f38ff28a4b1dbc38196a32de50526a1083f502921e7c1c4838707161d7c3b28521088e0fd421896f30e2a0e944e883f9046e091c76d85251baa3fca292c7bb09221d8c8ce8525095a5d42292c0230ec61d7c3b295230bd623c432a862b0a4a50724e8d29709d2))) (q (ReplayFast.packedGroup 6 0xa4c96686e50f1a230c85188c510be010416f8c5908720efc38d83af2af64c5498889c70e46117c38c8628875f2be41d783c708bd0ebe57c8fa5162e4274581438b8086036c1fd838b0bfe2a8a1c5c04301b60194b428bfd05264b34372878d1186428c0208c590d062ccc16f83fb07ee10e41df83af0eca1d7c1c5842b2af64c444e38e3f01c615fc0bd85ea87ef010c06d83fd00ca5a145fe8293259a1b943c688c32146010416f8c5900c20efc0a283f728364c54215c71b15f2584a1fbd4f7138e0a2e391827d9846117a020c06518b20a4c06d83fd05160104343827d16c60fdc2648721191509f6343806501b60fec13e8ae3077e17dc658427d8086036c1fd806518b20a4c020842b0d060e1c13e86872d0a2ff496686e50f1a208c46190a3051627441fb84c9094e271c391872122ba2f624e8c061160a457439189c7028a53da411c5ff153d1a1e38d804301b60ff4032968518b20a2c149804108561a0c1c3827d07f64b3437288230e322cdc343948c92e71c6c5b0482380c223ac411814500721324467c71b0e322ce2411cbfd0f1a230c8518061070e10ac4758823119e117c38d915d087a108438c812315f6132401c48cf97fa208c3c688cd10e201841c3842b0e46271ca7b8123084210f4930482380c20e1c21588eb1046117c21e8421024600e42658a9690471c9438d8b2689e71c7c62e44b7ac5e33aa255c441088a2f0221bd56f19cd0fde1c3842b1462036c02183a902aa0514a6a921f04f90eb638f8b4485170e1c021828b060606f41b693a484fb337c18582ad0493107c231841f043a10920f9cfd31c363c944a18f9c83171c7c5a04065955e18c421c80db07fa062c377870307f6010c1cc8065270e0b7416b82cb071207cc95e81f900820ebc11c824908ba4ce404180572ad23a645968fd520de409c7f78ebf0636094c467827c83e74e1c1c487030ede0e8c0ac815521d63ffc04195fb0196034ca42908f03e62cb44b983ad09d907ce0aa8145243e0e2466f83f729a9019655780db07fa062c38180430956019421b828b052207cc4e889e1115d10de21c87030ede01041d7876303e62ccc45786692636208a032c439155e18c4255940301b60ff40c587030ede019414583af0ec6279c334877126363c2496795ef1b81019621c8aaf0c6212aca01804301b60ff40c586ef0e0601941408291096e5ca422e8b2d09e64a9c21b44b793ce1dc434784b680cb1bbc381804108ba2cb427984370ade0192255c0db07fa062c3818043075205640aa81451772536445b84d50956149c47087131c7e423c84d857305d25c9c94a4bb9828a055406d83fd03161c0c4c289e7096e1dc2599d2cf24621c324f0c0db03162abc4f0895509a92786518862f0b2614fc71f95eb0eb65c324e8c95523c107ce22e8b2d03e62cca25bd2cf0ade38fa21bce1d20de141c83c418b955e036c1fd818b05c60b5c165863108724e1c21b81fb075e500c11c82492bfa4b7a21bc63108724e1c3b7805321d60e8c7ff8159028a020c0fb866f086e208c45b910b21b110de8a28ee521e24afc2e992b2871310dc197418b87120a2c21c84b7075e1d7c0208aaf0c62500c0c589e126fe274498a931b047257a24f0c389051610e425b80db0082062c16f931513a3573c26a44b7831612dc06d4389a5ee062c26a89e117722abc31884390ede1a245a889d121c20e24a2c84da93a3010414889d093c3036c0ac876f02aa0e8c1d48bb9031622dc4f094d89773062c55786310872036c16c84b7280601041d78bb92e1e0f825dcc631071213525a8d1e30cd24af21c4c38b07121d8c21c9403190a14a45a844b78ede0e8c0ac8155028a536401896a283172abc0c5828b177212dc21c83af0ebe18c43b7937f13ce19a4784931b0b3512de0c5828b177210e41d78aaf0c62500c14580db05be0b3421c832f2696029ca69971309d21c2425b4bb98316036c1d1828b0ede1a245028c050ee231eca6a92ad095a2ee263dc68905624a7a602ca0502aa0e8c3b782df26960c04bad479f82224abca15837a80cb10e41d78631280601943cf931323864af2032c0650152420a0c5c0db07fa55a41fd818a97731b543864297865e0b14b84418b864a52342ff82968303062c0c08dc296a310e45dc805d2afd2abe06d83fd07f63942279d71f09e6385c280906a89e714342798e1881b710e406d49ff96a2273e38f871716a5261634883a492fb540c1bd496babb219c2354d0eb139d18a63148449088a3012314cbb708822f12292d28f0aa10e96314921e83e74b3c4be84b103bb139c71f4149a83a2abcabf40db8a4a0e948718a31070e38a402181dd05264b5cb7995d701b637b438186ef0d5223840f98149290a410a0f9d0e3070e0a04725829105da387c0f94525874a0e1c21e841f061253fc871829114625bcc06d82811c9638a402181dd290e0a4c96b95d70ede37b438186ef0d52238426a81f32d260eb4b9241f3a5ae010c0f9837b01a6388a1d6d3610cdd0e960ee946f12d60e949558291075a0514018804305264b5c22e80db0a4a1bbcb8c43b18c8e0a921d2c7632cda5bcc011875f0eca077431889ff074a52d41d887650ebe1d8cb3689852de50e961d2828b17730e2cabf879f283a2abe05780cf21491aa606d80430d51273eb49867692d7593cb7947dd95c2) (q (ReplayFast.packedGroup 6 0x2bd4203958306ea390a00dc76b146201040b0910911d60aa400d8afb078f2f345f18b6d29162f042fb8b310f1a2a1409a88c50d82217ca3981b322e630020b0c40f05520584475868308760f1c4f08b78881f1e2c020816100560f1c34182a908760fb4178864b1462103c5c7837f0eee1e34462885f0f16308c2068866881f058401583c70d060aa421d83ed05fa0dcc7e280cd2622271c39b919d164a090cac343c782c2192c1e3878b232d0f1e0b088eb0ca50586207864b0eee28c43c587bf0f1a11fc31a8161078e36d409a898a88ff28c43bb878b0f1a23344388c572a0e3374b01940c881f10d41548683081e19347de8b1f22d22c341f180e501a6038ca00941b239e4dd431a9589224e57e41fa807308fd1936207864b05521a0c4758fbd22d2039400b830b2d062c9cb914475838a50c2207ca31008210d4154876b273e11d47de8b1f0c9a18ac3bb878d168a36d409a94310366103c3bb878d119e231442f91b51115103e3bb878d081e230a326cfbd086a1a0c154910528360a6406880e506e2518400384a729ee558402b92c708ff122c17244758ed610d49cf862b055223ac0e4883f285e5014a328b772ebe11c423a847f1f0257e4aa082e48c97192c3b586310eee0104518878b11d60aa4341802b1f622b843c688c310a62abc7de916916662de46118b6f06fe19348564b799f525b8a5b7c78b1846482439a864d21192abe51887770c9618c43c688cd10e21dac21d8fb11b920bf457082a911d601043c58aaf220a2bd42039583152e5874b8b4af58c6209145c4814b07612abeb9e96e28c971dac88486830552192c020878b155e3ef458f916907c60394069941b06f6449420395c8955f1dac884878b0d060aa4325842f16f63ef4882916901ca034c1bd937505521a0c7de8b3322d22c7c3b591090c62193455785e3156206540cb82e48c9701043b5910911d60aa400d877714621e2c3c688c510920f1c88f813526162dba1e3ca310eee1e3446190a3118a217c0208fbd16f2192c1e38af496f32ed41e38b78971318c47848e4296f70aa426984cb11d65014a5f8b778d06337c7de8b1e96df1dac47582a90036442434186311f7a2c7c882941b05320344072950328c24dd4a7b805705ca101c122807d03e2186433843c79d4a0f1c8f5464b96f62ddc6c68b6e80374424318842f039220fca1794090036192c9c746538ca63fd4315843b0862390cab382fd064d2d165a28b8915e12bee38d871915f52d1638c871b15cd2cc68a08deb07022f02597c5f917e12cb62fc8b9e964f1c6ca834b25a20a1a0c5998aae963f1a0c84d8f81055a005a557c68322d2038c0bd8aaf0bc615fc4e34b17885a0c0c1f648b5916a4a321b2c33708d20d9258ac7852059103e44586c1081e32343908b64961b45a41f180e504d2005a485c5f312152c0e12987ef00cd2be6417916895c30c046e44ab18f5a07ec12287be955f45a4afa80e3282d2a8e3de96c2901348e44044a6b8e3e2bea518c6e525991f4610787d09117222c5868719163128b638b8c3c93c30c041f649d1a2aa4654a2749bd8a46039a4c8c1fd1e452596439941c8e631cc401c490b921631c43908b4092171c6c38c8b2e91171c8438d8c16904731fc63985f115611cd63bb838312c91b06582872117b11a1e3b191a88c8b1c7463846298e3a1c5c60b45c3828a2cdc38c8b6283171c5c0c5443989a21aaa1fdc0cb01050f8e14c80e522d10e966198ce887470abc1598298870b32942f88cd085270e8c8c342918e1e1c443478530828b1c8438d8c8a808305143228040828b0514149804107c60e1495542819bc2321a0aad21f21c200e20a2c04107f656cc020838507f6010c3b781450f0e0adc9ab83d704421a243b390fd265e175c371873529c65c1a0a2c041070a0fec3b781451462438c14082910ca21a3cb79414580820fec0a24065937a01920a2c3e1070a4aac140930102aa051421c88ef074a4384b6344f3abfa1c3a255c57f1c7d10e621c80430c6e42d48a6442b8e2e273c38f85ef16810ff61fe87170e3e2c621fecb150e3630ba1fdc3e300810f4e1e9871b09e50f4e594871716490efe6168bbd17910ebe38e871f16610e2631b8529145a390a142c5f91661036e38e871f163d019690f96ba8083019406d83fd07f60a140208ae1077e17d4657426d8d0609b4ba941f3a9da4744436872310be242cac54041850a036c1fd80410bfe2b8a020c04301b60ff4032968517fa0a4c96686e50f1a233443888c510be0a140208c590d062ccc17182df11d60fec41184ab08be235439185692b16271c17884a708720efcb1893110e560e248e2846b0452081407c81f32836135c14c96a728665564070862b267107ce21c84ab08ba14cc4c886370a7e1efc0fb8657036653f40f993071ba226ac2c8438b830e11b2142c0db07fa0a14032968518b20a4c96682df07f60efc3418b3308720e2cabd83d32622271c71f80e30afe505a1c5c71b2e890a16021804100ca5a1462c86831666036c14992cd05be1b941fe83fb17fa1e34462885f11160e2c1d78439077e10acabd83d326964c5498880a705e2135c4e38e3f295a12a42bf949f0b860a1436045c38746170ca48442ba59a1b945fe878d119a21c41fb8363184611aa1fbca6b0bee2d121d7c38b0086036c032968517fa) (ReplayFast.packedGroup 6 0x52ccb0c87a10f4a388c0a792dd2bfe2ac40fa87611f8e087c54d4e2382c20914b0c87a51bd6264ca59863904961e2c37b85f3075a3e9c802872319bb10f47288c22982f050471481a9039e07d24efc76d074e3d0c4ef86691c0252e49f080950a5252fc13f89e18d2227824efc3a7087601044ef931b1c46051ca5f884317e70c04ada4bb9853e097491b4a9ba1b21c3438980a31b892a3e0e284249503546c0fa44ab89561c320b0c0410dee0582215c52700710586215824b177202b4187853317e617fc2fc8a9b1c9e05845408735151d2fce2158e34977310ac2ff85f90e3e2982215c17d0a661a4c21580ad1c9e2fcc0a78bb897e710ec125878b17e639743df8c1719b92fce3b98bf29cbb092c3c688c51186233442488710e2e5c04b81932b2baa1a546288c0d188e1694aba4e4f861e04ec3e682d105aa0b4c727442ba24a10aa6dac42f1b861d846da4e5b9bd638a46fa4e5191c230ba727ce13116a3ada125c04104950a9631592a90549387e0568fc50c6e10d470f952684971bdc12549bd8d1226f2725c0e50a462be4b5f4e29838a05040fa4dbf8c6e10d424195f9028253ea57cc5230ae65aa2125c24b1b7e1ef457c8435251536fe12591250e2e36fa711c15728a538760918c6a84971a4c57c824b1c4638725f9c77717e5388e21a8637048651ec70fc247046e02b41b98fc51bf60bf40738523294252e4aae88e1272d387657c824b015a18dcafc8e1d236e0dcc6fd4e1d95f2092c05686371c392bde57b813a9c3b10d41b98fc5091e0ffca934df591c21c3c1858038937b57f44de4deb8296514a6e8c4350ec6544c348868f002a44646e8806109053746348868f0ec618dc9e280150e1615426e1c529291126f6387870d061226f26dac6370a524f4c6e781c90396566a6d7c52927a636bcafe8e3e8497092c2154daf8c6e14a40e1862084972be431b8daf015a092c21a96912a4e3f126d7c5f303152c3e2f98b0e9287250c69d451b8f16464c28d4da7a1ee396cabe4af9965e4704462843519be0dcc42f869316ba266409b826f037a2be41934c2f985e44626cdd4fd02f60e54ac04cdf8d260f825f9c5f917e524be3de892e906f12e434e47358eee1e344618853118a217c77a843f2ae2427439a964d0fa6513c0bf80f9106e206c4ae4cc9885a0c0c0de87cd0b42023c0559405280e0f7459c4c878e2e2e6262cc7cd17ce02aca024c578156136a619c303049130be185940696131dcc3bb8b0895e31c5c38f8af096131c7c5844c2d8e4656125bbc52905e64bcc3b08b76982f44743ab875527a64bf439194bc95f30bc457c4c0587262542600c38d17cf4b2c9ad81bc97bf10f41ad87d297b72154424869726552f6638d8aea97ab03e49fc4b8793322e1a5e4c5f3291d2b9e38f871d15cd2e1e5d38719170d2be657c8b2e81330d5c04c49518d22337a346c8eb12a10ae634682b8978b1a3c7d045a18d1e16821d3c5af074d099e0208266977b500cb6e4bb9887639725dbc34d2bc92ed602092329713082c8e440998afa026205ac04b01692dee2179216854b11fc1524b77a4e2373a5b7c0e528c12da606993649673040ca384b3183f6048ca7d4b2f8e3a1c5c6464b2785e6515c2984b258eee2f9a58fc76d2c112be65ae871723d647da57bc30325e6595c87f85792bc52b8618192d314f657f400b49998e3a469a42dcaef0e422e1a360d319133111fe04880950c410f8e33d936883df3ef400d41ad88fe2ce20b6d4f72d9d006e0b68b0d003505b63c583e3159e1e2c96682a90d061b041f187bf003605b421d802b1b925b84ba182fd22d2216c1f794b70592542416781eb03de06c20b6c01b02e61e2496683ef05521a0c3b58b1f071a547c8c382cf035904ce217838d038a05040b690a702650f8e00d8b0d07c5242e9eb867687c72be4154801b0082242c1f18ae10c625b8434182a9166644145928c6b0cce2bda1f1c6831666506c9a983e2921700ac4854af788761a0c475863126a63a1cabf876515ed2c968828c6b16492be6341801b0552091457c4b25a20a10ec3418631257a07d4053931109ae271c71f84a901c615fca684b1fa83644141f783a305320394a818e3f05ca01fca7b4af98f1205cc9de8af8961b23ac15494c115c92bee1578cde95ef1dac355805d29752b462fc8ad095eb16ac265955115c92b462ff8ad095cb134c265974080ef4be4b06817318724b6403b4aaf8c6a007c0ab957e94e31bf4b0042b9871e0ae2484c8c100721d9427485ea919f16ac3c481732879219e0b981aa8d83006c34186c10552132c26988eb2e7d052621a81488d83103c34182a900361e2c7de83e916662b3c0b9960b0bc616ccaa394e91b36271a326c2372b4911fe390871916c9103e3b5910886ef10ec72783732b06090c1bb970482c344942fc8a708037058400d8b2f0e3217e45ea401b80360aa426984cb11d6103c57094be881f006c5bd8161224a103c23f864b826a255223fc04114623ef45fe878d118a11fc4848af688ff1c6c572440f8bfe2a1200dc16100362f7a1e3cafb0d81006e34182a902c20104518876b2212006c20783c708fe10ec1f682f10e322f145b48bb7222a2f6a23fc40f00360aa43418fbd28360f8a207c16100562bec2f98be280371dac88482a911d601043c5801b0876372457082fd220a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b1428d801b159516062ea85810bae51ac55a45d58bb61754a35851b0bb20b241638f208bb3119c29a82cf122514d682190691d6e408c2ec8fd08a37010428d85352b7a1a8c82f85371d6d323638d8c8c8e7b0b241d6472f9f860e3439787bd0e16113410494251d8a2b3a397cfc308521c241f48309261e113424984910f960de42ef842907d211342488493261e10241d981d7075a3f041648d7f1af635e46b88d7d0e7a112e1a2856908961ebc397508d848e039a843c4ab0c390eb63c483ac81eb045c07a4127a8a602a40938550a10708949a05079a24243da83ac6ff187141ce3bf93f4a0e31dec1dc94a7226141be1bf84452885419e38095baa09f16ac3c0944d28d6132caaf8d129cb70dcc1478e5aa04f0a1c0f7500f8dfe56521fdc01d07f540168d9971685370a6c1438038844f08ec1134fbb9f7605ea720c25f1c813fbe037808d0abe1fca7eac3351b3938460fd81f702465732706c5e70bc616cc8794dcf9c1a38443018dd69b8721cc12ec25d00820a7a54dd3030ec60bca0e5c42f0c5614a46e18dcf03961d5c3b090c715353f4e9358b6f1c793f262168683260a0c0c7da85a1280e50141ac8c329f8b1a0c13c93d30a520bf479394b89f5f053c874824525793eae55a86470c4a54427d4c2c305513e860c7928c9f3b15ec61c90ed27e1373617e832c9b6f36dc0c781831b9936f60fd8dbd03f13e6600f93309f2b444c29842938ede0a4a7c3c24121213ac67588da309f63ad27c2c32f07c13e069c395cd21d652627b9c7a50f4601f40fc82132b953c9e2b987368ba318cc2e84f25851e577276ccdf900353afeb1c8a689d5b1e8c9bc46e391761b8a752c81f08bd397603682569cab020c03996b89c571c04a1647359f0e3eac7d787411f090cee2bb865484af095c19d8e2a8c9b10ec72a4077819a1e247b991af0c9a05cc42680770d0653047cc8b3300ba135ca7b85b5095617aa326c373051e3dcc066876b2bba0abc159864d1fea029c72196db0e6a4ba41e794ba9b7b084c6de4e5ba62a07ba66ec5731c7d172631696b52142132c2e44839872220e2570c2db0d551e663dc87988f371e0c3cd4a7195e61c6c5d9469b8d06005a313ccdd127901de49e80770c4e1a6a3c3c6fd0d024fcc15b952d0afa1e1c57092028f0f0adc34087870ed61bf487e952d2d8a29c2728c68327a5393e2ba8dc09b3f1e0c37d8d9f27461a043b482b7273243f471ac4a52d95388e35286a700c652ea70ec4c909a253226d8d4f70a9d369ea81974a9a8b07641954d378a5e12ac15245dda88e036406b80d5012a02442ee87a30f4a486cb3a920c99bb16ac85492928a4b14942cb4ae188aa05e41ea4457871a4b2c981845718462b841ba958c98471a3c0e2921f1086029c3e64c17a1fa00e2104c38d089a10a41044bc983a60caa4efc38f13bd2d4631a8157285e1732587c38f055e437c9b6929c961313045c14afb8a4e52822e8c3a7297e133c0ab85d089b3496426c85cc95632ecc3738bae952f10d41218dea951b0e349654a7d8d1e47d251fd0992e8e33624efc27f2549264629196be92fb148c22c484d871e21324a8c38d15f5031eba487130af2031a4a1c37b21965892477c301054920e62db91fc8e6b1e24b6d943d0b6a00e234dd2f92c1a15ec4678d37043252dc16095c08987029c5574055856e05cca5b951f21563b648dd805488f7007401884db2aad0eb62268db08517007c0e38141283908d614583090a4608d2145c42f0c6e396a13ec05709b506be26d94d928a5065e424885f1b4d058626d95528133058434980990876277c04c80ad061e01040b086570a66092c0cb8a9717921bdc2f985ff14fa393c39a8a8c833b02b421d8637263638740fb419782c223bc04c80ad087618dc299869302fa09146f5931b03ee050437b8e4f147e3c9c0e7821f2b5e178c8f094a10a4e4b3c4218c7b0071026604c86930bfe298a04cc161156202643b6814f2bfe43a45a8409982c2091431b80990f4a10bc33886390be6092c3c583ad1846401204cc69302c22ac42f986f70b2a0914020824b0f1637ac04c8bb9053e097429490b708de0944348825f0e1e25f43918197033a0b5c3b892cf22be0eb4124827c833b403c8278eb72046130c41c419791de09143c5870305b20b6cafe8171035d02660b082451bd6092c4778693156217cc37b85950cae18dc34d847b1286431c1d68099257a05040d18197243e178c4be91e105d21544293940b259d026632b82451286431c6f588ef0b261e2c2a080990596067486b95af1c7e1c344608951051502668f18541147e09146f585950c6e305c3b8921f12fa1c3404c82e8928700246aa8d451a62068c0cb89431a1d11ee0b082451bd6092c3498ab10be623bc37b85950c6e1e2c381847b05c62c241d6878d147e33744628c171c46217c95f870f1bea11bc1788c2303ee06cc208871f161d1a6e0b08ab10dee09140be86570a6626446be8fd11f2a431c83382050d363adc02380ed24ed1a6e8f1869a932305841228deb049623bc3498ab10be616540be86570c6e1e2c381847b12fa0eb451f8cdd1c46238495f870f09b611bc95e81f702824c9c6fa9051184642942618f891d5a3f244c84e238d8e47ecafe4cdd82c2092c47785950f1618e432790052bfa3372558c161048a092c31b878b0d26) (ReplayFast.packedGroup 6 0x3f9c2818fe10a2237c402b84f71fc6129406594c9280a041c7ba865f021219bc232848f077e3f7a2c8c10f1fce156c04380e90b22515429985370c0217a47f24465819e0344065940529921192087c10f1fda042c6f88a538a16145427f8fe11fd605a47f1410f821e3f840858a458a1637c2502c41b1fb5043e0858df1021e25ce27f8fe2821f04447ee8339021637c40828e89007a021c0878f75032225cc2ed8f11140a158c7f2853f216e191c2cb4a05840203a48eb4973821637c40878f75032204447ee833900d20414744808701d23fa432d85692e5d244e69887ac91df23bc966477d8efa111439293aa91df14a47e948d58ed642ba419c529297210d46da9505096e15cc0568e990d5a4e7c41982791c7e0c043c288d52666010c1cb48d58a5247a4a5c80ad262a3fd41fa92151b5d20ce3b1875b0d221c1c99995b4896f02b474c86ad0a524f4c9f287110ec21d8c3aa875b05fa481425b9333065d1e1e0fc82f123c9113e0e48303089d1cf60208b90882743dc423919f070210ecada931505e20d6c2099029036608a4b0a472f887e0a2238ac28f03dd1b9e40f88d48d77236411481968d5b071c2dd92048d371e0ca4e465184fe0a922ecc43b065e0c9c05388ee8b3b029c197458184de28c229ac36324ad146e73896cb0d5912de31b94b9242a187224ec43b093a585498d8123096e1a0c7da88eb05362fcc01c44b789922bea24ec43b0c6e12743b587ad235e46443df449d91d618dc3b5843b0f5a02b43348dc91cd60bf497044958c66536a227d5331b95027604e8c3519d61c6c5b08717005633821b7c7a308760284b2a8f0885130a2409a90f7108e21248cf886d2b5a497a144c637015a10ec98d81f90452490a04eccef093a0274632836f2372526c424886d05110dbe1b7809d18ca113c5b0836319d5113e675836f04de0d6c35d436f813a3194220846b264221b4137885f24be0bc418c8b612b6a1602144c09d18ca47341ad839905e20c545b0843b05120c9c95c8c89013a31942208baf108e21248cf886d24be473417883150e3a2d846e48ce085f71104056828910da212442f90f722ae55f2144d4ed239a08a41ad9615262a06cc5df409d889e12dc61a85d908660a2417d836f08462f24675844f0bb20a241b7809d19ae12dc61a82fb1bf632242c684330846072466280e501a21674a6e87630eca0384020848f092a33bc32a87a30c760cac0ec91690b9e3bec1ff962719550a262ec84b7186a113c96583030511113e25b8c350bb2113c28d8ce106061a6a25bccef096e14d4655840f19ae44942fd8adc8a6b12dc2ec8535198a33ac7e286508a6b14d45fd8449096e1b9c66b955b11b2217c44991eb205e0bc428b926a8dcf103c25b46bba62a194638c8c888bb325cc675458199121c64675453580ee12da28dc71719d512760208bae892f30cc9658359292912464aa9147179d121629f90b70c86491c26a95e122164c2a229c0f322cd0f465e1809916150f3e50295fc879709149c3435786ae426c00b43ad9906279a160cc8f18322e2ca4d8c3e857b48440d582ad80ba023c908854923c605040a784d525d23df214cc6192b6109965cf86e71735091e15682650491082638d8a5283af2ac45d441498eea50a495d41278f16207c125840680ef049c47596af07d201da093ccd30d0623ac3b596af003205243c494c103ae5b2c2da81271c61052634188eb07d20064419884d0f0e0a62093c8eb19a65abc0eb96cb096a0b0c47583e90f0e1dac09383d507d223ac3c386830ed649bc0a441d7961a2b3a0a4d4c10d0623ac3b5878907d2010400c8037004616d4a1a81d7079e082479281551db638c416a8fd90a5e125c0a442098d061dac25a8f7d1c61075e011803711d61dac0eb8a51094a4a420ebc8eb2db61e241f481d7006e049c52883d5094a3ea20ebc0392992520a093c4530d060fa400c8037286a0a641e58f2480eb046400dc6031135006622683e9093a4c3410480192d9a1bba00cc0190c6e4c3c0e2872f07d210a41c6967d261a3f0c184830b089a0824233801b0922123c3d081d30f12153c2a88f272666271c38185348037006431b872f07d210a41c680411f860c2c22694250f120eb41648d7d090a374432881270ecd0066214838d2cfa0fa49868fc306161aec22680190926123c3d0807507c21a0c00d82d51c4501d6104838d085211347e1930f0d7659f41858309261a0fa439781c500325acc24784930f421e8c03a81d7138e3c9c51f873d20c5075e104838d085211347e1930f0d7659f4185930d07d2071400c96b309261e843d18075089a0fa42478041071a1aec1049425148a0eb41e882c9057a384c7e887151d7d01d6372807525221bba03ad37503f6018490f865080334c3c0e280190e5e0fa4214838d2cfa4c347e183090d7611341048243048e07440e981d7075a3e8c3c4851b00ea5b344c595ab0e3e148203ac4670bb2244c24887a10b0201d416182c120b1160651f903f0b023ad2489c2c91afa12122eccf27217a17562b785d48a373f0c184872f261a1aec28d8f27138e0f822ead0dd0e19146e40f83e9075a4c3c0e9844d08ce146c81f8eb520c60b0c16485819f9e583c810451b871a090c35d8fc304121134185930d07d21cbc98781d103a60eb418482471f46291440f85810e0e)) (q (ReplayFast.packedGroup 6 0x14773811501d2045c10787c929ea0cc44018fa30fca027c7ba47e99be214f42c8853f0429164696784a701d217a4a8c891924a2135c26a8fe700c657440f78a3e8a7b03a42888fe7216e14fc30c9519294514eeb5b81ce88170014773956d10061f9429d809e86cb00149948ee6832b00147738119022a065491f8df1045e3f82156c0e922fa15b40028ee71022483c1568fdd23e60d2c20542ad800a3b9c08c81ff102206e4300811501f208c485b8fe10282196c7f485db161908ce08a834d06b23f740848fde845f129c02b8980832b001477381ff12023f9c0a08f011fd2176c4b9414183fe001477381191e2205046f891230a1620447f081b90c0242da0a0c229000a06ac7888ee7023204549088fe1247e04763fd91652001042607c822e819303a4049927f1fd2001477381151ca615cc7ba8f9701f208147a086030462579cac7403d822a03a4b08846906ca3a24119830f000e235c40a4005807a3f8420b803d1fc229140028e8903b23d040f68059019203a4084856f01060654788859b023a195c6ac85411fca431c7f486030ac2226a084cfe3007a01262788fe0807b001474481e31eea07647a080e9007a152477e89731be20ab4170853d1fba166c78880f90ae2047478b8fe8807b3f9c45180051d12078c02c808f019203a42528b611be219bc0418c39029e0504b9891e0800b00146f88b610b223d040ed80491eea00146f880c901d200f477e8972807b00f40758d590a66026c86387e902123fa22c8c0491eea00146f8803d01d6025c06486310cae045407481b3206a07dc40b87a50fca026c299896b0c6219da024c0051be201247f080c903a23d04a8c8215048a03ac0348657022a199485b8fe91fca13fc5c486031fc60cc447d856f25c108565658fe6800b16440028fe7019201247f080e9012e18c411486770f4a07dc10a88a389ee3f8a10ac061156a053c0414005819201247f08ab10cae045429e921121d63c440a78f7512ba206440280051fc62ad410a400580923f8429e8f11022a032432b8ab121d63dd44ae88170fca20644028815040201ac908814f01d236440438165000a3c8c04d830f0a6655842538fe50b36157c072857311460dec7f683391fb92ac607880ed1fce3dd412292108093012407580ed1be216468758f74809312e406480491e22142c6f891b30319012602485910fd213c473c809b1fc63f9c299856f01d2166a2c8c0c90cae0454873881b200225742c88f408d970cc407346c18afe039a0c6c12100a6065455840c981923f840c68a4485d70dfcb73911e831b06341758acf01d206543608fe7219a488c2f146c181921a862818fe085d70bac0648fe101d2433420bc5031fcd0bae0648fe1031a03a47f4937d2b721e043d182eb1be243ac0298083032a0b6c7ba85e30bca435c355865b21aa16d4aa986c085d70324087c50b1fc103260648fe3021e0a7627f8df0821f032403080e9010606542f180c91fc6043c07490cc8193063403084a509ae18dc499818d00c2478425280e91ab2032414e86a1024a43b40718e4e853b03a40a09563031a01848f0829d0d3e0baa14ec06123c2356409286a70d962cca064c18d00c24784252829d09ae127456e8f41011214cc08a803902ba38d445b81691fda105c875819505c23dd43808f9d1e223f74a0692231fd201ac19c80c91fcd105e71a82510d2637c420b89f316c1105e6f88fb30a663f7420b8e890a922d862888fe695bb063455ac06123c2024409184a509ae18dc0ec97312c5106360c68fe701d2140c2888fe11be217142e3814f1ca9208e8008f108dd31ba4b1d8ad68dd31ba46fe418d831a165a29ec195242108568008f40831b053c0749733242237c427f90bf1fc50456074817d031a3dd429e8fe7022a37c4baa818f042a3b9c0c987891046093c89b8acf0b5645ec8484823831a3dd429e8fe7022a37c40c78ee703ca2d8208ac18d1eea14f47f3882302fa48447f080e904722ad477381831e220fec041801f004605ec58690bb0ade4b8456e811529012b7629e8fe7031a05f49088fe11eea208c55a913501d233b47d98ded161a15bc3358add1d12356417091c31fba42cc18d948c961b13c47f148238a7a3f9c0be88232d263b9a411c53d1fce05f49088fe1031a3dd4074813503063c4410a8a11161a1e8c31b88231fca492c8be482395ba3a240be853923264df44114b0d8a7a3f9c0be9211026a06347ba81831e2228440748215275e456c56e81f929fa44dc5674add831a3dd40f18ee7161a2b725b0cd590cd114f629e818d1eea078c7738add0a7a2c360be938695f7143c7f54add831e37c229ec53d1fc205f40748073159714446f8453d9d1203c40be80e90a7a13bc28385051fc637c47f582db01060b847d980231fba0c6c6dc88fd0fd63fb43e783391dad0636565818d1dcd2b2e0c88df1156b05f40749562956301040ae48d79fca0234a67459183a23dd2232c5db1e21043e27b8fe68213206c78040e9821e3f9c0698d590a22140c27b850f1be23f847f18feb021203fc08384a502d23f747448f751fda1d0432f833901d23fa4232820511ae16442eb806b1e2103a60878fe70a2237c40848fdd09ee3f8c2878feb0a063f840b48fed067215740838f750cbe03fc744808701d2176c788806b030e08048b34465821e) (q (ReplayFast.packedGroup 6 0x3e47f38e891fba023c05c822303564e1a005c0051dce047474480ed013e3f7c1a282031fd200ec7f2808d001637c403484ff0fe63f8c89184648017047474480051dce03b40058fe1013e3f7c1a282031fd208a401d8fe5011a04540748057010606ac2ed8fe300de13f43f891671fd61f9432b82db0186489a08ec00b1fc23fa411480e91ab206546f880971fce15c48f1854902390656074851109fe3f9c7f181418a923bf208ec43b218e1662005c03b1fca001477381150b82142c6f8811d001601bc7f181411d12037e28480df1fd5050629c8dfe823b00ec7f2808d013e3f7c10183450a1637c40028ee709e214247f18feb01be3a2407685392cc61fc206fcfe9045200149c385db2c95027e06f8fe1148a001477380df1fc217047f4803b1fca0454074809f1fda274c93f8e89012214e46ff81191e81027e00280df1fd20894074809f0ae24d04114811d2502024404781f0823b00ec7f28fdb1fc203a47ee811d05b63ecc996883b110647fc464411d9fc214247f540df9fd2027c114800501be37c490881ab0bb63f8c08e84fd1fd5047611280e90ae24d047ed82db05c23ecc7ee8255000a3b9c0748ee1243a3a2206fcfe9044a03a404f857126823f6c01d8fe5011a0014773811501e613fc5298fe31fda176c19f94e11e21027e7f38acb00f63a247f38fe90452025e00284f7270e3f8c022c5db035500ee00280451d12085402880df00763f842a286a08077037c2568575012e3d0401d8fe9041600147738119008a3a2408a923f0ff620340dc8601013e14c206fcfe3008a3a24278853d1fc100ee0228e89007615147f0809f8a82105a01dc0451d12027c7f0803b2a82291201dc09f1fc20114744803b00a2291201dc09f1fc200ec0028ee7012e3d0408c80451d12045491f87fb01be3dd40f5811c81bf001477380971e82046408a923f0ffe07fc43c8fe701be088c0a0411d88763d0404a800501d2356436987ad0bbe0bf47ed92891fbe49fc240870f2e92480422e409f808a14f4744403b812e011474480051dce03a404f86150c1e00ec08e85c11fc215149ba805d032900ee04f860f0c2a025c0228e89000a3b9c074803b009a3f842a29375032b56fca99411d800a3b9c04b8f410232045477b809f0c0210240028ee7012e3d0408c81ba813f10242bb80971e82011474480051dce0454074931d1fc201342e0811d1eea027c2ef411d82323bdc907409f800a3b9c0228e890aee4c747f085c1009a53fc20480971e82046404a811501d20cc41848fdb027e1fec8d69289013e0bdc7ef825104aa0c3c93f8fb32b16376a04fc33108120c2417c8fda812f025c7f385030a6e3f8204bc11d0c36356407480451d12025ca7380e922fa04746ac80e9008a3a2404b8fe90a82025428b81d325523dd4102809f06d20cc4028954100720c3c17e825127ca3f6c17a939b0465027e25384ad013d04760228e890a8215b498e85e9013f2c347f040978a82186410f8299006a008c34781df214a02bc96990c7236101160028ee701d2025c022809f1eea03b4103807b1fd204747a08619043e42dc8be8fe10b82065478893f90cae23c20cac6190a76073c21792bd2495047604f8f75040e3fa40028ee700f604640ff81410446037c3ff88d3032a3f8440b90b7101e48d206fc8190559027e06f8df112e6037c6f8850b013e3f8206fc0051dce04540748d590c2612b41178fe10b8201ec85d80df0ab63c442798f41023a3b22279c689012a084c3e5864309e60c24a944643a59e0254019801f025e5d6a117c005045d184e0028b0d1fc208be117807a809303a40cc808300ae01222adc199000a3b9c08a80e91ab24b3c0418ced0bae015c7d9804124aa43542e68fe1159e17045378ab70a0609d47f38a5d087619a2103c51706d200147738045022a03a407682050cb649dc03d8533045e3f84278855b1fc5037e0028ee71ab203a42ad853f1fc217042998575022a081c7f4859f0cae184c06f8f748c27439433442078c02001477381150bb618647888f41040e3a322adc5750b350da67f282159be22d846f8810f01d2190a078c56f12e5030e7d9831b1fba030c7f5807b13e613f47f140c380f600147738045022a0b842cb8df10a6603ac9a2409b8c5a135203dc21500f63f9c16d8afa80f701ec7f5850f1fcd01ee03d8fb3000a3b9c04d81191e82024408b8f110b223f9c0788045022a03a417080731fba066418d91a31eea1fac32f8f232c221f3c06182051fbe0da47f4927f0c2501ee6f880051dce16447f380f1008a045403d87db0fca4d3c2ad8fe4813716447f3853701351a8625389230bd114de27b809f1fc5026e2c88fe701e200147738045022a3f9429b809b0fce1fb43ff8889027e14446f884f70a1e17b47f18feb21a60b840b48fdd0c271d047f645918d423f9a2adc0e9013e190cba7453d800a26e4988409f894e0014967809f2d1e14f44c58df100ae08bc26d8fe70dfa2bea04fd2cf094e02540028ee7022a03a47f4809f1e8216443f485330a7e150c2a280571fce3a24041804501e2262c04d84db0fce5cc4402816f1045027e25380e9013e17a4309855b0c863f9a2adc583000a08544c5805709ad027e9678575094e025400285330a7e150c2a28fe71d1203c42ad809f1e220854094898b00ae5cc426d409f810e) (ReplayFast.packedGroup 6 0x43e74c85ad2612076490240fb8032092a079c49d041103c6a8086a681db40ec27f8e0681d71de49d540e98d0a1aaa06fc4512741037658d8b6708822caa064d5fd2b09030e9c38e10816f127438a409f813e17cc5c9409f813e2d1405b8ba7013e1c52060c62d013e25a406081ef2366132c2ff8a7502860a1c5a240c1813e2e1a05bc999013f2cb42138ba7013225a41d38490812f1ab429488bf29720e24054921f02aa0c1c13c408f8a2e0bca03dc637087602b43c395b480eb1dd444f86bc809f207c8e088cd10e24984752404d972a075a024c0a7065500feab98e14807b326c01f803d167a1c5c8c88c98807f327401f804d00923262026cc9d007a2cf438a803d093a2cf2024c0990e3a31b2022c4411d4900fe64e803f1882327c40f80451836496c22086e7040a3a948e088cd10e211ac39d89f1007a15a44fa836a808b00f459e881f13ee0c0c5468c9f087a470475288cd0e4621c4982871108d632641ad871d027631b4052897c807f326c38b8077193100f638d8c9a807711149d5401b97863e22005c0d1069a2092002c0451be2043c0228df116c2006c074856f0b363564074801b0ade00ec7f2804902d23fb42b1800b1eea00147738533007a3c442ed8fe90b3e195c334807503aa3d0201ec0e900360504744803f007a3fa201fc0451be203ac0028ee7007e045410794f52686200a024c0451be214547f54045808a3f9c57d801b0092002c7ba80e900ae020c0cc8f11000a3b9c08b803b1fca01147f38557011a04540b482db05c23fb47d98fdd067203f43a087c92332083c1068fdb1fd23f7c2bd8f0c80931644022c01b0ade002c7ba80051ab2011486180572422066402491e125b21bf49df964f1182433cad74049a7be25548ba40458076006c2b7800b1eea03a46ac8045048a494431b855103d2493a022c00514223b9c7f085c1003600ec7f2811501d2020c9c38ced00463a24953853921aa49545528ab729421c7ca46401b80163dd47f1801b0092011200dcfe300763f94250855f00360134b4e8802809b00ec7f28fe31e22006c02684a10abe139402280051dce045c037808d022a03a437a81a1200259641d98fe91e823f7c048927f0d6a3fac16d8fb30096146444087c704aa46dc7ed404d80763f94250855f2d3a21d2022c9731be100f600590cf1ee9006e78888a31fce14cc7f1800b1eea03a400d8e89008a3fa4107803c808b1994a51403d89fe37c40028ee700763f942af806f022a03a4a7a880509fa3fac1708fdd0b363c3c2b98fec8037228c7f385331fc6002c7ba829d0796165a005c01b007a3f840058fe70cba18e4114804500d201bc6f88fe30cde143c7f582e102d23f747f6874114490116005801b1fce197407d803b1fca1584102808d022a459c00d807b1d1200f47f0805d011e002c31c800501d23564198804d1e22025c0278fed067201147ee40978036228c7f3404f894a48c40b4857d0f0a1b3c07385d7100e1d9cb55817529d6501412f8396809b006c0058fe70cba03ec102811510020014ab68ee6808b0cc400d807b1d1200f47f0805d01d235641a2833f1fbe3f6c9ae83210a9611cc1bd403d882e006e01e8fe10a1637c42788fe3244600f47f0803b1fca001477385c1001602342b082050036142c6f88a1109e23f8c2b785091fd6196c08a80e91b220b842cd8fdd294203e48b389fd136e0d8c490401b807a006c0878df080370114788800b0c7200ec0028ee7003604647a0821b013e532c0e7401b808a3c440268fdd05a63ecc06080b7007a3f84005820500763f9408a801b1fb60cfc12a8fed009e391c40d86570461006e0228f11009a3f74198803d1fc2024c00d8fed068a3f7c11088bb1619006e01d8fe50016158405c8e470436195c00d8f40809b03a419b833306723f7c7ed8fed01264882022c0c100763f9401e8fe1093e0014773804d00161584102808d022a045cab69253100621fc0228df108163a2406180971fb9030e028803b1fca0b4c7d982551fb64d742998518812f002c01d8fe5066e0ccc19c8fdf1fb63fb432d80c8808b439c3ef8364807b00f478880051dce55b44028819022a011405b895d0cae00ec7f2840b1d1215242cb4045801600f478880051dce045c01d8fe50ac20814114808d022a1f2406e80ed01e63f747448df105c20af201ec03d1be201147a080910436025a04fc09101d20cc407385731fda0d1419f8a051fbd025e034803b1fca002c2b08205011a0454074865b01e21b2c22940459be20014773803b1fca512c005403d80763f940058561000a3b9c32d803d00ea3d0201ed21100ae35640488129007a3f8c2b784a5218643b401c91250bae44a46d688b6807b002c32d803b1fca1584102808d022a03a403784fd1fd60b6c1708fb31fba03e401e91671fbe0ce49108fec801708a401d8fe51fd2002c2af85570ac63f8c7f38fed000a03a45298df1008a3f842848feb11fa176c01181ab01050116022921080173fa4114800b1fda294c6f8809f1fce01ec04b8e88813f002c7f68a531be2030c04f8fdf04063fa4114803b1fca023400280e901be3f8490881ab0446176c6e28fe31fb60cf403784fd0fee3fac3e782db05c23ecc6d28fdc81bf002c7f68a531be23fa401d8fe509e23f8c06f8e890bb6102c78840c39fd208a400280fb01da)))) (q (q (ReplayFast.packedGroup 6 0x4bc43d6814704be006c4bc8427204e2de2062c01d087616ac3b687851c7216441cb401b8f7e546400d82c10bfe0312160c45d080e04d470382c12dfa06440c98f88858303cc1e58515227e3bd4543401b88ba101c5e1801b1c0e03cc55083cb01da14541448b330a6e410a00dc45d1786381cb7e81910326006a018c5ab25e2051c089843b01262d448928635003a0b049e495bf006250241c7922b08a22694aa29512806316ac9788635224a2d4408e81470062132c25292970ebe1e1445085390e06178c2b888ae858310ec012838f094a4a5c3af95811c5a27ea143c0ad0a4a380208ed0eb010603fc0fb4113a89a449431a898b003a16ac3c08d13094a051c200912d0876024c5a8876d0a761ee4b3f8563071e41ec9b695b5023a57441b24093a24a00742d5876d012253f44dc8157028e07640898781289a179c252803920f6024a089c9b903a207640a38157012218d421d876d0f5a487c14387bf0b32122428e832b065e04ec2c084c705fa0afc16b82d90b2e044c3458e43214a038c71f9169095a121a143c9b9028e02440ab921f02b20744892801d29fa1db48d9882f05820c0c18083970072131c143945d22d10b06892801d29fa26e40e8882f163e051c0488157243e10ec0ec85ab06561c4cba49503218a4cf4b7d80290c9e0b022ccc9b9028e02440ab921f224a0074a7e85ab0b321c4c478933c8b331db421d86350f5a1efc4dc81d1003a46dc7bb4591a1be278229dc43b25164b9c782451da3a60cba00dc45d003500b6017802d0ac50f3601b83918d220c040ad438f80725014b0f431f85be0f5a0dcc1470071024e9b69284803b16ac0208561071e0e4400e851d01260254a7b8039095a58349c44093808215843b1838f0722007428e84c7071a1e2421d85ab0e1a1c4c04982fd007214ec57285c7094a582c58e8e870bce15fc0bc83cd1b8a02841608f630ec61c343898dc505e20c7c0dc42c18c8e4eda0dcc26f0afe18e4391859724360744089848f05b61e741c681b9103e3e9c56841b983720b042c894c68a7714ec2b087630e26024c28e838f072200e497c952309d212aa29dc51d0ac20e44020801d0b564e22263c42b0e26024c01c84c7294110ae04a842a8a3b055c00e415b8e1e4904389401d82b615841c6801d08764ac40538aaf27720dbc6e68e4282b725542b08391071e0e343b1843b0b5616644d780390b3a53dc252870d0e26583417e85b70c6a4ac41b791012afe0c8428e86d30b9a14ec245815b05c9173660792db27f914761c8838d0a3a4b6c85245b7a70e2624041459d8ac20e3c21d8599135e5d622ccc561071e0e443b18599087616ac31a85cd03f253dc19187128b3316ac2cc821f2d5516662b08391071a4c2c85245918e3a0e922b0c561137116061b989c31085158e83b80388ac33b140a3815704bd156e80e903b08d23e322a5c7852de114ee10c86c08a734a0c210440188024dda095c12b0a7657849238538825716ac94b812b0bcd14f626d805d065d136638c871d17e904ae09584d88a7314e4a6f44d98b6e00d400f84d9142114ee2d59371142114e600f8023299a05ea26cd6bd0d3e136229bc6890d8e4222298c5b50b6e0a6c2ce80388a33333438b8cd489e7010415644e585520b6494844c3826a26e224fc6e915b62b4c379809c89333c4c35c8f28882f16ac689440b838a168490f94072df61c3a203c041080d0f2e20583cb082e2a42248c74b08ff207c3c644658eee114e88788c7265616043c64417893a295c38d8a9288172a2c38c8a9287971c5c54943b1aa7e52fa1c4ce5703dd0e16224941486d7262c3d1914886d318c4b704365a89a2bd48274345885e18d42d692fb039236d4a999430850f1894143433f8eee508a0bac7b902e904261018108809310ec024433d87e6219a199c43b09850cc63448a7c860f0fcc2ee42f9885e38a217bc69112a1072e0e58db483435a040d042d387de213215ec3eb15110ab604f8bb280271ccc009429d8f0a242214cd6c9093107ce3bd81f2850f223c1d8416d88fe05b2132cc610709097e344898484af1e8c3134251915a262a117c77724ae1114137822e84671c049df83f10f061dac34188eb23224b3494880f11b3e0e8c7e984a7182d08c613781351f7a3b62117ca310fa5085640f91c084171104144420782760b543e641ff83ae2e7a0f4c7751b75075e10381ff1742075c1258b9b0d0607a41478141171d075e0ff81d700ee2e6a0ffc1ff173a07a40eb80cd173507fe0ff826504122e848c881e884131bb45cf41ff8d5e2dfc0f4830f12b62e8c3bc820917422ec446288c3119a217c851885310e207fc5b5915d1be61c8c394863904160654a7691cd213a55c410280f904ad082e0f48303260a43fc9698b9b07ba1d8404c92fb052107fe5cf86af04122e845d888c3214607fa104cb9f040f07a438b9191173507fe5d18fa503d210f45468b7283d710b461941e995da1c6c5cf41d78e2e2e7a0eac0e50a6106ee3d287a3128506e663f871919b106560ca8c2b0e321c6c609849d1625068631993c6832b30a438b8c2a82eb1eec1df415599e211046334143903e01340a18155013905a65348af3027a2d0a0aac13d0dd1050e40f96328283240c0f7411dabbe400a08ac77f201d03ce079811514d903ce69e8a7301e629d208ac71914e9) (q (ReplayFast.packedGroup 6 0x10ec47093e5019e031c0428213037e120c01c8061050d0cb601194f30bd241f410fc023018e1e0419680e3043e08641118e452c2e479a196c0230336031c19d87810ed2391499c86170ece1954043808d0afe15ec3448ed11d86137c33a86b11d1e3b3c1668eb28657021c04583f31d250a961f88eb28337031c0cd80850606515c611914e8337021409d8303229e0704af44023889e044c011414b936214ec4b740238082008c063814b038610ec042808d010e022c2948e99096e249c74d83531e4e066c8b1819c829714a472240c98192272a011c62b018e10ec04480870116052c0118e692a5639bc06487190bb9032652784411355008e046832b018e021c0e1808b1d364bbc75c80231cf6074415280c88047052c2348229038e044c0638023065723c406440238c5610ec0fd808d010e3acc75482dd004636a20a5c59d1395008e0468087010a022c74d82fd22020c04315832b004600e4a6a814b06ea1932011c0230d1e5c7469b432b810a023404380610072129427f8ec2854b18640428087011a022c0638e9b05fa4404180862b08621da485881c7038610ec784836f177a50e4ae58ecb1b52142c76080630072129427d8ec2819316cc3c081c70386044c31580c708761da404294cb0a5e032472183911b9a0bf474891292d3e1602064d4cb0a5e18ac21885b3018e1da485881c70226021406880c9034e0c0415281d106ea0dda152c84306dd069e21d832d0656069c6de40c9a93e14bc315843b0ed22ef40a582a50a3a0c049f290c901920cb21c8c08d010e022c1e783911d361c1c84343918a5a1c24864832a834f4d341d481a681931dfc83d40c7819202b41c885770b5a031c2e68089011a022c38c85af1369031e21d80c9072215dc05080a7015a031c2e6c71913b5031e042808901164c0c54d83030ec60e5444697491e96108c063927f1e6619747a645778112023451389cb149e28542db86090c76225c46e8df3131a0e349814391819202b431583910b9a176c4e589e5149e16242bb843d088a11044c69391135515de31585cd0142029c044808d01163da47a58f6106460c841a885df129615dc11295c68bb702b4044808b089e16742ed858f1e963d84191832106a2177ea9885d88bb702b42ed858d0bbb27b4220899a8bb710ec3b48089011a022c7b48f4b06421c249cf8f511ede1cfc7ae87951ed9173644692188b8f01044a6459d8e3226d21c8c0ad0b39032606483910386071c05080a704be1c3438983011b8a0a921c8c0ad0112023404583910b3a16dc38c89b513da16be4cd85af13b116de044808d0116272c52789ab142a16be88b93068b3b276c38c8a268723032405381c5025f097c17940c9825e23c40538651072204bc1918dc9015a03242ce45ad949e1c644f6459d91e212ce0e785e90ed21e0467a85eb1f2a038c47a40c9815a0f340ec81e10142029c04281c1038a0324adb80271a72536c54684b3138a1c744da44b38966293c2ccc717147912ce25985918e3a1c5c4f244b38112261c4fc93d514190e4609783231b9202b463e412f810a04bc133c0a1014e02b422781c1038a0c0c0de80c9079a097c6d3412f8b22029c09780350d1e14bc29584b3095a429413383210e121b741c8878f0f0616621c8c52f039e12b425988f10bd5099e07087692e92005c3bf82670dfe499a097c0850b2223c40e981e1014e02b421d812f26460e4415280390bd2073c0ad90a70eb617aa1c8c0a1015a0e449f281c30a5a0f3c864412f83a60784053843b0ed20c04190870b0072429c09787670f1e1e0c3bf85998f22567a2c8c1e10ed242c20edd5650082076a2c0c087011636842858e9683b7076c21545539e16251a0edc1db28dd07b6498871b1469076e81881da83cb24543bd94c483b710bc2a9842f0112022cadd81db124a26747eb82750b01076e87286310f72262c8d981e503da076c33b90b71c89160638d87011469154e2a9842b8856243a2a9c553027a14ec2b1c9170e3626aa2a9c8e90e36241229dc8e51b8d131e2008497892e28e438b8a4a892f292c24b849d0e3227a224bc93f0e36292a215c71b12cd0a1638e871f013210ac1424489890e3f1cacb87cc890f0c0c9798a9b2df61c42215c3ed0eda18d4858824b2e6d0cce3b085b10b5a16bc1e68b27066600e21f6c0990d2631f42f7871d01321c5c6384377887618ac2ec805f05490d961c38496868b1a4c160c09907c105661a29308823b18dcb548553015210aa062d4052b21024e3b68ace80631294801401b8b5651ac08985ab0876024c5a891250c6a00743b6814702b2047497880310f5a097c00d80c50582122cafc836504fe0c8c862871286cb024c3b6843b0c6a1eb400e9125022605642d58b51023a4bc4018814704be006c06282c10916585c4bc93c90ca60fb41e6909b16f21c0c93a40c5803a00c43b691250126044c0ac843b0c6a16ac5a8811d25e21eb40a3825f003625e43c280c52bbe547432942c1858244940498113087618d42d58b51023a4bc40a3825f16660d9400e80310eda4494049811302b210ec31a85ab16a2047497887ad028e097c1bb801a86cb1bac38193c285831db400e91250126044c0ac843b0c6a16ac5a8811d25e200c43d6814704be006c58f824b24ba0074018876d224a024c0898159087618d42d58b51023a) (ReplayFast.packedGroup 6 0x546044808d02630fc47ad41298112023404581311e923d7c7ad92ef042e0fcc0948f3482630234045813123f20fc48044131811a021c75c903d03a60fcc7cd812984560f2a080c0c700460234043808b08ba04040948917136225c422290111d7226ac1b19025068e5682094c0230336008c063810108ba0224046808b260e1104432901111be04c40a8812902971c6c4c641318112022c9838863112e023431c813113061824a65897e826318e4044808b260e219446f8863112e02348ae8723026224b430494cb125104c638d871f04d62dbc51a4101811202344cb89d5138225d422491b510c6219444b88df0c1244c44df86392995031e04480c70c7206ac0808131132e25d48da91cb02a104c606386390356040422e88f1011204c40ca8971088a4ea47aa822b080a23b2098c0230112022ca62877b031e260a094c0890116079448b41018356031c31c8023011201040898101122e243c8cd853b045204d40df41138046052a080c02302d606ac01181011bc6031c47886390112044c436818f13560d8c235941f087a23b41f9869b1e9e09a480c41138112022c42f871b260e26aa080c0c711e20224045810113aa26c4098845d132a10fc7a34101818e23c4044808b0202044c4cb8089011611744ba84491e8d040606388f10112022c080813108ba25c42228f46820318e4044808b298a11043bc877b1e8e1174112846106aa3d1479f83c527623bfa063c02302d6022c09480c70202021c74e81d31efe008c0ef89d5019208ac80a890d043e11720efc08b0252031c08080871d3a074c7bf81df132e08ac476821f08ba25c42229014843f0fcc80641df8116031c0948101010e3a740ec8eed03a607840ef821f131626ec143845d12ea112480a428790260cf44a6813d11e5087e01180c7031f022c04494c508821de40c784de837f0224045892d1236245c4a2822b298a23a43bd833d1229063e044808b0822217c43694ed08d608ac8b1821e818f04a40808023011606ac06381d3031e0a1c0b581bf111a0fc419d418f8202031c0ec812903a6008c195845d031d0cae045833d111a05ac195833b9e06402a195c7811f3e087447388f50bc9031e080812903561e04043808b018e3a5422e821d065623d474988e70bc9031e14380c7037d0a1e2228449132d06fe4ba844112e1031e043808b018d06ae011819b928a1c6c52740c9928a1c6c064418f81163dec44690130cba0a1a094c10123f2008c384870b0252063c0b5819b03a6568c0d58f9f0192161439a865f212d06ae0ef876903c21eb40e987951f26197c830419b804604a40c7816b020247e40438ebd1da6163c064418f8e161c24080856d00464f742cb81bf0b3d04a6011810102524f7447a870b0e121da40c793d326724e520c7c8f50e161da49258781083904a6094819b0e16008c0808769031e4064471826911ea4e520c7c02302d647e432c80871d563aec3d780c913aa0d8c4a241298e16008c3848101111a05acad1865b025210140e981d929e206acaa093d3039d04a60e981d90ed2021432c8ee31f06087c0c781831bce302402895410252073c10d87e11f75087e47488f306c624120cdc0230e1204040b5821f03a6223432d819a843f008c0b58709010e087c32c8ed4843f04043c08087004605ac38587090cb639f43e58213249623d49e981cf0bc906fe06893d3239d066e32c8fac8203066c384819b00460224043870b020239d47b88287111a3dacad18f530e82087a080c1bf02010cb62a09312855749b43599278837f022404381bf111a399432d8286837f15b4848410183361c2c0118089010e06fc7398f6f050e087cad18f510e7e3db432d8f370202078c0038edf14223d942e08a2b06c626ea143c02302d506fe0cd870b004605ac0df821f8b6e18ac51141bf8b1a1c6c48e894527a618ec494419b8112022c7a6914f004622347a5865902d724b438d8a268297246c38d89ca8263022c044811387e23d12063c3f11d25008e08980c702963914043808d01163a6c0cd80231d7249347cb4023811a052c04380c7037e3b440988023033639140e78e63043e3b3400780bf017602f43d789d5136227b421f816b0e3220220dfc1130046066c063814b1c8a073c10f808d010e489475c85e3011a021c72281cf1cc6022c74d8e2f016202fc04680870d5e1b641558e8e826302340a58087018e008c0cd8e45039e087c0458e9b087618dc2a7952b1d7204c476883531e4e1abc04680871cc602c405f82ab1d1e1b642f141318876031c04680870296066c0458e9b0c6e54ac75c80c9093a087c76687af0b31044e011819b018e052c722821f01c64294098849d2942044c7cc4131810e02340458e9b01ca391407190a502624ce43b491ef1d7206fc3839394837f02340438ecd1da2271c3d78a3d0e3a27b20a5c21f0336008c0a580e501c615e423082870a4612ca0a5c21f0336008c063814b229e021419d95b51bf657a40df832c867712cc8a7432d8a4e210a0a5c7810336008c384876902964bbc143933911ea45da143c21f0336008c0638089011a021c73a8e771cde1ebc08989d51362286c503843f258a265444c88651cda371c1f3896e8297087c0cd8709018e10ec0428089010e4f94196863711c254ac1438e751cee07e473787af026a53540a542878c6e))) (q (ReplayFast.packedGroup 6 0x224c9628683010a28542949469291232120edc9250e3628020c7c1ed031e07b438f81ab923a06ac046808911264b14494885f1b8e072c48b40c79126217c0118089011a07bc02081db0e36280438d8a4f011a022444992c5004607bc42f805108ce28540e580c683bf233443880230a661c740ef81f104b607bc390893084b702340448893258a217c424805104de1c844948041121e4cac6e383a1122a288448b41f183e2010442f80510112022c4b0802b12924c1c4b741f183be02340448893258a217c02884670732371c38c81f1141a113c10b41f1805626aa0efc85f13f21c84492804112a6371c015899c831f1c7c492413180a2119c18190ff089e04c20a8c023084e03162f98a0680a3077c011818f00a2031451a824b042a293a062c1df0046063c0628a1502a2470452741518082259c0118089011a207c51896d9131a09bc147893926561c8442389e5112213340a841e9808225820efc023031e077c0f2c6f90f19077e01187730226008c3b98777132a077c02880230ee600644d841df8112022c7eb826f03be1c5c01187731479077e011877503bd0786044808d0c1625fa062c02300a207841258085018a10a40f28a350ed62a8c0f48a2709be3ef437e868105060a5435285ef162a132c50041e9804607840f2898d0eee063c0f841e58046063c0f281e909bd079601180c500a20784125818f010a16cc3c281e51f7a1a0414a883f27ed07960118a3d0df24702062c02300a207841258041018a25844a3894912de008c3c582ad03ca219446f9739070a137c39180cd1ca22d12062c02300a20784125818f0189087e38d8914818b008c06284df17fa07c6378878c818b008c06291c10dca07c437c8a3483e3022404580cd1f7a23bc1378fd711150316044808b147a26c40628fbc83c301040c7805100460224045881f042a25bc527878d0eea137c98689b11fae09bc7de87170046063c10a8a3c831f0144462885f031e07840f842179ba625820dfc89310be022404681bb042e371c0df42179126217c4ce8dc7037507c6011878b146a03ec4d58dc709e5078602088c5109201dc0118967131a447c09a932b04de3ef476c85f31401077e7de84de837f4b144d041bb811202340dd418f80a2063c46281bf0046092c46190a310be02140ef8987147a1ddc0f289a70606078421e8af7015a1c644ee41e18f663e940f041e58112022c20a41e18e46588c26f41df804602dc0df41a1933606844ce41bf8112008c12588c51126217c046871b1262245434181bf008207bc0a081db921e24946e392c5122e072c49441bf918a224c4248089011a09bc0df8929258a249438c891d03b61ef44a286091259076e319895f2656243a0dfc1bf0e3224720dfc6831ca209e41a981cb1c7906ee4a992c512ad063e0288717118a01dc42f804112c2371c00c89a680a3272c0df818f1396008c0ed88c3214627540dd8a8d087a3a947d280508377076c462885f0375076e011818f042a27520c7c5c71396063c0dfc71b1235063e1cc89750046272c04281bf138a1194430818f1f9216720dfc02312ea1ddc4e58089011a1bcc3c688c510be224c0c7844f137e4b1400d89ba837701040c741ab8082243a0cdc7d72399063e4a68dc7132d05469628a0082630f7414841298082254a089c04112dd03264cd802b13b9031e044808b13564c1c4e540c584de3f5a011c023092d014661684de8047131c0ed813100a201040648113018e1da404281510046260c0ff8781080a23fc094803d0c6a16aca26898b2c0e344c0a384a5018904a6044808d258a3fdca2840238046044c064804100a204c4094815082d71c844f64151941625fc4ab8a1b080a23e48378135027a26e44f7413180a203240898023026224a44bf8a1b21aa137c50a814b86c61df2098c0510226008c0b58129826204a40cd413182962452094c4450112023430491bf2ab5040648a872112ed016e09e906e80a3031c02d8051083604c4478810107e65522080c1290ed2031c1c687830262444c011805b0e164ecc028841b038204041858309085e021c1f883d927d6175c0a881d32b961f2c7584151810a00e4a2983e08263023404382a500b6031c028841b02020c240898023085e1da404681e103a61eb40dd83f1207a3e3c234901e80a3022404681310202031c1c68783019210bc3b48089010e01440fc8e6d03e218dc1f982411f2901460948769018e0e343c191130192016c18580850072014405485e910f60fc40448dd71eb213ec7ae41298202031c0e28838820304041f88089011a021c7ad81d91d650406063805b06160e343c18769010a021c889870b00e2049401c805900c20fc46d1850b1d5d016e0638023019201041f8838d085e10940e287830ed20234043808b20123a4c889911b03c207640e9900d00b63ee408080a900ba21ec154833b143e24b413a81fe8203022c3b4838d0f0602348049113010a0bdc01c405b81163ba43b4838d0f0602348049113010e3a4c042805b065a00e419d825b03fe547c4c588ff027a00f2064c0c70046072c064891d0e3224e2064c71b0e422792063c1130202031c011812907e20224046808b1eb640248fc903d08820322094c1010f06031c011808d010e022c0ca8129087a05441f88eb32012074c6f18f8f07ae11a41349019203d) (q (ReplayFast.packedGroup 6 0x17cc2fc8c9719760e248a382830b910226044831706363582044cd4706263522043c0091a550216363870280b310d422881c101be07d40fb959326c6595a028c77b1e5900ee2708ad70aca12743ee4023826a01ea008c6bb23a1003e0288011004600ec462800f042a05440b54051818e0046011803b118a003c10a8945004600ec462800f042a0074062400f8046003c008803b118a1ddc0f24011801e016400889870056087a008c00f007623140118fb71329003e4c6803b11b22314436885500460144233878b001e02fc05d87770f1a293c222915d1be61c8c31c80110d5e1acc0429411076e5b644e3958b21360014203817d02ca202c44e8a190452196c32080870c0242dc33740878046010410440118076014443688550022003c05f80bb017a1cb4458880510520a9c1db838b02c90216011803b118a1ddc3c6885525761acca0881e880b301644d88113011601444ca909d10c2443c011885d007623143bb878d10aa55c40588011017a021495d86f3267e43ea042c08b004601444ca909d10c2119451e405980762314011805923820214044808b00a2008c3b98f2b007621b48e6873f13190216044808b00a2008c3b98f2b0076231442a8011017e02f4ab8885d0556470202cc03b118a008c0288971238223648ae886d28fa1cfc4d5403b80820164011808d010a00ec10a838d0ac2281a01dc0c904de021c04287cd037a02340288467021e113c053810100a2119c22783cd06b610b418181310e460d34124876305e643144bd803b140d043e02884671991021642f80510112043c04285531291021608780c904de0234043805910be212401180851b8e26744b88777223e1e3409a8a31042e0264199946a821f0234043805910be008c10a810f1b8e26c2087c01d12a50326424808d0192043c00d8086821f254c995897a8203224c01187490eee0782064c0591092008c10a847f213e25ba043c08703b602362f98022810f0104046805910be008c04380c9121e24e44988dc70de64aec48b878d09be1ddc34493db1229032638d896704ea28d2043c08d010e031e38d871f146902360118683028209bc02080870e361c8421389e4810f01644248023121e4cac1ce849112290166020808700b210aa043c01b018d016642f8dc700b2158c04380590732031c42f808d04de032472b82168193016442f8dc70e2e26aa046c53310be371c01183990b7a224c42488a5011202341d0839d265604d43a6874f12e2068440f82170d3a12e4087860b1341021e02c885f1b8e008c1cc899b0e42245c38e8715042d0166063889310920224046812900b2021c064826f07420e7409a874f26120404390860b13b10406044808d0245032604380590252008c0638893109207bc31a91390202058c0644101885e021498481c9107e055c0a394052a6e00e2043c0590252008c063810103de021c0b1c71f0e3a2472080c399109209bc130932b27b60402043c9310e42277202cc12900460e640638849010e022c02c826f2656058c26784cd177209740f68fc7103e3a7c16c8e9282c7031c424805904de0e8409a8163073a1d3c04286330252173c98485b12d9606e203ac52315f21c3202cc0c70c6604a44248075099e0aa489c80590a5206e64498089011a06e202cc6331092133c89c889301120234bab8059261206e6064871f0247182c4944075818e0e9c04280c7004618cc094885f1b8e224c4528089011a021c0df874d0e9e0dfc03a830b2142048c6fc94db03da12e440f81cd0372000c1cd869d1d06399c4988a0d0e12106c38d860d1d0a112c74041b98c66021403a830b29b6022404681bb0a8a3b741cd8f3c8247021403a830b037101d61bf874d004602140ef825b03e2453c091921f0072050403a81ec84b70214044808d01163d243898123243d07c60428545055207b403a81b883db07c401141df86fe1d343198023010a37e40ef81ed0a8a536c03a81f18132261a0f6c08d01163efc1cd8eea83bf021c0458e7f0736000a03ac023103e02140198c050d220ae46fa82a109be1c8c03a41bf8252031c4248085073e04d46fc81bf21420bdc011809903d906fe0638849073e04d492c41bb810a06ae18596f88253014446688711092021418181290b423164028826f07420e7409a837d259610f48bc846c82530144233844f00a2031c4668871109204a41378be70eca0df43b1839f162e5a6a094c8490056224c1ce874f0b220326044808d0c162832063c85f03be031c06489d7025226745bb81ab005627e2094cdc7025106ae06481df13ae031c466887113de04a444988490112023412d826f238e0e72064c1df018e2334438889300460224046808701164b1406481bb03e206ac5068041037e0c0c04c881f015a37ec74f82df1d2506ae1378269008206aa134cb770a52217c42488a500460e641ce821701321d34a50881f106d07c6046808911264b1442f805108ce07c20ddc08d0112224c962885f00a2119c0dd81f193b2113c4cd8dc70082253a0ddc08d0112224c96281f1141a096c02081ba84b7008c0288399037e300404c41f190be008c04680870a522ddc0208217013202b498a881f1d9e0b7c75941ab804625840c7c717013d0326063885f093a0104349894f1b8e0322063c18f018e076c0d5871b13ca0a0c14a808d0112) (ReplayFast.packedGroup 6 0x1d4c16c875500c629dc37081770eaa3374386417982e20b640bc810d1a1d05e6284817105b2043468241778ed61db4253853f09b905c60bb8d011ae6018c0bc82c31afa29dc0b8417982ee35cc680800b0eda0bb48ee966882ef142c68041718a0235d2042c76b0ed20212088cd730a92346a086c51501ef142c6c340939a46347c2808cf280b314342828d0a802f1e9c3b5876d1b26343c2778d8709aa3e6445b80571b61002e00587530eb20164049963d002e002c23b80f7031a340207bc0590016113423e8477002e05dc0b98d430f4e1da43b6876f010e0644a1d803b1f560a1a00bc09300b2002c00b87530eb20f6c23b83de8127016415b801680b3002c00b876b0f521db41bc809301ee0b141648d011afa593c08691ed0352016427489f32bde08fc28681af1ae5016607b800b06f20b14164964f002e04348f687a70ea61ea43d08757046e016436d8492821b1d4c9bf40f78126002c1b880170eaa1d4c07b80d901c613ac1ec86e105be0e2a07bc00b0eb21ea407b8393240503de00b809300160354086817d07fe0e849ee8d7901ee06a2086c3cd07a1024e0058379002e1d543a98769058e0b7417086e11afa13acb279203021a558c04993872a690436b27876b0eda0e8403f93dd23c235e42828d7281730024692400b821a005c3b587550eb21ea43b481712ce2238c00582df059205e408880b90f3e4abc93d83751cc103de16a86af1a0200146a580f709f6476c6ba87d90d8e45c49c68d7e82f3002c17082df1af21444680400b82e2005cb3888e30016432c0bc810d23121da43b6876b03ce0fb419241e78ed61da43b6907e835335f46bc85131a01002e3aa875301ca002a0bcc8e32ce21d543a98111017253941bd417182e204340bc822504421d4c3ab85e482f30db4231417182f20db408680170eaa1d4c3ab82df058a0b4416e922f0d161b841bb84eb2bd208f49ee81710bca005c275876b0eda40dc4f394d9035105e60868d710ed61d643b4876d25960dd4585891f09aa13046b9410d821a05e400b87530eb21d5c15b81e707bd043600b87550ea61d6408680d701ca0d2c1a4831f0015043600b87a70eaa1d4c3ac87a90eda1dbc1eb810d056e509c1f3947b01ce13ac37082df05c20e2a1f3c7a70ed61db408883d901b211ec2cd43d98eaa1d4c05c86e287af1d6400b82b7284e1e9c3b587a10eda0f4448586710cee04442cd847b240d0f463b48092879b1e9c3d096372ca5005e00b83c58ed21dac381439b8ed61db4b8a4393aa2625e200bc755073635f416e8d0f2a06005c8648f270afa2e9200bc755002e0e6c6be82c51abe1da404e8d9707261c321d4c00912250e863d387a9125d005e00b876d074217cc65443a18e2e005c3b6876b0be632821cdc76b0ed21bba00bc6f10eaa540c00b83a10e12365c1cd82c51af90e863aa87530eae12ac71f870d0afa17821cdcd5f07271ae49678d8e831b1db40c680868723364c68791532462141c6c3438b9a020e166bc84fb1ae90dde3d489af2ce10dd61e88d70818f04d4063434d8c760d321aec75d0e76495a1a6c5a526f50046392877908820044a4b40a18142029c546838d08b24c0ca2b81c5243d08c609b82311de90d1e6c681da867701544628849035a46e41fe4295852a09220c7c041031d0cb61c99536835702440e2921f085e07bc355840b099206aa195c32b16821c7c651432b8e2e4eea10fc5f3043d0c5e0208bd8816302c406f43138082216a186cbe30e362bf215cc63121610aae1ad826f0bb10a9e24c8f2e854b1c6c52a429195c24a42143c435166257e213cd3970a7909ae90182230f8509a6b72895524b9096e26c8bd682db4b440b6414d80aa05320edd15d1be615a4222837f10e221443ea846b08da4cac88380f9040a076a119d517297d05ae12d816b188a311c066929a82d7311c0b58725189505ae0b5826904d631249328233188505ae623816b24ca00ac621426b989609a46238ea5087a09ac1c6871b25962c82135cc4702d6301c1348055118a217c6259265188609a440f804116fa28dc13781ef004644fa134cc472536311c0b5825d2322312212ec25b188e09746228bc718964994ad48c430056301a130c42f185d0976623929b188e03340b5425b988e05ae38d8b208213080c19b8109103605aa074c4cb01d1092621c81ee835b2bc4577871b013d015602a801d103e47040d6830d035a207c8e0871f0e36339a0d6c055084e015400e881f238206b440f91c10e42323210fc5f90079015623f8775103e470402a85f319590156124881f2382087cb8b83ef00a90926b57821f903e4704a0942178b6a12b4b0542158eaa1dac5d6400f801e494a104c00f2d4107c6007916683db003c7fe40b5801e02d20f4c00f28a90796007882c83c3003c87c41df801e0d720edc00f27a10736007912a837f003c3e441bb801e1f120dcc00f0f81068600787f882d7003c3fa4165801e1fda0b1c00f0f8d05460079150826354940ca4129ac460272091c7810b6a179a089d4d718d1043e28b92a0820312fc58440df969a1c7c65f40c9a6562eea063c07b0fae4d1a062c717169102fe38d8b4e817b1c6c57f40bb8e2e02c638d8b48811b1a0c96781dd2581022e3648cc301162b242ff85fb1996419c65d408b8d92330c0458ea71995022e3648cc3143a))))) (q (q (q (ReplayFast.packedGroup 6 0x361c2a68741088d005e167821480130b8c0234003809a011c3d387a90f42000c0d182e30012244c27e85091a5e018c696400380d20164026804700f2002c3d3876b0eaa1ea43b4876d0ede041c0d282d721d6020c1fd938700ae0b8c197800302d202248c583530e12084c6e08551079e557425e86ef002e360a001c00b0f520cbc3d3876b0f421da44898d251a5234b4001869906362d6a02cc059009a011c04281a50f4e1ea43d08093017219b47ff82e3075102e602c804d008e021416b81a500161d4c3d48757073658dc2f0832f064e15f41a991f081271dac3b6876f024e5b9202cc04d008e02140d281070e4618e410c809300b23e9a049c00b0f520134023808505ae041c10c8dc5064e06943b6876b0ede5bd409383f705c603ba042c009009a011c3d387a90f4201a40d185f3010a0b8c48940858ed61db4b204069808e1e9c3d4876d0ede030a031c0470ed61db480b404d808e1dac3b6804d1af2018c28284f91ae6405c6ba4063809a35e43b587691afa1c0c36384f71ae901661e7962a809b15cc023810b001635943b587690b36013416d80850e06352c6ba82cf0d5e0014b2f84f1022101360238d7d009a35cc02b8a7709fa35d2026c5091af9011e02c804d008e002c3b5876900c6342c67e80691a0a024c1748cfb0e061abcb2f8cf321ea13dc68340938ed61db403180691a0a011c6859397094a341c27c966680d3011c03185031a15018e02388a9008e144499b876b0eda1354023804d1aba01643d384a521ea4e5cb148d211aa61abcb2f4059808e002c6b5851119fd013602380590ed61da402680630dde364a031c2cd1af10136005804d00b21e9c3ac87a90f42018c05c82cd00d20c3c07b909b1bc60ecc1f483c307de0f2421080931ada35546c08d3b0636083469181d903a6244c0c080f48127002c3b587690eda1dbc0498143093e04146998d29030a07446a041058ed61da43b7874719ca319ca3b8d4d1a4a11a40e88d3e81ef0c3c166876b0ed203bc049832481df002c6b68d550622358a034c0b9059a018c0058047009a2ae402c87a900d2119c1f4909b064e03bc6b68d551ac60954418406981720b34031800b009a01643b587a90ed21db43b780f721360f0c1f783c900d2024c0778143093e0cbc0868747020a319c6928d4d08d2078c69f410d801634a469981e3030a3502082c76b0ed21d1c34b8ce480d3002c02380691ada360469d820d03c20e446cb40f781720b34031800b008e013455c80590f520c9c0778d6d1aaa358c1c893511b2d03be3b5876901264d9a05cc063001601643b587690e060bba031c04d05860c12026c04d057e3402026c05901de343c04987690ed6002c67f80471a161d1c6728a470ede013407e87a905de33ec05c947704ea0cbc1939661213634241e183c90aae340c67b8337041a054202cc06300b2011c07b81050d9a1b646c98d97021a355415f8d7c821b1d0419c876b0eda141c6c384d521ea14cc8bf8d22820b011c07b805922a60b341c240f780b203da031c059008e002c6b68d6b19fe1b3427d8d6880b3002c02c8cff008e144c6b54059808e043402c873f0e8e365436c80470a02362a02cc10d008e1dac3b680590a02144c6c58d8523c21b6426a90f500c636542998d21020a354a086c0470ed61db4685874700b213e46828d0709aa43d48f086d90a6633cc0318d1119f6041619c917e81271d5440f83571391011e02386e502e2002c3b587550ed21bbc174817702fa0414299850902f214fc2a4870d0db2024c0868a4082f314546824105808e1b940b8800b0ed21dac177817707fe0ba437782b70f4e1d543ac87a90f421db42cb84d52bde1dc42b786d91c9a166c082832f0e1e1c346f190f113f505de02387690ed630842ff80470bea590a086c00b0a0222d46b4831b1aa102e667d86991a09022600580891a3234541888d16808f011c0b8800b0ed61da408687030d5e02e467f8cfb02ee34142788d070ade1b1c3668d1119fa5994b2f882719e621fc082846f0b36342429988c882ef33ec0058cff0f4e1dac3d487690eda13542a4853308f60cbc6798179063636e42c98595291a1f9cb28882901ce59941aa8cfc817305c40bb81910a16353c53b8061017106463b5876902e2043400587030d5e05dc366819114ee43d4030800903ce34a20c8c76b0ed205c408687030d5e05dc36386cd0a161d5411e81a908de1c320bbc19102ed04366878d55021a064207bcd0f01df0b34680404781ee05c40bb817100161dac3b6819119fe340c683833700de13c468284d50a7e15242998d0919e6157c02380ef06361f8c101821119f2433c686419180161dac3d487690eda142c27f8d831ad213542a48533065e347c18d88b502fa52320bbccfb09fe354207bc1710ed61db407b8cfb0a16353c25294d9017103de07b81770ed61b34363856f0d5e1db40c8859b09aa0414110823d801633fc2858d66832303dc357800b0ed61db40c88cff1ade355c285938d1ace45c42a484a529b21f6468c8fa11a51064607b86af0ed61db40c884e90012079ca6c82218352142c67e965f19e5079e693965f000506a66ad965f1a39064623792d482f31db410f964882ef343c086c7a70f521e840868a7700c20ea207bc3c51a1e03dc3b5876921861c0c6c784ff1a1d05c60b88179057e) (ReplayFast.packedGroup 6 0x16a09cc07b0f7218c404480ef0115031e38d8bec818b1c7c02dc08b00b60314063801b017e050c09c8cb9018a031c00d805b011602fc38b8143817a2faa09cc0c70036518c044822b01160314063801b017e119c1cc843b20ee04f4a208717184e115c5f6412d81421f32082c37f088a212a063c05b020903160638b4d018e016c06240c7800601ec3dc82b880b701ec02d87b906d201ec02d87b90c62022434980bd01162bfc0638b3b01df0434a2840c780f61ee46d9904e80b7022434980bd0116031c57f8b4700b6037e261906e818f1a4c045849d018e006c05f40c7817a2fb4061c71917a5022604580c314be02243908aa68113030c52f807b0c6e031c8d283cb011209d49908363158d02260618a5f00f602f40448a7f04de14d456340c780f6155405e8ac314fe1a0c05f87012a85030e0618aa7093a1562061c719158d02fe22280bf01862acc063886d11b211b432d8df2818f1114424885f2656447c063826f0272037c235835b063a297c21d832725ea0c0c1e540df845a21bc4358857214626a478b8df2818f447c09c932b009609bc47b84450ef60dfc03d93a9152a11b431e825910de215c4d4800f0b4e517c34a867f1586574456240c3888a41bc897886f10ae060c4d440bf888a282401e8ac128a204f4423884905d6428c436915d1be611ac2368343040a15a407c81e880b72bfc59d8a5f00b62d1a05ec07b017e1e6405f807b017a55945a440bf817e32fc05f807b017a46445a640bf817a02fc061919100f5030e5a380c30bf6297a061cea700f502fe04580bd169202fc61284410512159a05fca0f08ad02f638d807b197e1c04a16807a816346e4043c38101dd01ee04380b101be01040588b9900f6314405e8a17010e32fc05f805508ae2314613884907020e7413780c70e3a31da05fc0bd0162021c65f80990b0d018e13781bd17be018a058c7170116021c0208b97141e01ec627812d017a470446188cd214602ec0238c2508ae02c2023c441008e4452043c07b017a02dc05f808718a102fe05e80c3017e0e242f98c94817f000c05e80bf01862fb402a88c5109201045cc8683052a23ac1378283073a0df4a5d4111885e0a0c31a90a12a2e536c97684752d95030e088828304de02f405f80c301161c6c00180bd0d060a5447580b715fe207c51b8b11071a52ea088c0bd0d060a5447580b703de28c47de82a90992022c0a688c321461c6c5a58017292e10f41308b10818702dc18b40bf81160ecc05e8683052a02dc020807b088a02fc5098b99169a1194117886110de236c1b0846d22ba37cc11482050e4615a40ef958b138e206c17891eb184e10bc061826f03de0aa40d586370a8a07da061d183030e196c4ae40bf817a02dc02080bf045e2f6205fc0bd088a005c05b804106c62bac5a584651f7a236c137915d0e7e04da058c43b17d601ec627808b06ca36340ed8b96810b1a0c0ad8e3d03aa3f4a03dc08b010a02fc0618c25016232fc0208b97017a1be405e91c1227e28dc462813504de217c03d85668163021405880c38e3e030c064c7171699030e06480bf0082030c05e824b010a2e141b98041003a387c05682431b7e5672064c0c3017a092c02a88c5103e02fc0428041011603241378a3727c604d438e8c11263600741218e1e81930dcc98a80852319030e05e824b103e02fc020808b12b2268c38f8a37125609bc4d940bf817e0dcc04280bd01f60c0c6fd80c2817f021405e80fb0161021604280bf0179021605e8683052a103c03b88eb1cb6022c088808501921b949df83b1043d032605e91c1118a212442f80c9184e2d345f6831923d504460888085817a396c03b812d010a02f42078e5b0e362d1c2f78b3a825b1be405e4111817a1a0c14a840f11d632e408886e5277e17bc1d88c94822302f403b8bed0d060a54475808b238208c409b88c5192a09bc424945103de3ef41548ac70c6e04441ab84c904860be46028038817f01045cc8e5b17b102f605f80bc825310bc1c68459083e5bdcac041278e461c9409440c7818e104a088c6830e1a08d4ac540bf998e1c5c660849d017d043622288471092428c4368df3235611b2082c0bb169903de46188cd214621c493096e881eb010464340ef919a21c4462885f29da4734b5294b0818731d438c8586817b31e438c8cc681731c5c5f6409381f20542004c009238102265f78ac2810f1c6c5914085846202f203cc041175501a643488850342073403683b680c70c0c216842300b3099c3e6404d908e2124851886d2d5a1eca023c77308be44fc51b87d30e4e012c1889180802f1bb472c400b81f208140a840098ee61bb43a1873927565ba45c08bcb181623641bf885f1d8e22cc2064003809a000c023876b0eaa1d4c3b4800900160164377400b809a011c0058fff0f4e1ea43d083a88017013400180470eaa1d4c00b80090016016616586de80130024026401780061dac3b4801727161bbc6c784f71b2501360268d7509fa005c6be404d808e01646bc810b009a018c2b78d730a1235f416d8d4b008e14246be82cf000a094c0be80030eaa1d4c3ab818d1a6a17940968d71044a4d04387405989ee140c6ba80631ae5013602387a70f421da43b68acf0d52021a00bc003008e1d4c3b480168017018c001800b0f4e1dac3b4876d0dde4b3c6cb8d6d1b26)) (q (ReplayFast.packedGroup 6 0x21ac44990a30f6e1ed439187492532588430241338c6e066c1c6842f0f12076c6688467147608a41158ad71bca04cc6f58167030207d4196884481430e340ef9303014200440d9813b03d244f20cdccd117ee066c61881e1036e4ea41158ad6833701040ed8cd11752066c31d955b275a512446c88df04de0c7442f8b5b087654320cdcba903b6119c008896d0c5616cc31c861f0366059c0cd91a105564b0a0dbcbf7224a32940be81db19a210240f091312752236446d82291092224c42b8041175226a488f81b7026a44cc9d3801083b70c9423381db0749059e5d481b302ce30c40f5c7bf021907a6436886b1126428c91e416798be066c14491a1063a2d6a052c3f918be07146728a3b015a33a40ed830302761684093835b014a2ea4308816729aa1cc20f3cc2305e5078632b86391bde543a0efc1c90c560c0c227965729262da494141db887a11145468bf6814b0c0c51d846b275621b43a5877b253221241ce8bf7014a004c137838d151a2ce494241d985120fe20cdc19b22e5075e0208ba8814b004c546813b014a11620b3c42d02cd075631780ee839b1714a6c41c7a09a41243018f56835737643018e2081371ee4b0c809b2ba506a605683030f9a04ec22b85a1051a0db4a0281ea804746e487b826f0045000e00182b8834b000c6cc41a38006095a0d0c003106506460018b0e831b000c14e418580064fba0c0c0032b2105fe001975e82f3000c2384177800638c20b8c00314a105a600194ba82b7000c9b94071800601c20a7c00308e50536001887c8297000cb4c4143800640b20a0c0032bbd04e600190b2824b000c9394115800650d2088c00302490436001923a8203000c97240f58006198a077c0031f61037e00192ac81b7000c33440c980061eb2063c0030ecd023629b808c818743b436a8575138d016e05f807b0c6a23ac02d814f2a2e030cb6992f0818701ec02d84d3018e23ac31a814f0465021626984cb11d618d4ae18147022225940e3808480b701ec31a80bf01863c1c35193bf09a6132c02d40c380f623ac06184cb09a652fc063c07b017e1a8c9df40c380f623ac05f96d5148502fe03d81ef0d06050424e85f3061a030c03d8a310d0605042f980bf1186428c462885f1092010410f877303de1a0c1248141055218dc518840f04ba45742228df30e464b8c31c958b138e08a4178853f0a8a19cc8f5807d0f4a04d40fb911f03562dc2061c07b0d0605042f981ef093a3fca05fd1c1164a1e3203dc0410be6018c04c80bf01921e2c03186f70186031c8e088c310a6231442480bf0132135403d8407017a0a1432b844501b604045c1903907ba521404f859b0b16412a06dc4450ee64cac88f827713521f4c5ea92e2818f02fc03180c3013213548028284818702fc03180c3026a1bdc04c80c72382231442480db223e266206dc09916b9032638e8bd0818f018c04c8b5d0dee1ddc3c688c51092447c5c640c3850a0914061931b0be6031638b8644818702642f98c6e817f018c14280bf029e030a05fc0bd00c61bdc05f801b0e3a02645358ae7088a47044618853118a212438f89a9223e296c0bf91c4817f018c04c8b2e817b01ec05f807b017a053c00d85ff2b89030e31892dd1f5e09149f390e913263d0c3b08fc700ba478c0fa8713140619bc1858616817b01ec03182850c62026405e964f0666172a05ec09901b5018e03d80bd00c617e4629406380f602f40208b8100c62f2c62e86f90c963bd2060c00325fe2ed205ec0c3086e02f492e912500c502f606280410186018c3bb80bd15de2d6437c878d118623348518346817b195c22287770f1602f40608a33018e47042ff91251841031e1bf8445118a230c46688492146214c43881db22ba37cc19f947d08da1ca439591bd041e0d840f840c59602030e00d806380f6010403180bf8be605aa031c0630be62e42031c0630be62f846538b3f0eee111465180bd8df2506205cc56903e1018e03185f3194e307465186f9008d018e01285f317c21ddc65186f900c604da03dc0b900f6092c3c585ff04d22a0c09a8c211de902ee001910881734494044d695043d01ee001804300f64fbc1258ba70bf2075a03dc04304962bbc38d8ba680b723aca5f40118112004405c8a9900b617ec626405b80f6419c02d40b980f63a9c02d4089880201ea02dc07b0802016c008973480b7004403d8401189d0046020801100f6016c5cb8ea70022016c5cb807b01e6419c00885fb03fd016e07a801180b6004438f80c880b7022403d801100b61c5c38e8c770e5e02b46138405040e56e2045c0032161022603d805b0112511c0458cb9224a17b464a408b8e2e0042044c0b90023004403d8ea700b50046045808900b601ec20290d5133e32fc65e87a30f4a02ec3be801106ba0d6cb4b8c24811302f40a18bed0e362bfc24e80c280b7016c38f8089018a195c04580c701be02fa063c0bd0271031602d80c5017a031c077863500b6022c03d811502961ee4086864b223d052e65b814b19710456045805b018a01ec08a8cb50df632e4aa68534822b045403d40ef818a02f40778139829a2fb2077c13900f6056c3dc86310112031404580ef00f61ee46d98c908273056c06280bd00b6022c09c8c951926052c5ee415b818a02f404580bf17d104e606280bd00b604e4063414d8e36) (q (ReplayFast.packedGroup 6 0x10a093c009024d00ee004803a82ab00240aa40dd8012037204ec0090139063e0049678831700245384145801205120b6c009147d059e00485c282b300241fc415180120c920a4c009178504ee0049676826f002452641338012319a08dc00918e504660048b36821300245c54101801230fa07dc009191503de0048c7e818b00245f240bf80122d0a05ec00916c502e60048b54816f002459540b180122d9a04fc009128102360048cd88113002467840858012323a03cc009196501de0048c1880cb002458d4063801230da02dc009160d01560048bfe809f0024657404789ce147ca914045883647e2011d2a900210026004805b0f1200242d580230012016c0c8964f0ba1008e004805b00aa013c00d80230012006c027805b071223aca60868315ca3f4cb6584e5052246cc256888680470f940118045008e027c14080791875013e022802500c6002402d8457085e01041f08389009e021494882d905b6023452440638012016c022947900c9011e0118312808b018c02380450bf227fa023c077008d018eb57804780b60022022c00900b60074004c009016e0112004c00900465b92004c5f30011005e07c83390171002602280b70046018c04480231946310c653800917f20e340584009903e008c653804500123a9400b80470e463284ac28c1c8163008c6538045087a4b2c5fc408f820a196ca244045843e17cc7f980b1008a103c0b54045816201140588683052a23ac2ff830d011e09bc0f782a91c3a05a4058881f001254f417b82f1222a59ba047c055118a21240588683052a23ac00491b9073a0df40b4808f009e0f2a022c683052a00243b983b308a61114430886f11b611b48ae8df304521c8c31c958b138e19bc178909d017e09bc1418137008a1b94b6c8c1f096a42dc0b6854309ad02c62f9832a813f008c60a4079918a2124058404f861654f2004c009016e010404f85f315d10026011873d001201042f781fe8013008c03c8041013e02f45ba80c51702110438d80f7009e0022062c041030a06b205ec0c508ce5abc05e40c58082008c4b181ad03522e1a03dc0f90211017e53c8010809b04ec9ad8a8c808b1dcc995804d026d008e011801b00bd008e349807b008a031407d964f0202008c314410180be01544628893071a2a341819303087a06cc75287230e22145c96281df002103ee0118b2e808b0114062802301f61a4c2fb8aaa81f701041f5805f0866015446280231332090c1b98ead2b3a10f40cb404580462cbc38e8055119a21c446190a30046017c1878a2d279e53b48e680450e2e15a407c82050672278c0a840c58046031204cd5b505fe1742011c02300be0a3404c89df103e0154462818f04de2af426084b927c604d442491b901f61c5c60f89ad092903ee04c809700bd008e011805f087656d44d783010ba1008e0c7809900aa231442f884900be593c01184570e2e17cc60f40a58a9e315c2a640a186da0bf419385a11085025eb39845680bf1c7c02f871716ca1dcc49b893b0f160104156824b07d2015446588a7118a217c42488c3103e119cb5780fb16a62c64af691b900961c741388b35012e0a846f182b3056e0e8c5af86790ec61d6c0a486bf2aea1c8c395811b09461c444c881b902c614a441e883500220d9c17a863b20563fe4806843d04d5025e02583b3000a2744964925f0366046421e81e5281e19f490295750b520042043c61d0021017e38f869307a60d1402a86930082017c38b833b07fa2bc40438b6480cb0e340ac814702ae1e24032405f8e2e025c38f8b5300be1a4c2fe8a62812f1c5c02f80970e3e299c582893b0bee0e343c48b4112aa16ac8a381470301025e34983b30581017e892805f0315023e169816880bf10bc02f86310c6e18ac050801080bf337c047824505f2017c012842f1bd6097c04c838d05ee05a2047c025085e025c050801103920a2c41f832d0072023c43b40a1850a0e3402a8de122860eba04bc78b03d5017e020878b19be04343df842f0c6e1a4c122805f01320b4c14f408b887606f4045836f064e073c17e8e42811f0914892821e8087010c0508166808706dc021809705a6028462f83eb147641fc4679293034608ec22a85468087023c6188ce917ee11243bd8cd103ae0e040508c5f008644940088ca5069a556c2d2867911b2217c449925f1cbe0bc428b8712811f072c0508c5f011e0614192408f864a3344047803b00361232047c0410142317c15e8bf7002233a405291252a1e32942d28cd117520dfc674877b19ca0c9418181270f62236444988bd1cbe19e404740a58142317c2148a3b0f7a093405283ff053102960508c5f2d2218bc96140a183ae04cc1cc8ce908ce10bc0508631064a006c05283f9015a585c08081f90cd6091445c87048337501498141339862119c1d281d90649025e19280411752010c62f862b087633a4099947918620bec1fc4043864a0fe402181850c5607840db8243263604d45d48c31027228ec0cd843d012e10c40d093172b390786056818519a207245bd9617091a090c56b41db806657da0e5c32516ee0fe20dbc32515ae006c132419b815a3de483c81b305e20fd46fd41678176317a099c3f900360284618819b03b60a245d48de50a4102860cd81db19a228ec0f080a1258633440f081db03960044099846d10da) (ReplayFast.packedGroup 6 0x3724178925f2956217c02140198c62077c00c863b0c6e007e07b87190119006631b80850e320222009c5d31e61001e00980bb007e001a009c02b085e004c0a288d50f7e006431b86832c9e0114019801f006a07140d08261036e443418484bb07ba420c08880c30bc50116341842f0a36011c37e8527099201d2012cfbd01390066217838d0032593c0158013028a1a0c196863700f205a200cc025071a045400c40258d0600aa00cc02b004a593c00c842f038a011a009c029008a004c0e28049085e02f404f871902320544023c6832d961aac2688039280a06bc1859400808b00a40b38037002607140e080290092011c04f8bc50b4251b4022811d00b20542009c0470c6210bc014832d012e0464886809903ea07e4122823901b6004c01a88e1023a4e1c1e784c90e060eb2009c029012e046421780470c6202640fc80a903ea08a4058910d065a02f402480b7013e00540db843d0252463c009809c813310bc014809f008e0cb404b8119021a1744886804100920264122823903c6036c8ea90d11cd60184094938f04c10266014809702320264347852702a239c426486fd00eb01d471f4099885e011c318887703ee00a404f832d012e046408682610072429c17c8121007605440208683270e116c0ad88d0812f00a438c80bc809302ec023c029281a00fe01481670052109c0a840258052059a003c02902ce18dc012800703d5009608687bf00520094046871b01710096014823f003207140d9823d004a18ec01f804f00aa0954488877b0cf217c444b803b11ba2a5c3d88723034500fe014803f0e3602fa01fc0250c7600a400c81c10366593c488889711ba1c6c2f8908b00b600ec04e945b07fe090c4de843d2d6100960e48024800f4c3c0148191085e0cb4b2780c9000e034c024809703ee07d443b8ea100260aec04c8421084a053c0bc803f05f2548490f804709921c0c6e182e6807f004c915803f0eb6092425585e2807f00ec91588450026027407180a3018e00d40a3868319c605849c3803e8147487c01c8181095201d204cc0292c9e1d8ca0280750992054204bd64f085e032402480e3261e120412184211b361d943af876304921c342bf85ea8093034c014842f0a4614ac2b685751d4212040248260800f00a40c8842f2c9e02640fb8877012e223400380a302cd00fe7248005007e1ae49ce8f1c800f10bc1968007015e073c1ca811c812f10bc014964f0322026443b81f7004a025c11080cf08a2088c0578dd104c2072c71f4097832210bcb27809903ea21dc0fb832d012e040c07f80c502f221140c8962d083210bc43b81f5065a593c065812102fe38fc3ad85e48197060490f8e3f0e1a1b1436b82ec818b10bcb278191013207dc0fa8877012e040c067832d0842123c3b183950782063471f40978052593c0c880e7015e073c94183ab072a50141d3822702b900960ef8097012a032c06a80d701b2009412680bb2b8d025e21781df0192031405d819b065a025c0ed876503c21084212803906a25cea0edc42f03be076c04b832d0052004410b8667042a07dc0fa88772a8202bc88c8039290a048417c815b08b600ea0edc7610ec6569c10b419b83de084c12640c5885e077c0648191018a084c12682170afe4d520c8c42f0612109421187631aed03160ef8097085e0cb406281f703ea21dc88c94050072109401181e102420be48418225042e00ec07f870b02220ad422d40c58f7e026611b908c812f07940f8821680f350bc43986aa80b3132426891188093462ca178f3080570544014c191030a02640e081c50052011404b80252676461402440298322061403c8099038a07040128631005610bc181841f00521d943b1838d28ae016424492ff29b657a46a24079a596064404c838d039206cc0c280250336225446d81e721fe145c39192c500f205ac8ae80c48337443c0c8838702120df404c818525d601660128058813310bcb458191030a0094015842f04b2096c0cd8b510132076c01283032b6e0d6494341db8c62051c0ed40998c6210bc05696170132036c0fc9103028e5c9a0cdc191030a0094318842f04ba02b4b0b804101b607e412291d521a250bc0cd425d8056056212dc191005608e4b0b815884b31d949814257804600440f2838e84ab18ec02a804f0ef60dfc2d2911122650646015819102b1012602495b683230c0c0568637021a37ec3df814f032108c6118905c849b07240ef821e8497018c0aa804102660a2415640ef83b203ba124c0e301a6036472742478e32018a11fc0b10e36022211ec041021108ee0eb8086846b38ec7138dde84673ad4810831b1f9d08c683086031eb908be00d8150845b52141ee859e84572d7412d42218c021952008c61f0021087e3108010842f188c00842158a520042109c52d0021070e0e1801083e314bc00841ef8c9200420f4c647002107260e4801083cb16e400841e18b7600420efc62b00210766312801083af16cc00841cf885214e20d7c263035d04b6b39812c8187030c96041cd895207320e5c7850d8506e62018306834310bc0d041b7885e5ca20c6c9070319003e035800e835f0abc12341ad835e13520d1d66d1be90646b358af681eb085c07a418ba92e0642084c2ad03161c6438b8109093a00220d0c395151d0646066809c808721b490540098012)))) (q (q (ReplayFast.packedGroup 6 0x19a027c02909fe383c02a80630766013c0cc93352d11013e01480630766157c27e906309fe383c1709021000a0cd40278f9101f2019478f9689279a118c10e8f5c80cb00a42af806f009e12ec03d903e80c700a427e906309fe383c1709021000a0cd402a8fd5105620a4873805f207e018c7c880f922de3fbc78f81fd0976547c2304063809e06640cf8f1f0dea3bca02fc4a1066a017c07c8f910332067c78f80b51de5017e8ac88290abe3fbc0f682031e3e06647c8405989fa13fc707906305c23a8c75a902100de015416d8fcf04660b3c002833504a6597c3f78d9d00ce138c832805906a60d64805903f1cba110c8ec405980520ecc00283350e6e24d41ee9061207e5a24108819921de11a47c8405580a2015482a84ff09fa13c4707906320964e1c03982e11d6a0b3c16d908f204200147e78b0320c9015600380290082006c02a8e0f270e37b49be87a30f4a3e047b94055800e00a402892cf0036142c82590c1094a034c0718ded26fa093c3d2868d0359014686a8006809f001c00d8ded009b17d42fd803c8093163ca54404799b60ca438d871916ae1274640404387e2001a01fc71b14c1007e00f821e80771c040034031a7f6165a00ec01d006200ec01f850d0092377201fd0810c063d9201dc5130a0a06aa018c0310a26141471240319c6e1434842401d846a3d9c283801c803f007c0e3402b800e1004629802b032a110463e828913fd00ae4ff8c5318fa02b4096804d04de4d22014c401000d009601284f10a163862012ce1709fe41aa00fcdcf09ea00c200cc4f10ab5002637f80078036001c0b38025000e0024027808902b2007c014803f0056110401d80550ef607cc1c182290032195c0ec8041021225b421d8dc9032e0bc442a88d920f20eec8ae813d0ad21f4201dc007003e00a40158009011200fc22081590d06063c012843b03ae530485c8109003207640f480c90022021c0d981c303e2084c6e48f7905360bf409a836f01cd007e003802501de007c0048050804b001c012800902b2013c20785ed003d0096004802900c60094004804e804b0024012808d047a001c004815502b237241789079008600ea012c657003310ec3df80190191001e004802502a2001c0ea8058800f00940a88009000e092a012c0250012103c02c4025847a00240998009004a127411f849d088202f402f831d0632011c8e6405fa9360c549904025800e018a004c7170012017c24e80250e3217b408d405f8e36009432b940c80b718e431d805e804b1c6c0038075017202ec02081090e3602dc0328717001208fc02d886110ca443c46f91b9292e09bc012405b8e36037411f80b700ca059c38b80090d06497cabe82f10e26049c10a81b500ee08fc17881270e36037405b81672296019438b80090276016c03c809d29825cc203cc68305e21c4c291958b0e361abc3bc918f01d648b41d190db01f227441af826f23be3a2c2a282a880ef1a0c17887130a2e0e0438d835d03e645749f68ec701f223743a296c11cba18fc271856a80eb001c38b80090e32127400f8085005606140808dc908820bc403a925f047901d6080886511be062a02cc08d00a317b4027403b827a00ea023c7d724bd011625280a48063415c7ac860320a500b61bf877b1529006e016801b045d00767b690950c06424a00dc9b9084e00b40b3828f003600b42d59125028e055c01d8e570d064b3400380e9003a103cac4859702da00c424582e3059a1bf404e954f25821d7c2f1826d09561c2415381870312379a00ec02d00760074203845d02923c64b7e90eb030e3e22018c59702da3c7c0c481871c1e43ac7c8401b805a001c00e884f2e56006c21d803080375134266801d0c6a006c8929228803700740c980cf0436006c750403182ce00b6016836b080a00b412886ff008900b60168781003a449420b944d006216ac3199607074e55e400e8781224a105c0168401008e179491480d501c2033c071801b297e0dec04190c101820ac437f82e8808f0e9c02885ab0c66581cabc801d0f02449420b802d0af630e402386ff0f2e1e9400d94bf1e2a0304158936f288a2edc93e88f11f8e08540fb82190441014600e8781224a105c3dc959520ea37da024ce330c0638da023c091012a011a022d3df142209440168781003a04aa016c02d1d4e1e0400e85ab008a105c97890c10996038c914954e808b1c04128402d9d4e109c3c08401003a41cc6d986fb0d02152c3d287b904a23fec35286a7052600b4a8e401d808a38ac00e404781aa486a00ec01d084e011200ec01d02cd011602387a31e760112023c98b008a4a8c03084010b56011c79d83f121aa24f4b6d967f0092051c0308789003a16ac934921f01ea05da024d21f2765011ea3a8045803a0542021c135000e169402280430a2e018c1228631026e059c0ac843b0da649ac4e381fb03660c04391808906460c843038051011618e402a85311e7101160038063017604cc09a82450c622264432816702b21b4c0d980892a163722021c5a5048a18c4950860b0c7206cc540403f82021c64099402b848e01da00cc04100561c7400486830e32006400386350c6e077c08481670112013c09980631b9211041c082f124be52ac4318723112e043c386402b8c6e00640038077008204241c08085020211040ac816701f6) (q (ReplayFast.packedGroup 6 0x1c7c058904104de2d043d297212199014e00f802f0172006c002804f005201142228597024201442f68ccf1452130405889cf20721e947cc968d2186028415d8f270245011602b8046805f02e400d802f17e1007e05c801b00a601da002c121003e02e40028045008e01740458445069d017603b844517e1011600d858f008a015e2f68cb0808b006c02280538bda0262022c58f003e001400d8445005f17b45f14005817204842c1800700a200bc00294c70a310016028801f01621e9407d80bd01ce014c095800505c20b6c0228e2d268213dc803901d2d823f32022c051003e039c048809d00b900be04e801f00a2011402b809101ce00bc02ed2cf09da12c4257814a805f014400f80e7245a02e40038121005e13dc0238661199d015e0288057023a4b3c27684b11c7d015e02280b90b06001c090811d0afa15ec7cf804713d6333a022c0450b12006c38b80b10f46007c2c1800700a2531c073802f259e43042a685ed18e100be32f802e808b006c05c871701621e8c2c1812100a200f438f84c116a631f402b811d259e011481c405781f6007c028809101ce03a416d812a80a702440818c02803f048402880b70f46160c003801b2db6007c07f805309725a3426a8057025613dc069805f00ba4784288807280bf02dc003801f00f9015e02b93871b61014e003801f01fe048405b87a50196160c05a82e105b64e1c3828f84803f0144b6d801b0082007c63595cd0169007e02896db0196001cae082d302e603ac02982cf2aee05c49c284ad03b9001e07d80c101ca006c00380b701de1e8c05d809f003e030c2c184f70a22017a061c0fd0181007e06980b5009e433c2b6856f0a4a074c00f40b58a061444704409f813e0b3c06180d8800f03040728051000e3c9c05a4007800e12e406080b901ce02d42cb86370ada5284069870d11c2392c2928691002902d60278503000f02e406080e7000e02d402790cf0ade411c06f8a2e816b13dc823857d0af641348288659008d001e00d80b9018202ec07381211baa02d4003804f023a13dc28891e100fe017a003c0c10242006c05c80e70ade03b4061800704f902d606080e500a2048400d968d0576001405c80b501fb013c86785730ada1752045c7170115037e06185e2816b030409080fb1baa006c05d858309ee144402f90eb05b6030c03f827d23c2126c78e8ef1016a3f3202fce0b0aea15ec11d805f1b9d01ce82380731c15030609480c1048a4242060c04f01f613dc028812b059e0014094819f033205f4060922d1c5e037c08e90071e3a3be477840df80a24e0c25680df066212aa060c0fb09ee140c028812b059e001416d82e10252067c0cc807f020e03040be8121025a03f400d91e109da3bbc81c8f1b1f96126c05a40fd823a0d0407e40df80a213b404e95af01bd03f608e8f1d20b63bc480e83b5041a157407e412d81223c340d09748818304a407d805101824244027812b020e030c16783d52aee3c34916870e8257140c28884f71c12430470540d987b60f541c680d8825302e4848804f0036048409440db8326036a094c04d2c36049e2c781258bda2aea031c0bd00c5048e822800481fb03f41044121807603ea08ec4f7207500be27b8f8c804300dc017802104c100ce019802f0042487c185870e821b00740eb40cf821a17b406740498092011a071c0192071035604880d520da033c2f680e281ab024406a850b1c35035606784c101a900a6014822c823700a40d441138052044a08cc029034d001e0918006822f00a47f84115805236f2087c029090d04360ba8006821300a499d4103805206ba080c0291f0d03fe19e800681f756e400340f780523dca07ac0292dfd03be3cd800681d706e400340e980523322073c02907b9038e01483be81c300a40db40dd8052432a06dc0292a71036601494a481af464400340d580522c2a067c029123d032ea168006819300a4b3f40c5aaca001a061c02922b50306a238006817f56ec00340bd8052521205dc029048102e66f68006816f3cec00340b1a6fa001a057c797000d02a63ca8006814b1ee400340a38f26001a04fc783000d02763c0800681371dfc0034099805205aa04bc029139902560148c3c812300a422e408d80523172045c02918a50226014824e810f00a454e408580522a7a041c02918b502060148c6280f700a45e6407980522ca203bc02918a901d60148c0c80cb00a40038065007a05ac02783f12b761c0493187ab28dd019e202800680cb013c2fd80650e361c5c0038405156e464452e4065800e101455d406380524ad202cc0f30bea596a02ac029000e1c6c8c88a58809f001c86a800700aa013c00d92cf00b2383c285904b218215ec9be87a3047608c402fc00726fa1e8ca78854f1d4e135202cc04f259e0154040807f00b2017c386964f243e05bc198405f8afa1cda02cd2cf01ae038407284ed09623702027c00700aa415427f84fd09e2383c831904b05c2408402c8701059e0b6c7e380051f9e417402780631faa017c81f835906a2419480586b92d81018e003905509fe383c02a84fd20c61c0416782db1f9e13c48258fc720ba013c07280e10942015c02083b300c6026c00d8781133e049426d87a30eca57cc2f082210392486a031c00504a601bc0cc819f1e3e5a24779811706b2012c0dd9065104e) (ReplayFast.packedGroup 6 0x10400580f3004210ec056947b0e2e2b6410583cb060606842d081188043002c5314013801603145314011801601040798ae3001e007c542400f80362b540428abb088a003c09a8aab0c6e298c21d931b015a1cbc114801103f20f2c2368adb03920f8c435400f888a447c42388492146214c436915d1be626a4235846d000215a419c820f01f201a4396400d9556002e00d80bf0099000600f800d00021c9401d800a801b0034000801f0e4a009454280d725220f1c26685f517c50036000801f0e4a002e00b8bf4800300040208725004a03cc00d85f51725000639487250e561de41bf80010cf6003c00686e50026009c222802100da002c01189a8804f009c00d8098804f1c942fa8030801b009c00787250e4600ac01387230e4a000400780290d6600b446c877906fe21541dd801b017e0264017800d2cba211ca288031804a0212017c01b0132131404a807700b644c2006c01b0132169c08f82a300da19ec1bf83b3005e09bc13b85bf02c60e7c41a8847289e467c8f58079001a01d2017c6d1265500b600080270ef20dfc33d88bd1092447c00d85bf0131009e014806d001e009a014c00f00020dfc39487250e5600a48838bdb004100a6000837f0e4a00b405f807720e2016c014402d801e1c94391802b887a01e487f811280531c7404a400f8e3e00063928001011a00ec00087250e46562c178800f108e467c8f5807500661a0c4e38097096a03c404e8142801f4cac137803b25990006000837f0ef200ac35b82a3005226a4016910f11564cac88f8273005e4eb4018820f023e53d400788030b4e1ff409f40318306447a017c001005600b488793e8805b1de4395872900021adc01489a9088a0dfc43788db08da11ac6f9820506c20c741ce88470ea2047c0c381be80531114014402b888a0dfc883802990aa215c424886f26b100360de90ff25a60c0c084876314f500063928001011a035c03c400186fe1c943958779088a009c0358001001a02cc1de918310ae09ec4378821108211aa013c725013a11141bf87290e561de4005910713521adc011c15f004e18e4011886d117a168c2f2402388da008c2354027a7524eb4011c2010125002e3ea885711be21bc3da846d001611aa010c67b06fe11143bc802d077241c4102885910ae229c43786bf08d601bc049401d86fe236446d88df1092215c438839f1bd226a2002c0a90009004e05180048023002400280670036008406680410062026c05780a50192007c03187a50f4600bc00881e303a24754b8d801d23aa50fc04d868925e604440388397018e004c086401d800a01048ea809b0d12044442182970231004604d80af0042007c0528063006200bc064802b0176045c3d287a3007a0dbc0448fa3043207e4053801d004e55ac011801100721d9463d4027813602bc05281170176008400f8063005600c4017803d06de3e8c3d18089043203343d281f9014e0324343801d09ba3b94b16870d26ba1b649c382e8803b026c01080a70082007c01b8035003a009c0878140803b00c404d80af014a032400f80210f463b940d284ad0052007412b403d800a033404d80af014a03243d182d7051a09fc26a8ee5007a038401a84ad025d00f626a80d5155204c40248db7089208aa017c0cd014a1e943d180ad1c0252e4253802f022a09e2017c04100c200ba018c09b015e0294080402f8136057434481108043006c010402b814a1e943d180da804b019c0024021800a026c05780a50042019c0804021800a026c05780a500ce045c06e8029004a0082014c0a5270e43ac07b4025800a007c04d80af014a019c1148025005601340028067008203cc5338029010900ae002809b015e0294033804d005617b401f402b80ca2afa012c745004900a65718a85063a0412012c09b015e029402681271599008601090330a2a380a010c5110a1e381200fc0430009005e00287170e3e1a4c020804304562c144c78b6d00f6082c08d8bc0802b0414a2491830eba495c102806b002d001e6c48ca0800b006c00a80ef000a011c003871700ad001e00a80ef000a011c00d81210bda329a002c01f0e2e0144002801f002a03bc00d8121016e1e8c0208007009e165c01085ed0e365b6c49987a5167e277c0508f27009a238455b803900fe5702010c1ff0e2e27fc8b6802a803f007c00a80ef00360144b6d8121016e1e8c002804f0b2e24cc3d280cb000e010401085ed199e1c7c5a989df01423c9c47092a7108600e401e9721015605cc0ce852480432e4c651871f1682082c0568207183d007e00a80ef0036048404c80210bda01da00ac121003e005405c8021803602642f6808a80331c5c0434015802a001402780b900510056002804f000e048402880410036027405c80b127ba1e8c00a848521863e64b46803d02f600642f090cd0ae211e4110921b01a2042c15d81b105ca05340e48e408033006c00381210b6a073413e81b0802b02c43d18005009e02e42cb80fb0036001c02880310032034c2b685710a4a4374a918015019e009417080e2802b008400a4019800a013c0039317003200ba018c56f259e00c201ec09d1c1a43342f1402fa072406c2348f8a803f014405c801b003e33542f68ca8803f001402780b90052001c00f802f003601142228f890b2e04840208053007a2e4c651865b011e))) (q (ReplayFast.packedGroup 3 0x1b94008801f004a000438b808701ea2a0c38d918f001a1d72007c011003e00940098a85001e2b8a001c01b000a0044012801519462aec38f804d00062d0200ac01b002236ac00d80990022007c0128717156e2f84222801d1b19004e00d802500b2004601d800a801b11140a98fa504a6236446d884910ae447c4d4804b04f6484c40e400b804a002c0068013001600645718657008203cc008800d003e2a14aa680148033006c0058019024a2b3200cc00d0016004e00980d72da1004e008800d001601040798013003e0a94aa6835c8027035c0064011801a002c02a8084801b002c00880190036004c00686370022) (q (ReplayFast.packedGroup 2 0x8142b4833901f201ac0b288850e2e1cb2001c003004a00042fa8aac8007004c13a8025000600042fa8a648017009400085f515bd001e00d80068007000c09c4009801a1c5c000800b00120202006c00101060016004800a8007001400540018016004c00185f5001e000438b8011004a2b62000c0030bea) (ReplayFast.packedGroup 1 0x208011000a000400380250002000c2fa8ad28007002c00b800b0026002400080032892495c3ae81052306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36745 : (runProg 6 (evenMask 217) (s36745,get4 s36745 0) p36745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h84 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z7641,(R u1 Z3 1)⟩,⟨(R u7 Z710 7),(R Z4579 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1438 84),(R (R Z5507 u120 120) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2295,Z6832,Z2295,Z2295⟩⟩,⟨⟨(R u84 Z184 84),Z3665,Z7803,(R u84 Z184 84)⟩,⟨(R u84 Z892 84),Z4806,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1642,(R Z5737 u127 127),Z1642,Z1642⟩,⟨(R u121 Z2535 121),Z6950,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4030,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u117 Z1056 117),Z5216,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u36 Z1828 36),(R Z5990 u28 28),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u84 Z2707 84),Z7181,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z548,Z4342,Z548,Z548⟩,⟨(R u57 Z1242 57),Z5346,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z6594,Z2024,Z2024⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7437,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3491,(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z748 71),Z4654,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1496 u125 125),Z5549,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),Z6857,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u78 Z287 78),Z3757,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z917,Z4836,Z917,Z917⟩,⟨(R u1 Z1672 1),Z5774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6981,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z415 65),Z4213,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1105,Z5237,Z1105,Z1105⟩,⟨Z1899,Z6082,Z1899,Z1899⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7256 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z584,Z4391,Z584,Z584⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5401,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6719,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3200 126),Z7461,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R Z7738 u28 28),(R u1 Z38 1)⟩,⟨(R u78 Z795 78),Z4702,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1557,Z5610,Z1557,Z1557⟩,⟨(R Z2423 u43 43),Z6885,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 Z312 7),Z3854,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z999 84),Z4876,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u36 Z1726 36),Z5826,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2642,Z7010,Z2642,Z2642⟩⟩,⟨⟨(R u78 Z467 78),Z4248,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u7 Z1146 7),(R Z5274 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z6306,Z1954,Z1954⟩,⟨Z2888,(R Z7322 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z628 78),Z4443,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1370,(R Z5428 u120 120),Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z6745,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3317,Z7510,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R Z7760 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4777,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1603 u127 127),(R Z5642 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2482,Z6910,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z330 71),Z3923,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1015 84),(R Z4901 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨Z2663,Z7075,Z2663,Z2663⟩⟩,⟨⟨Z499,Z4291,Z499,Z499⟩,⟨Z1196,Z5305,Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z6450,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7365,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4535,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1421,Z5467,Z1421,Z1421⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6783 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3357,(R Z7589 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3428,(R Z7646 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z719 7),Z4621,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z5514,Z1447,Z1447⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6840 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3696,Z7815,(R u7 (R u1 Z205 1) 7)⟩,⟨Z899,Z4813,Z899,Z899⟩,⟨Z1650,Z5745,Z1650,Z1650⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6961 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4044,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u117 Z1064 117),(R Z5221 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6006,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u117 Z2761 117),Z7199,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u44 Z555 44),Z4348,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 Z1270 121),(R Z5370 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2041 36),Z6626,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7444 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z7705,(R u65 Z26 65)⟩,⟨Z758,(R Z4664 u120 120),Z758,Z758⟩,⟨(R u126 Z1530 126),Z5566,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2382 126),Z6862,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u78 Z291 78),Z3784,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z942 u20 20),Z4852,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5780 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2610,Z6986,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z424 65),Z4223,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1125 u118 118),(R Z5244 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1905 117),Z6126,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2842,Z7273,Z2842,Z2842⟩⟩,⟨⟨(R Z594 u108 108),Z4403,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1328,Z5406,Z1328,Z1328⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),Z7472,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R Z7742 u28 28),(R u1 Z42 1)⟩,⟨(R u78 Z799 78),(R Z4722 u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1566,Z5615,Z1566,Z1566⟩,⟨Z2429,Z6889,Z2429,Z2429⟩⟩,⟨⟨(R u7 Z317 7),Z3861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1003 84),(R Z4882 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1744,(R (R Z5836 u120 120) u127 127),Z1744,Z1744⟩,⟨Z2646,Z7020,Z2646,Z2646⟩⟩,⟨⟨Z476,Z4259,Z476,Z476⟩,⟨(R u71 Z1161 71),Z5286,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z6358,Z1963,Z1963⟩,⟨(R u57 Z2940 57),Z7337,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4458 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1375,Z5436,Z1375,Z1375⟩,⟨(R Z2183 u108 108),Z6753,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3322,(R Z7522 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3613,(R Z7768 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4782,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R (R Z5651 u120 120) u127 127),Z1614,Z1614⟩,⟨Z2495,Z6920,Z2495,Z2495⟩⟩,⟨⟨Z334,Z3983,Z334,Z334⟩,⟨(R u84 Z1019 84),Z5198,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1805 107),(R Z5862 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2668,(R Z7108 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z518 u43 43),(R Z4304 u120 120),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1205 u20 20),Z5316,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),Z6506,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7383,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4547,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u84 Z1425 84),Z5481,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6791,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,Z7654,(R u1 Z13 1)⟩,⟨(R u7 Z725 7),Z4631,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5534,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2325,(R Z6845 u28 28),Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3733,Z7830,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z904 84),Z4820,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1654,Z5762,Z1654,Z1654⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6971,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4192,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1077,Z5227,Z1077,Z1077⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6026,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u44 Z564 44),Z4362,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u121 Z1277 121),Z5376,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2054,Z6666,Z2054,Z2054⟩,⟨Z3104,(R Z7448 u28 28),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7724,(R u65 Z30 65)⟩,⟨(R Z780 u14 14),Z4675,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1539 126),Z5575,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6867,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z3821,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z947 84),Z4857,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1701 65),(R (R Z5787 u120 120) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z6994 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u65 Z431 65),Z4231,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,Z5261,Z1129,Z1129⟩,⟨Z1919,Z6162,Z1919,Z1919⟩,⟨Z2850,Z7292,Z2850,Z2850⟩⟩,⟨⟨(R Z598 u108 108),(R Z4419 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1340,(R Z5411 u127 127),Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z6735,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7489,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3570,(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨Z811,(R Z4730 u127 127),Z811,Z811⟩,⟨Z1582,(R Z5629 u120 120),Z1582,Z1582⟩,⟨(R u107 Z2438 107),Z6893,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1007 84),(R Z4888 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨Z2652,Z7026,Z2652,Z2652⟩⟩,⟨⟨Z481,Z4272,Z481,Z481⟩,⟨(R u71 Z1169 71),Z5292,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u118 118),Z6374,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7348,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z679 78),Z4464,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1384,Z5454,Z1384,Z1384⟩,⟨(R Z2188 u108 108),Z6757,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3328,(R Z7529 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3619,Z7777,(R u71 (R u65 Z115 65) 71)⟩,⟨Z873,Z4792,Z873,Z873⟩,⟨Z1633,(R Z5714 u120 120),Z1633,Z1633⟩,⟨(R Z2503 u108 108),Z6926,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),Z3998,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,(R Z5205 u120 120),Z1023,Z1023⟩,⟨(R u44 (R u36 Z1820 36) 44),(R (R Z5872 u120 120) u127 127),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u36 Z2674 36),(R Z7130 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u107 Z526 107),Z4315,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1213 84),Z5330,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),(R Z6534 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z7396,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z699 78),Z4561,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u84 Z1429 84),(R Z5491 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2255 44),(R Z6808 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3384,Z7605,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R Z7688 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z4644,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1484,Z5540,Z1484,Z1484⟩,⟨Z2336,Z6849,Z2336,Z2336⟩⟩,⟨⟨(R Z268 u14 14),Z3741,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z908,Z4830,Z908,Z908⟩,⟨Z1658,Z5768,Z1658,Z1658⟩,⟨Z2576,Z6975,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z392 1),Z4202,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u54 Z1083 54),(R Z5232 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1894 u53 53),Z6058,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7248 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z577,Z4372,Z577,Z577⟩,⟨Z1288,(R Z5394 u120 120),Z1288,Z1288⟩,⟨(R Z2078 u100 100),Z6713,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3119,Z7454,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7733 u28 28),(R u65 Z34 65)⟩,⟨(R u78 Z788 78),Z4687,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5586 u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2401,Z6876,Z2401,Z2401⟩⟩,⟨⟨(R u7 Z306 7),Z3830,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z958,Z4863,Z958,Z958⟩,⟨Z1712,(R Z5820 u120 120),Z1712,Z1712⟩,⟨Z2632,Z7003,Z2632,Z2632⟩⟩,⟨⟨Z450,(R Z4243 u120 120),Z450,Z450⟩,⟨(R u7 Z1139 7),(R Z5267 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6214,Z1931,Z1931⟩,⟨(R u54 Z2879 54),Z7308,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R Z621 u14 14),Z4430,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1363 u28 28),Z5421,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2126 121),Z6740,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3302 126),(R Z7502 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3577,(R Z7752 u28 28),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),Z4771,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1591,(R Z5637 u127 127),Z1591,Z1591⟩,⟨(R u44 Z2459 44),Z6898,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 Z326 71),Z3882,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1011 84),(R Z4893 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1761 u100 100),(R Z5850 u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z7044,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z485 78),Z4284,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u71 Z1175 71),(R Z5300 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z6410 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),(R Z7355 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4523,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1390,(R Z5461 u120 120),Z1390,Z1390⟩,⟨(R u107 Z2232 107),Z6771,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3351,Z7567,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3647,Z7789,Z141⟩,⟨(R Z885 u20 20),Z4799,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1638,Z5730,Z1638,Z1638⟩,⟨Z2507,Z6939,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1049 u53 53),Z5209,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u36 Z1824 36),Z5970,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2683 36),Z7155,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u107 Z538 107),Z4328,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1225 84),(R Z5337 u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),(R Z6550 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),(R Z7424 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4567,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1433,(R Z5498 u127 127),Z1433,Z1433⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6816,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3390,(R Z7633 u28 28),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z7642,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z4582,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1439,(R Z5508 u127 127),Z1439,Z1439⟩,⟨Z2310,Z6834,Z2310,Z2310⟩⟩,⟨⟨(R Z189 u100 100),Z3670,Z7806,(R Z189 u100 100)⟩,⟨(R u84 Z894 84),Z4807,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1643,(R Z5740 u120 120),Z1643,Z1643⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6953,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4031,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u117 Z1058 117),Z5217,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5994,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7192 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u44 Z550 44),Z4343,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u57 Z1248 57),Z5363,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z7439,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7695 u28 28),(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4655,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1497 u125 125),(R Z5550 u127 127),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z6858,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u78 Z288 78),Z3763,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z932,(R Z4837 u127 127),Z932,Z932⟩,⟨(R u1 Z1674 1),(R Z5776 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2602,(R Z6982 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z418 65),Z4214,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,Z5239,Z1108,Z1108⟩,⟨(R u117 Z1900 117),Z6094,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2825,Z7258,Z2825,Z2825⟩⟩,⟨⟨Z586,Z4392,Z586,Z586⟩,⟨Z1317,(R Z5402 u127 127),Z1317,Z1317⟩,⟨Z2083,(R Z6721 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3202 126),Z7463,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,(R Z7739 u28 28),(R u1 Z39 1)⟩,⟨(R u78 Z796 78),Z4703,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1559,Z5611,Z1559,Z1559⟩,⟨(R Z2426 u43 43),Z6886,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u7 Z314 7),Z3858,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1000 84),Z4877,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1728 36),(R Z5827 u127 127),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2643,Z7016,Z2643,Z2643⟩⟩,⟨⟨Z470,(R Z4250 u127 127),Z470,Z470⟩,⟨(R u7 Z1148 7),Z5275,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1955,(R Z6310 u28 28),Z1955,Z1955⟩,⟨(R u54 Z2891 54),Z7332,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u78 Z629 78),Z4444,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1372,Z5429,Z1372,Z1372⟩,⟨(R (R Z2161 u46 46) u58 58),Z6746,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z7511,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R Z7761 u28 28),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4778,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1604 u127 127),(R Z5644 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2488,Z6911,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z331 71),Z3931,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1016 84),(R (R Z4902 u120 120) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u36 Z1771 36),(R Z5856 u127 127),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,Z7077,Z2665,Z2665⟩⟩,⟨⟨Z514,Z4292,Z514,Z514⟩,⟨Z1197,(R Z5310 u120 120),Z1197,Z1197⟩,⟨(R u7 Z1993 7),Z6486,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7370,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4541 u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1422 84),(R Z5470 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6785,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3372,(R Z7590 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3430,(R Z7647 u28 28),(R u1 Z9 1)⟩,⟨(R u7 Z720 7),Z4623,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1461,Z5515,Z1461,Z1461⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6841 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3708,Z7821,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z901 84),Z4815,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1651,(R Z5750 u120 120),Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z6962,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4046 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u117 Z1067 117),Z5222,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6010,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u117 Z2764 117),Z7200,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z557,Z4351,Z557,Z557⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2042 36),Z6634,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3071,(R Z7445 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z7713,(R u65 Z27 65)⟩,⟨Z777,Z4666,Z777,Z777⟩,⟨(R u126 Z1533 126),(R Z5569 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6863,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z292,Z3787,Z292,Z292⟩,⟨Z943,Z4853,Z943,Z943⟩,⟨(R u65 Z1695 65),Z5781,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2611 u118 118),Z6987,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z427 65),Z4224,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u118 118),Z5245,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1909 117),(R Z6130 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2843,Z7275,Z2843,Z2843⟩⟩,⟨⟨(R Z595 u108 108),(R Z4411 u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1336,(R Z5407 u127 127),Z1336,Z1336⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6732,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3209 126),Z7481,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R Z7743 u28 28),(R u1 Z43 1)⟩,⟨(R u78 Z800 78),(R Z4723 u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1579,(R Z5616 u127 127),Z1579,Z1579⟩,⟨Z2431,Z6890,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z318 71),Z3862,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1004 84),Z4883,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1746,(R Z5837 u127 127),Z1746,Z1746⟩,⟨Z2647,Z7022,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z477 78),Z4260,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1163 71),Z5287,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1968,(R Z6362 u28 28),Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7338,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z641,(R Z4459 u120 120),Z641,Z641⟩,⟨Z1378,Z5437,Z1378,Z1378⟩,⟨(R Z2185 u108 108),(R Z6754 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3323,(R Z7523 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3614,Z7769,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R Z4783 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5652 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6921,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z335 7),Z3984,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1020 84),Z5200,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1808 107),(R Z5866 u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u36 Z2669 36),Z7112,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R Z519 u43 43),Z4306,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1207 u20 20),Z5320,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1998,Z6514,Z1998,Z1998⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7389,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z693 78),Z4548,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1426,Z5482,Z1426,Z1426⟩,⟨(R u107 Z2241 107),Z6794,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3378,(R Z7595 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3449,Z7655,(R u1 Z14 1)⟩,⟨(R u71 Z733 71),(R Z4637 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5535,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2330,(R Z6846 u28 28),Z2330,Z2330⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3735,Z7835,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z905 84),(R Z4823 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1655,Z5763,Z1655,Z1655⟩,⟨Z2560,(R Z6972 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z386,Z4194,Z386,Z386⟩,⟨Z1079,Z5228,Z1079,Z1079⟩,⟨(R u36 Z1837 36),Z6030,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7222,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z573,Z4364,Z573,Z573⟩,⟨(R u121 Z1279 121),(R Z5379 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2058,Z6682,Z2058,Z2058⟩,⟨Z3106,(R Z7450 u28 28),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,Z7725,(R u65 Z31 65)⟩,⟨Z783,(R Z4681 u120 120),Z783,Z783⟩,⟨(R u126 Z1541 126),(R Z5576 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2391 126),Z6869,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z303 7),Z3823,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z948 84),Z4860,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1703 65),(R Z5788 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z6995 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z436,Z4232,Z436,Z436⟩,⟨(R u7 Z1132 7),Z5262,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6190,Z1924,Z1924⟩,⟨(R u117 Z2863 117),Z7295,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z599,(R Z4420 u127 127),Z599,Z599⟩,⟨Z1341,(R Z5415 u120 120),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6737,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7491 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z4768,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1584,Z5632,Z1584,Z1584⟩,⟨(R u107 Z2440 107),Z6894,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1008 84),Z4889,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,(R Z5842 u127 127),Z1758,Z1758⟩,⟨Z2655,Z7028,Z2655,Z2655⟩⟩,⟨⟨Z482,Z4275,Z482,Z482⟩,⟨(R u71 Z1171 71),(R Z5295 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u118 118),Z6382,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2949 121),Z7350,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4466 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1386,Z5456,Z1386,Z1386⟩,⟨(R u107 Z2226 107),Z6759,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3333,Z7534,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3620,Z7779,(R u71 (R u65 Z125 65) 71)⟩,⟨Z881,Z4793,Z881,Z881⟩,⟨Z1634,Z5715,Z1634,Z1634⟩,⟨Z2504,Z6927,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z339 7),Z3999,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1044,Z5206,Z1044,Z1044⟩,⟨(R u36 Z1821 36),Z5954,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2677,(R Z7132 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u107 Z529 107),Z4316,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1219 84),Z5333,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2013 71),(R Z6538 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7404,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4562,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1430,(R Z5493 u127 127),Z1430,Z1430⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6810,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,(R Z7689 u28 28),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z4647 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1487,Z5544,Z1487,Z1487⟩,⟨Z2339,Z6851,Z2339,Z2339⟩⟩,⟨⟨(R Z269 u14 14),Z3752,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z909,Z4831,Z909,Z909⟩,⟨Z1659,(R Z5771 u120 120),Z1659,Z1659⟩,⟨(R u54 Z2579 54),Z6976,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z396 1),Z4203,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨(R Z1895 u53 53),(R Z6062 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7249 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z578,Z4379,Z578,Z578⟩,⟨Z1296,Z5397,Z1296,Z1296⟩,⟨(R (R Z2079 u100 100) u120 120),Z6714,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R Z3120 u108 108),Z7455,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R Z7734 u28 28),Z35⟩,⟨Z790,Z4688,Z790,Z790⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5602,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2404,Z6881,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z308 7),Z3833,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z969,(R Z4865 u120 120),Z969,Z969⟩,⟨(R u36 Z1714 36),(R Z5822 u127 127),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2634,Z7004,Z2634,Z2634⟩⟩,⟨⟨Z454,(R Z4244 u120 120),Z454,Z454⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1934 54),Z6226,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2882 54),Z7309,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R Z624 u14 14),Z4431,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1364 u28 28),Z5423,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2128 121),Z6741,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3303 126),Z7503,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),Z4773,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1600,Z5638,Z1600,Z1600⟩,⟨(R u44 Z2461 44),Z6899,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u71 Z327 71),Z3883,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1012 84),(R Z4895 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1762 u100 100),(R (R Z5851 u120 120) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2659,Z7051,Z2659,Z2659⟩⟩,⟨⟨Z486,Z4285,Z486,Z486⟩,⟨Z1182,Z5301,Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z6418,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7356 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4527,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1391,(R Z5463 u127 127),Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3352,(R Z7568 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3649,Z7798,(R Z162 u20 20)⟩,⟨(R Z887 u20 20),Z4800,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1639,Z5732,Z1639,Z1639⟩,⟨(R u57 Z2509 57),Z6940,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4020,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1051,Z5211,Z1051,Z1051⟩,⟨(R u36 Z1825 36),Z5974,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2694,Z7164,Z2694,Z2694⟩⟩,⟨⟨Z540,Z4331,Z540,Z540⟩,⟨(R Z1232 u120 120),(R Z5339 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2021 71),(R Z6558 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7425,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4571,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u84 Z1434 84),Z5501,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6818,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3412,Z7634,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R Z7643 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z4584,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1440 84),Z5510,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6837,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨Z194,Z3686,Z7809,Z194⟩,⟨Z895,(R Z4810 u120 120),Z895,Z895⟩,⟨Z1646,Z5741,Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z6958,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4039 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1060,(R Z5219 u120 120),Z1060,Z1060⟩,⟨(R u36 Z1830 36),Z5998,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u117 Z2757 117),Z7195,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z551,Z4344,Z551,Z551⟩,⟨(R u121 Z1265 121),Z5365,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2035 36),Z6610,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7442,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,Z7699,(R u65 Z24 65)⟩,⟨(R u71 Z751 71),(R Z4661 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1498 u125 125),Z5560,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),Z6860,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨Z289,Z3776,Z289,Z289⟩,⟨(R Z938 u20 20),Z4849,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1689 65),Z5777,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u118 118),Z6983,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u65 Z421 65),Z4215,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨Z2830,Z7260,Z2830,Z2830⟩⟩,⟨⟨Z589,Z4396,Z589,Z589⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z6723,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),Z7468,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R Z7740 u28 28),(R u1 Z40 1)⟩,⟨(R u78 Z797 78),(R Z4707 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1560,Z5612,Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z6887,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u7 Z315 7),Z3859,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1001 84),Z4878,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1729,Z5830,Z1729,Z1729⟩,⟨Z2644,Z7017,Z2644,Z2644⟩⟩,⟨⟨(R u78 Z472 78),(R Z4251 u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u7 Z1149 7),(R Z5276 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6342,Z1957,Z1957⟩,⟨(R u54 Z2894 54),(R Z7333 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u78 Z631 78),Z4447,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1373,Z5432,Z1373,Z1373⟩,⟨Z2171,Z6749,Z2171,Z2171⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3596,(R Z7762 u28 28),Z87⟩,⟨(R u65 Z851 65),Z4779,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1605 u127 127),Z5645,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2489,Z6917,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1017 84),Z5193,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u43 43),(R Z5860 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2666,Z7080,Z2666,Z2666⟩⟩,⟨⟨(R Z515 u43 43),Z4295,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1203 u20 20),(R (R Z5311 u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R Z6494 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7372,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4543 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1423,Z5471,Z1423,Z1423⟩,⟨(R (R u107 Z2238 107) u108 108),Z6786,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3373,(R Z7591 u28 28),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R Z7649 u28 28),(R u1 Z10 1)⟩,⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5518 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6842 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3710,Z7824,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),Z4816,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1652,(R (R Z5751 u120 120) u127 127),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6964,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4047 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1070,Z5224,Z1070,Z1070⟩,⟨(R u36 Z1834 36),Z6018,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7203,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u44 Z559 44),(R Z4359 u120 120),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u121 Z1274 121),(R Z5372 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2044,Z6642,Z2044,Z2044⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7446 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z7715,(R u65 Z28 65)⟩,⟨Z778,Z4668,Z778,Z778⟩,⟨(R u126 Z1535 126),(R Z5571 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),Z6864,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u78 Z293 78),Z3789,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z944 84),Z4854,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1698 65),(R Z5782 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u118 118),(R Z6992 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u65 Z428 65),Z4227,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u118 118),(R Z5246 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1911 117),Z6138,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2848 u53 53),Z7276,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4412 u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1337,(R Z5409 u120 120),Z1337,Z1337⟩,⟨(R u121 Z2115 121),Z6733,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7482,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R Z7745 u28 28),(R u1 Z44 1)⟩,⟨Z803,(R Z4724 u120 120),Z803,Z803⟩,⟨Z1580,Z5625,Z1580,Z1580⟩,⟨(R u107 Z2432 107),(R Z6891 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1005 84),(R Z4886 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1755,Z5838,Z1755,Z1755⟩,⟨Z2649,Z7024,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z478 78),Z4263,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z1165 71),(R Z5289 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1971 u118 118),Z6366,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2946 57),Z7340,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z644,(R Z4460 u120 120),Z644,Z644⟩,⟨Z1379,(R Z5440 u120 120),Z1379,Z1379⟩,⟨(R Z2186 u108 108),Z6755,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3325,(R Z7524 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3615,Z7771,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z4788,Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5710,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u108 108),(R Z6922 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),Z3995,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1021 84),Z5201,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1814 u100 100),(R (R Z5867 u120 120) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2671,Z7115,Z2671,Z2671⟩⟩,⟨⟨Z522,Z4308,Z522,Z522⟩,⟨(R u84 Z1209 84),(R Z5324 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),Z6526,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7390,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4551 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1427,(R Z5485 u120 120),Z1427,Z1427⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6798,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,Z7657,(R u1 Z15 1)⟩,⟨(R u71 Z736 71),(R Z4639 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1473 u61 61),Z5536,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2332,(R Z6847 u28 28),Z2332,Z2332⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3737,Z7846,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z906 84),(R Z4825 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1656,(R Z5765 u120 120),Z1656,Z1656⟩,⟨(R u54 Z2567 54),Z6973,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z387,Z4195,Z387,Z387⟩,⟨(R u54 Z1080 54),Z5229,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6046,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7227,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z574,(R Z4367 u127 127),Z574,Z574⟩,⟨(R u121 Z1280 121),Z5380,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6686,Z2071,Z2071⟩,⟨Z3115,(R Z7451 u28 28),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7730,(R u65 Z32 65)⟩,⟨(R u78 Z785 78),(R Z4683 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5579,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6872,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z950 84),Z4861,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1704 65),Z5817,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨(R u7 Z1135 7),(R Z5265 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,(R Z6194 u28 28),Z1925,Z1925⟩,⟨(R u117 Z2864 117),Z7301,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z615,Z4427,Z615,Z615⟩,⟨Z1358,(R (R Z5416 u120 120) u127 127),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7494,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3574,(R Z7749 u28 28),(R u65 Z64 65)⟩,⟨(R u1 Z817 1),Z4769,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,(R Z5635 u120 120),Z1585,Z1585⟩,⟨(R Z2451 u127 127),Z6895,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3880,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1009 84),(R Z4891 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1759 u100 100),(R Z5844 u120 120),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2656,Z7030,Z2656,Z2656⟩⟩,⟨⟨(R u78 Z483 78),Z4276,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u71 Z1172 71),Z5296,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R Z7353 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4467 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1388,Z5457,Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z6762,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3339,Z7537,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,Z7780,(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,(R Z4796 u120 120),Z882,Z882⟩,⟨Z1635,Z5726,Z1635,Z1635⟩,⟨(R Z2505 u108 108),Z6929,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1046 u53 53),(R Z5207 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u36 Z1822 36),Z5958,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2678 36),Z7145,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u107 Z532 107),Z4319,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1220 84),Z5334,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2016 71),(R Z6542 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7413 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4563,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u84 Z1431 84),(R Z5496 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6811,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3386,Z7615,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R Z7690 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z745 71),(R Z4648 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1490,Z5545,Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6854,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z270,Z3754,Z270,Z270⟩,⟨Z910,Z4832,Z910,Z910⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),Z6979,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z4211,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u54 Z1089 54),(R Z5234 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1897 u53 53),Z6070,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7250 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z580,Z4383,Z580,Z580⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u120 120),Z6716,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),Z7456,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R Z7735 u28 28),(R u1 Z36 1)⟩,⟨Z791,(R Z4691 u127 127),Z791,Z791⟩,⟨Z1553,(R Z5605 u120 120),Z1553,Z1553⟩,⟨Z2411,Z6883,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z309 7),Z3835,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z997 84),Z4866,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1723 36),Z5823,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2635,Z7006,Z2635,Z2635⟩⟩,⟨⟨Z456,Z4246,Z456,Z456⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,(R Z6254 u28 28),Z1937,Z1937⟩,⟨Z2884,Z7314,Z2884,Z2884⟩⟩,⟨⟨Z625,Z4432,Z625,Z625⟩,⟨(R Z1365 u28 28),Z5424,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z6742,Z2136,Z2136⟩,⟨(R u126 Z3306 126),Z7505,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R Z7754 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4774,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1601 u127 127),(R Z5640 u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,Z6900,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z328 71),Z3885,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1013 84),Z4896,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,(R Z5852 u127 127),Z1763,Z1763⟩,⟨Z2660,Z7062,Z2660,Z2660⟩⟩,⟨⟨Z490,Z4286,Z490,Z490⟩,⟨Z1184,(R Z5302 u127 127),Z1184,Z1184⟩,⟨(R u7 Z1987 7),Z6430,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7357 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4531,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1392,Z5465,Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z6774,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3651,Z7800,(R u84 Z179 84)⟩,⟨Z889,Z4803,Z889,Z889⟩,⟨Z1640,(R Z5735 u120 120),Z1640,Z1640⟩,⟨(R u57 Z2515 57),Z6945,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4022,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u117 Z1053 117),Z5212,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5978,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u84 Z2696 84),Z7172,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z546,Z4332,Z546,Z546⟩,⟨Z1235,Z5342,Z1235,Z1235⟩,⟨(R u71 Z2022 71),(R Z6562 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z7427,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z705,(R Z4577 u120 120),Z705,Z705⟩,⟨(R u84 Z1435 84),(R Z5502 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2261 44),Z6822,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3413,Z7636,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,(R Z7645 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R Z4587 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1443,Z5511,Z1443,Z1443⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6839 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3689,Z7810,(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,(R Z4812 u127 127),Z897,Z897⟩,⟨Z1649,(R Z5742 u127 127),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z6959,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4042,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u117 Z1062 117),Z5220,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u36 Z1831 36),Z6002,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u117 Z2758 117),Z7197,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u44 Z553 44),Z4347,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1268 121),Z5367,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2036 36),Z6622,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z3059 121),Z7443,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,Z7703,(R u65 Z25 65)⟩,⟨Z754,(R Z4663 u120 120),Z754,Z754⟩,⟨(R Z1499 u125 125),(R Z5563 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2380 126),Z6861,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u78 Z290 78),Z3780,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z940 u20 20),Z4851,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5778 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u118 118),Z6985,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),Z4216,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1124 u118 118),Z5242,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1903 117),Z6118,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2834,Z7265,Z2834,Z2834⟩⟩,⟨⟨Z593,Z4399,Z593,Z593⟩,⟨Z1326,(R Z5405 u120 120),Z1326,Z1326⟩,⟨(R u57 Z2091 57),Z6724,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),Z7469,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R Z7741 u28 28),(R u1 Z41 1)⟩,⟨(R u78 Z798 78),(R Z4721 u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1564,(R Z5614 u120 120),Z1564,Z1564⟩,⟨(R u107 Z2428 107),Z6888,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 Z316 7),Z3860,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1002 84),(R Z4880 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,(R Z5835 u120 120),Z1743,Z1743⟩,⟨Z2645,Z7019,Z2645,Z2645⟩⟩,⟨⟨(R u78 Z473 78),Z4255,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,Z6354,Z1961,Z1961⟩,⟨Z2897,Z7334,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z632 78),Z4451,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1374,Z5433,Z1374,Z1374⟩,⟨Z2180,Z6750,Z2180,Z2180⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3612,(R Z7766 u28 28),Z88⟩,⟨(R u65 Z853 65),(R Z4781 u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,(R Z5650 u120 120),Z1606,Z1606⟩,⟨Z2490,Z6918,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z333 71),Z3982,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1018 84),Z5197,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1802 107),(R (R Z5861 u120 120) u127 127),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2667,(R Z7097 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R Z517 u43 43),(R Z4303 u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1204 u20 20),(R Z5312 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1996 7),Z6502,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7375,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z691 78),Z4546,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1424,(R Z5472 u127 127),Z1424,Z1424⟩,⟨(R (R u107 Z2239 107) u108 108),Z6788,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3375,(R Z7592 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R Z7650 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5519,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2323,(R Z6843 u28 28),Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3713,Z7825,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z903 84),Z4819,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1653,(R Z5752 u127 127),Z1653,Z1653⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6965,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4191,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1076,Z5225,Z1076,Z1076⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6022,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7208,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4360 u120 120),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u121 Z1276 121),Z5375,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2047 36),Z6646,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3102,(R Z7447 u28 28),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,Z7716,(R u65 Z29 65)⟩,⟨(R Z779 u14 14),(R Z4670 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5574 u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2388 126),Z6866,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨(R u84 Z945 84),(R Z4856 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1700 65),(R Z5786 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,(R Z6993 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z430 65),Z4228,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u118 118),Z5258,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1914 117),Z6142,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2849 u53 53),Z7286,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R Z597 u108 108),Z4416,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1339,Z5410,Z1339,Z1339⟩,⟨(R u121 Z2117 121),Z6734,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7488,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R Z7746 u28 28),(R u1 Z45 1)⟩,⟨Z809,(R (R Z4727 u120 120) u127 127),Z809,Z809⟩,⟨Z1581,Z5626,Z1581,Z1581⟩,⟨(R u107 Z2434 107),Z6892,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1006 84),Z4887,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1756,(R Z5840 u120 120),Z1756,Z1756⟩,⟨Z2651,Z7025,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z479 78),Z4271,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u118 118),Z6370,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2947 57),(R Z7343 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,Z4462,Z651,Z651⟩,⟨Z1381,Z5441,Z1381,Z1381⟩,⟨Z2187,Z6756,Z2187,Z2187⟩,⟨Z3326,(R Z7526 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3616,Z7774,(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z4789,Z864,Z864⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5711,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2502 u108 108),Z6923,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z337 7),Z3996,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1022 84),Z5202,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u36 Z1819 36),(R Z5868 u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2672 36),(R Z7129 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4311 u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1210,Z5327,Z1210,Z1210⟩,⟨(R u71 Z2010 71),Z6530,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7391,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4559,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u84 Z1428 84),Z5488,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2254 44),Z6799,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3382,Z7603,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,Z7687,(R u1 Z17 1)⟩,⟨(R u71 Z739 71),(R Z4640 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1476,(R Z5539 u120 120),Z1476,Z1476⟩,⟨Z2334,Z6848,Z2334,Z2334⟩⟩,⟨⟨Z247,Z3739,Z7847,Z247⟩,⟨Z907,Z4828,Z907,Z907⟩,⟨Z1657,(R Z5767 u127 127),Z1657,Z1657⟩,⟨(R u54 Z2573 54),Z6974,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4199,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1082,Z5230,Z1082,Z1082⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7241,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z575,Z4371,Z575,Z575⟩,⟨Z1282,Z5391,Z1282,Z1282⟩,⟨(R (R Z2077 u100 100) u120 120),Z6710,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R Z3118 u108 108),(R Z7452 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3522,Z7732,(R u65 Z33 65)⟩,⟨(R u78 Z787 78),(R Z4684 u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u126 Z1544 126),(R Z5584 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6875,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z3825,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z952 84),Z4862,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1706,Z5818,Z1706,Z1706⟩,⟨Z2626,(R Z6999 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z443,(R Z4241 u120 120),Z443,Z443⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z6206,Z1928,Z1928⟩,⟨(R (R Z2876 u120 120) u127 127),Z7302,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z620 u14 14),Z4429,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1362 u28 28),Z5420,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6739,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7501,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),Z4770,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1590,Z5636,Z1590,Z1590⟩,⟨Z2454,Z6896,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1010 84),Z4892,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1760 u100 100),Z5845,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2657,Z7036,Z2657,Z2657⟩⟩,⟨⟨(R u78 Z484 78),Z4283,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u71 Z1174 71),(R Z5297 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z6406,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R Z7354 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4515,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1389,Z5458,Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R Z6769 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3341,Z7547,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3645,Z7788,(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z4797,Z884,Z884⟩,⟨Z1637,(R Z5729 u120 120),Z1637,Z1637⟩,⟨(R Z2506 u108 108),Z6931,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z341 7),Z4017,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1047 u53 53),Z5208,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5962,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2680 36),Z7153,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u107 Z535 107),Z4327,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1222,Z5335,Z1222,Z1222⟩,⟨(R u71 Z2018 71),(R Z6546 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7416,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4564,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1432,Z5497,Z1432,Z1432⟩,⟨(R u44 Z2258 44),Z6813,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3388,Z7616,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R Z7691 u28 28),(R u65 Z21 65)⟩,⟨(R u71 Z746 71),Z4651,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1495 u125 125),(R Z5548 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z6856,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R Z272 u14 14),Z3756,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z915,(R Z4835 u120 120),Z915,Z915⟩,⟨(R u1 Z1666 1),(R Z5773 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z6980,Z2589,Z2589⟩⟩,⟨⟨(R u1 Z402 1),Z4212,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1103,Z5236,Z1103,Z1103⟩,⟨Z1898,Z6074,Z1898,Z1898⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7252 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z583,Z4384,Z583,Z583⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5400 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6717,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z3123 u108 108),Z7458,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R Z7736 u28 28),(R u1 Z37 1)⟩,⟨Z794,(R Z4699 u120 120),Z794,Z794⟩,⟨Z1554,Z5606,Z1554,Z1554⟩,⟨Z2415,Z6884,Z2415,Z2415⟩⟩,⟨⟨(R u7 Z310 7),Z3837,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z998 84),(R Z4867 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u36 Z1724 36),(R Z5825 u120 120),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2637,Z7007,Z2637,Z2637⟩⟩,⟨⟨(R Z462 u14 14),Z4247,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1951,Z6294,Z1951,Z1951⟩,⟨Z2885,Z7320,Z2885,Z2885⟩⟩,⟨⟨(R u78 Z626 78),Z4439,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1366 u28 28),Z5425,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2140 44),Z6743,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7506,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R Z7757 u28 28),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z4776,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1602 u127 127),Z5641,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u44 Z2472 44),Z6905,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 Z329 71),Z3886,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1014 84),(R Z4897 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1764 u100 100),(R Z5854 u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2661,Z7063,Z2661,Z2661⟩⟩,⟨⟨Z493,Z4288,Z493,Z493⟩,⟨Z1191,(R Z5304 u120 120),Z1191,Z1191⟩,⟨(R u7 Z1990 7),Z6442,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7364,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4532,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1393,Z5466,Z1393,Z1393⟩,⟨(R u107 Z2235 107),Z6777,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3355,(R Z7588 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3663,Z7801,(R u84 Z181 84)⟩,⟨(R u84 Z891 84),Z4805,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1641,Z5736,Z1641,Z1641⟩,⟨(R u57 Z2521 57),Z6947,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4023,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,Z5214,Z1054,Z1054⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5986,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u84 Z2701 84),Z7176,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z547,Z4339,Z547,Z547⟩,⟨(R u57 Z1239 57),Z5345,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),(R Z6566 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z7431,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4578 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1437 84),(R Z5506 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6831,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3415,Z7637,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36745 ok36745)
