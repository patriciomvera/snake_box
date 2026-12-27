import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s40067 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1044936278015803404) (lf 90117)) (node (lf 125906229436549) (lf 14362001432) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295802051) (lf 1116992771199942710) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394310) (lf 1130511268542185492) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112710479093893) (lf 3219847) (lf 936849888300892192) (lf 112710479093893)) (node (lf 3020201997) (lf 7822338307344378200092) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921869) (lf 8265123235300205346880) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 1130507970812559392) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 12214255627) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 981879283881033772) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 9150593984532266614870) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099197104318) (lf 138001058758704) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319067) (lf 981870486713761816) (lf 1319067) (lf 1319067)) (node (lf 69823216705591) (lf 1116991671688314932) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 1103472077786349576) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 1103509466953613406) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3490135) (lf 828755799856988180) (lf 1335443)) (node (lf 11208532105) (lf 1144040757645852696) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 954865382698156090) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 1103473178237517846) (lf 16712016101) (lf 16712016101))) (node (node (lf 9961593105863934033926) (lf 123151744958475) (lf 891813892429758502) (lf 9961593105863934033926)) (node (lf 3154468903) (lf 1008892085552283676) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 126456722931776) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 1130500274499485732) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261025489527685140) (lf 981890277923356679) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040021) (lf 9150593986731289870426) (lf 2040021) (lf 2040021)) (node (lf 3293443) (lf 134702926594110) (lf 3293443) (lf 3293443))) (node (node (lf 53330676293661) (lf 837768490630152216) (lf 53330676293661) (lf 53330676293661)) (node (lf 1144019871287689398) (lf 9371783759039157452854) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123710025113761) (lf 1103496267042521096) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326247) (lf 8560009900915381501960) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 828759098526138390) (lf 9463472261)) (node (lf 15637815433) (lf 8412526031313100505116) (lf 15637815433) (lf 15637815433)) (node (lf 1908935) (lf 1008908578226700346) (lf 1908935) (lf 1908935)) (node (lf 630829) (lf 1130517865746268182) (lf 630829) (lf 630829))) (node (node (lf 5570224147) (lf 1026906483658555403) (lf 999903583229689918) (lf 5570224147)) (node (lf 3691421747) (lf 7822230229749414133804) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1103478676869480486) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120407060603027) (lf 1144030862041055243) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629418) (lf 7822284277342989189172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029675210) (lf 9150612004428334268512) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 1130512370872401982) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 100062672109592) (lf 2885984291) (lf 2885984291)) (node (lf 141300197630113) (lf 7896161326730020814902) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789635) (lf 1130494775330652172) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 6124985642184786214924) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 7453250302382673575962) (lf 9739988966106397196292)) (node (lf 90068884532267570048622602) (lf 7527109337371195686940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50032947060803) (lf 136351925076026) (lf 50032947060803) (lf 50032947060803)) (node (lf 974931) (lf 1130517866014703642) (lf 974931) (lf 974931))) (node (node (lf 46730922074117) (lf 954862082686615563) (lf 1044949475108126800) (lf 46730922074117)) (node (lf 12550824083) (lf 8412580083304722071596) (lf 12550824083) (lf 12550824083)) (node (lf 186922681647124) (lf 8486529211176512684116) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007229) (lf 1130531060959739942) (lf 2007229) (lf 2007229))) (node (node (lf 1279039888305586188) (lf 1117018059967332363) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12685107373) (lf 9371900851529957670964) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034767) (lf 139653412798566) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 1103496271203270726) (lf 3277079) (lf 3277079))) (node (node (lf 10773348923200854310916) (lf 1144019866924613656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 981884781439172662) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 1130485979774369812) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3350935) (lf 7453178237092054122508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3178833) (lf 8191264172823892541452) (lf 286727)) (node (lf 56628540203047) (lf 1144034160575987736) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377182403) (lf 9372062982216054931510) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266164902) (lf 1103496267847827476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112160656171140) (lf 3408255) (lf 8560181050895361425440) (lf 112160656171140)) (node (lf 103915460059277) (lf 8412670146501176623132) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 9371927879724791709760) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 1130512368859136032) (lf 2040053) (lf 2040053))) (node (node (lf 10256632912558071889926) (lf 954865381221548043) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512784544503578662) (lf 8486529189186280128556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038103) (lf 9150611998930776129622) (lf 14967038103) (lf 14967038103)) (node (lf 17249067201) (lf 1130511270421233712) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269911) (lf 85769020735512) (lf 1269911) (lf 1269911)) (node (lf 11732696719620923899950) (lf 9372062981116543303732) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 17114587351) (lf 1130496974085505032) (lf 17114587351) (lf 17114587351)) (node (lf 3244321) (lf 1130534363923857512) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1089541) (lf 3440987) (lf 999900282278887444) (lf 1089541)) (node (lf 15637815463) (lf 17046683672) (lf 15637815463) (lf 15637815463)) (node (lf 12027736550504854511622) (lf 8043744288718243676218) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 7449960547) (lf 1103478675795738646) (lf 7449960547) (lf 7449960547))) (node (node (lf 5435957261) (lf 774704900767711243) (lf 1044936279760633894) (lf 5435957261)) (node (lf 7449468967) (lf 1026906484061798428) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 1144019866924957760) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1130507971080994852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 105560230330379) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 8264961099116549947444) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909905947) (lf 125358956118106) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 138001998348358) (lf 3416479) (lf 3416479))) (node (node (lf 53330676293649) (lf 1026919677798285336) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 8043645207327418089526) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101206689) (lf 1103509461182251016) (lf 15101206689) (lf 15101206689)) (node (lf 3309867) (lf 828759097586614280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 891813891356016662) (lf 10000375941)) (node (lf 1044931881714614408) (lf 9371756723147742019612) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027366537) (lf 8486529196882861523002) (lf 14027366537) (lf 14027366537)) (node (lf 61030076833839) (lf 1130534358420930582) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 810742494416699403) (lf 936856486981271620) (lf 12013707411)) (node (lf 3691405347) (lf 6863008545114027376684) (lf 3691405347) (lf 3691405347)) (node (lf 5839151171) (lf 126457528238156) (lf 5839151171) (lf 5839151171)) (node (lf 17249018041) (lf 1103486373450989606) (lf 17249018041) (lf 17249018041))) (node (node (lf 120409073868947) (lf 1117010363385823243) (lf 120409073868947) (lf 120409073868947)) (node (lf 11584834533905444192282) (lf 864790091615698996) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101305051) (lf 136354475212896) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 1130525565012131902) (lf 3293453) (lf 3293453))) (node (node (lf 11208532131) (lf 954865381221548056) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595480224) (lf 116560447045686) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1035953273856082082) (lf 134702523580428) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473719) (lf 7010429357724455305228) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1188963496839159814) (lf 3473779) (lf 882806692369694746) (lf 1188963496839159814)) (node (lf 11544125602) (lf 8264979100320919928860) (lf 11544125602) (lf 11544125602)) (node (lf 99739700883462732043010058) (lf 112163071557696) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1130534358689366042) (lf 2023669) (lf 2023669))) (node (node (lf 99516339626131) (lf 12080021511) (lf 1071984267011932264) (lf 99516339626131)) (node (lf 169328347856916) (lf 9371810775139363586092) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916693) (lf 126458065109076) (lf 14295916693) (lf 14295916693)) (node (lf 69826438225983) (lf 134702523826218) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 103914386186381) (lf 868363) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 119858847760436) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701903) (lf 1144050653250650218) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424537) (lf 1130531063107223622) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499043) (lf 1117004865827602456) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 1008906379203444790) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1103472078591655956) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506497) (lf 7453223273088327909388) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 8559964871516177481748) (lf 548875)) (node (lf 10847144912193109417990) (lf 1117015860944044056) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14295801989) (lf 864793390150582330) (lf 14295801989) (lf 14295801989)) (node (lf 197919140266084) (lf 1130531059751780372) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 139275) (lf 85763786211339) (lf 8560081973902582349860) (lf 139275)) (node (lf 846773498580123812) (lf 9371900838335818137628) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 123158187999296) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 1130525562998865952) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 102261695397895) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 126455380754476) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101255893) (lf 9150621006130030886998) (lf 15101255893) (lf 15101255893)) (node (lf 1157564758855778496) (lf 1103496269726875696) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1826967) (lf 810742494416699416) (lf 1826967) (lf 1826967)) (node (lf 140200686117051) (lf 7896044233139708969014) (lf 140200686117051) (lf 140200686117051)) (node (lf 193520556818512) (lf 138001058430984) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178789) (lf 8559955857719852957704) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 7010483406417541988374) (lf 4630585349)) (node (lf 12416589989) (lf 7895981168451274506268) (lf 12416589989) (lf 12416589989)) (node (lf 127008023044291) (lf 9371909862027747311674) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181262891) (lf 1130507970141470742) (lf 7181262891) (lf 7181262891))) (node (node (lf 3288604689) (lf 837755296490422283) (lf 999900283755282474) (lf 3288604689)) (node (lf 35737416605713) (lf 1035913683316555804) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 8265096220299510841420) (lf 7449862223) (lf 7449862223)) (node (lf 17114783959) (lf 1130514568150859812) (lf 17114783959) (lf 17114783959))) (node (node (lf 50031738707987) (lf 1117004865827602443) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 9371765743541136310324) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224209946) (lf 14630600794) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 138002669437008) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516176400) (lf 1144013269854748696) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691389105) (lf 105565330604086) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 1130484879725854732) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 909828288926007304) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 1071957876451164182) (lf 13221666949)) (node (lf 1400875) (lf 8043600157037493141532) (lf 1400875) (lf 1400875)) (node (lf 1908945) (lf 9371972912422530613306) (lf 1908945) (lf 1908945)) (node (lf 69826438291503) (lf 1130494776270176282) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013756563) (lf 963864884028997643) (lf 936857586492899398) (lf 12013756563)) (node (lf 12282405043) (lf 100067101294636) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 139651667968076) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 1103490771497566246) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 14630469643) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816351084699) (lf 8412634130898297126964) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 126459138850916) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 1103490773510832196) (lf 3244303) (lf 3244303))) (node (node (lf 11476983971) (lf 1144016568389681176) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 8486466144289054965814) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 1130511268005314572) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 7674512144379207122956) (lf 3440955) (lf 3440955)))) (node (node (node (lf 352267) (lf 3375481) (lf 828752502127362080) (lf 352267)) (node (lf 1417261) (lf 7822284264148849655836) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 954868681233039424) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007219) (lf 1130494776672829472) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670533) (lf 837769590141796363) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 9150503889449974857772) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 8412697199984778100822) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884026638398) (lf 1130512369530224682) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 121506840682637) (lf 17046683659) (lf 121506840682637) (lf 121506840682637)) (node (lf 7084401006900703232156) (lf 9371954894725486215220) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825364418639) (lf 1103463281693196296) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195163) (lf 1130525565817438282) (lf 3195163) (lf 3195163))) (node (node (lf 11611185285) (lf 116555346771992) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1026920777712959542) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1130496974890811412) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 7010528436916257636364) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7010483405318030360596) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 15301640216) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 8043699252721969889338) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257893) (lf 1103469879702585366) (lf 15638257893) (lf 15638257893))) (node (node (lf 385035) (lf 105557411430411) (lf 828755801064947750) (lf 385035)) (node (lf 3288719403) (lf 117658213859356) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769868) (lf 1026926275271098432) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147447) (lf 1103473179177041956) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 1116994970222805003) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950551) (lf 139652339056726) (lf 16711950551) (lf 16711950551)) (node (lf 3219847) (lf 1103509463866605616) (lf 3219847) (lf 3219847))) (node (node (lf 35736342732825) (lf 963864884028997656) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325111) (lf 8486340043499488362550) (lf 12819325111) (lf 12819325111)) (node (lf 193520556703776) (lf 1103490769484300296) (lf 193520556703776) (lf 193520556703776)) (node (lf 3211559) (lf 8559964864919107715080) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 8781388851895389683734) (lf 2483200005)) (node (lf 15637880997) (lf 6715425576528734748700) (lf 15637880997) (lf 15637880997)) (node (lf 13356277897) (lf 981886980462428218) (lf 13356277897) (lf 13356277897)) (node (lf 876621) (lf 1130512368188047382) (lf 876621) (lf 876621))) (node (node (lf 1543675923) (lf 981870486713761799) (lf 936849889374634032) (lf 1543675923)) (node (lf 1369129474381414416) (lf 136349911810076) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1513262256791076880) (lf 8412679180088710447180) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577650871) (lf 1130531060825522212) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404369013426299748362) (lf 1026937269984591883) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1116998273120780468) (lf 8264979113515059462196) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 122610379350171) (lf 9372063002007264231514) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 138004280049768) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454621) (lf 963870381587218456) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744817) (lf 8486421108292781178934) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 1103469879031496716) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 5534689831825006821388) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3506539) (lf 828750302701420570) (lf 188423)) (node (lf 32438747488291) (lf 819740901202378780) (lf 32438747488291) (lf 32438747488291)) (node (lf 1044949476048404616) (lf 9371981919621785370682) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1958118) (lf 1130507970409906202) (lf 1958118) (lf 1958118))) (node (node (lf 15944596496389) (lf 1116987273641295883) (lf 936859785516154954) (lf 15944596496389)) (node (lf 12550856883) (lf 837764095804915756) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 9150566961834990714964) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 1130517866820010022) (lf 2105589) (lf 2105589))) (node (node (lf 10477894764999764770828) (lf 1117015860944044043) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224218816401005428890) (lf 8412670159695316156468) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832803997) (lf 136354743648356) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 1103509465208782916) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 1026926274868150296) (lf 1351717) (lf 1351717)) (node (lf 6644392003) (lf 9371909859828724056118) (lf 6644392003) (lf 6644392003)) (node (lf 13134550210374361710628) (lf 1130525561656688652) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211583) (lf 7453160222693544607756) (lf 3211583) (lf 3211583)))) (node (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 7010555469509138186272) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 864776897476165660) (lf 24741897609229) (lf 24741897609229)) (node (lf 14631395522) (lf 8412679173491640680512) (lf 14631395522) (lf 14631395522)) (node (lf 2023603) (lf 1130500274231050272) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 981884780365135883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 8043744281021662281772) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 9371927891819419615318) (lf 47834326425623) (lf 47834326425623)) (node (lf 140203773386943) (lf 1103509463463952426) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117414157133615939732) (lf 837755296490422296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823350956091) (lf 9150611980239078457396) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 1103466580228128776) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375389) (lf 1130525566220091472) (lf 3375389) (lf 3375389))) (node (node (lf 15369281669) (lf 1008923970718318616) (lf 15369281669) (lf 15369281669)) (node (lf 11953940561512599404548) (lf 1035927976967716918) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 138001058529300) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 8560081960708442816524) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7453340366678639755276) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144031961552699416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 1144014369366818870) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394278) (lf 1103490770289606676) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552835717) (lf 3416479) (lf 999900283084193824) (lf 112711552835717)) (node (lf 97318390292645) (lf 112160655638556) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 981890278997311552) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 1103489671583268896) (lf 1859763) (lf 1859763))) (node (node (lf 47830433718291) (lf 1144014369366392843) (lf 47830433718291) (lf 47830433718291)) (node (lf 65425170161687) (lf 119858310889516) (lf 65425170161687) (lf 65425170161687)) (node (lf 12618104422856248573974) (lf 8486529212276024311894) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9408965512754617893054) (lf 1103486374122078256) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319063) (lf 1008892084880637976) (lf 1319063) (lf 1319063)) (node (lf 69823216672815) (lf 1144013269855191092) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612375) (lf 1130493675550572552) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522845) (lf 1130531064717836382) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3539287) (lf 828759098391920660) (lf 1597587)) (node (lf 15637733541) (lf 868376) (lf 15637733541) (lf 15637733541)) (node (lf 12027664488512300269574) (lf 116560715481146) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712016101) (lf 1130494776001740822) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 125351036649483) (lf 909828290939273254) (lf 1140957193)) (node (lf 4228243499) (lf 123155772080156) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 134702523777060) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261021641035644936) (lf 981890277923356683) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076626847213796245654) (lf 7822239241346715402292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2040033) (lf 9371954915616207143002) (lf 2040033) (lf 2040033)) (node (lf 3318163) (lf 138001461477438) (lf 3318163) (lf 3318163))) (node (node (lf 35736342700049) (lf 864790088797028376) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 15101305041) (lf 1130517864806744072) (lf 15101305041) (lf 15101305041)) (node (lf 3162411) (lf 828752500516749320) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 8781442895090918227990) (lf 10000343173)) (node (lf 15637880969) (lf 810733701947621404) (lf 15637880969) (lf 15637880969)) (node (lf 1630345) (lf 123157785346106) (lf 1630345) (lf 1630345)) (node (lf 1957999) (lf 1130525562327777302) (lf 1957999) (lf 1957999))) (node (node (lf 3422773267) (lf 10469212171) (lf 1044939579503476798) (lf 3422773267)) (node (lf 3959857203) (lf 810742498040643628) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 1026932872340865100) (lf 5839167571) (lf 5839167571)) (node (lf 25233924214) (lf 1130500274633703462) (lf 25233924214) (lf 25233924214))) (node (node (lf 120409073885339) (lf 981902372551442443) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629402) (lf 7896071253637961613364) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224371956933029675162) (lf 9371972933313251541088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 1130514569895690302) (lf 3195149) (lf 3195149))) (node (node (lf 6644080675) (lf 12214255640) (lf 6644080675) (lf 6644080675)) (node (lf 7121298999747529801888) (lf 8265096208204882935862) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369789603) (lf 1130496974353940492) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 6272559594774731063308) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9739988966106397196292) (lf 3359091) (lf 7674611231267590848538) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 7822257242551085383708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979623499) (lf 139650460008506) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 1130525562596212762) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 963869282075574283) (lf 1071971072872398928) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 864785693569187884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531270608053633044) (lf 1026937270387376212) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1810621) (lf 1103512761730449446) (lf 1810621) (lf 1810621))) (node (node (lf 88521223397525) (lf 15435874311) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107357) (lf 8412679166894570913844) (lf 12685107357) (lf 12685107357)) (node (lf 69825498701915) (lf 9372063008604333998182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 1130517868967493702) (lf 3293463) (lf 3293463))) (node (node (lf 11611185315) (lf 963882476215304216) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 119858981978166) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 1130488178797658132) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 828750301761896460) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548871) (lf 3211601) (lf 8560199054298754662412) (lf 548871)) (node (lf 10846928735012479320070) (lf 1026943867054456856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14295867589) (lf 7896071256936496496698) (lf 14295867589) (lf 14295867589)) (node (lf 9076870067985174806694) (lf 1130517865612050452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112161729912964) (lf 3441023) (lf 828753601907441700) (lf 112161729912964)) (node (lf 97318390243469) (lf 954848890023739420) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 8412724209487914467392) (lf 5436448781) (lf 5436448781)) (node (lf 2007269) (lf 1130514567882424352) (lf 2007269) (lf 2007269))) (node (node (lf 10256777027746147745798) (lf 963872580610506763) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11437512784544503578646) (lf 1026915280154820652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430036119) (lf 9371972927815693402198) (lf 14430036119) (lf 14430036119)) (node (lf 17249018081) (lf 1103490772168654896) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 10469212184) (lf 1564827) (lf 1564827)) (node (lf 11732696719070832541742) (lf 7084387493895012302902) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1144037465621479638) (lf 1103478674856214536) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3277089) (lf 5460866824533992112136) (lf 3277089) (lf 3277089)))) (node (node (node (lf 872488965) (lf 3473755) (lf 1044936278552674324) (lf 872488965)) (node (lf 12416508041) (lf 6641602571436743295004) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 8412679170193105797178) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960523) (lf 1130500273559961622) (lf 7449960523) (lf 7449960523))) (node (node (lf 2214731785) (lf 810733698323546119) (lf 1071957877524906022) (lf 2214731785)) (node (lf 7449600047) (lf 125354795368476) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 136352327729216) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 1103489671851704356) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437539397651) (lf 12885426187) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416639157) (lf 8412535051706494795828) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 9371972930014716657754) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 134703731900490) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976674545680) (lf 98963160465432) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 175926223028256) (lf 8265006136212335362102) (lf 175926223028256) (lf 175926223028256)) (node (lf 17248821409) (lf 1130531058946473992) (lf 17248821409) (lf 17248821409)) (node (lf 3178801) (lf 855785093397463048) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 936849887629803542) (lf 11074117765)) (node (lf 1044936279761125512) (lf 6863008536317934354460) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1908933) (lf 1026922976736215098) (lf 1908933) (lf 1908933)) (node (lf 69826438324303) (lf 1103469879971020826) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161191059) (lf 819749693805658123) (lf 999906881764573252) (lf 14161191059)) (node (lf 3691405331) (lf 7084369473998944649260) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 13691076684) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812360888) (lf 1130507971215212582) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981886983818403986) (lf 1144031961552699403) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916399648923) (lf 105565196386356) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853205) (lf 139653010145376) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 1103509464806129726) (lf 3326221) (lf 3326221))) (node (node (lf 11476967587) (lf 1008908577555300376) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933327044768) (lf 9371900852629469298742) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1876069) (lf 138001058463756) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 7231790286609372577804) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122437) (lf 3506547) (lf 936849887898239002) (lf 1122437)) (node (lf 12483657899) (lf 837755299711893532) (lf 12483657899) (lf 12483657899)) (node (lf 99740291179273090748661770) (lf 7896161332227578953792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 1103472079396962336) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670547) (lf 12080021515) (lf 8191291226307494019142) (lf 117108525670547)) (node (lf 1387137825643986964) (lf 8412634126500250615852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 14227947604) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 138001058709546) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506572230797) (lf 136347495776267) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685058221) (lf 8412724202890844700724) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 139654620758136) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490073) (lf 1103512763877933126) (lf 3490073) (lf 3490073))) (node (node (lf 125905692565667) (lf 1008922871206674456) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 123157516910646) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130493676355878932) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522881) (lf 8560027917512914272268) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 5903651739295679725588) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1144037459110920216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369543813) (lf 105565599039546) (lf 15369543813) (lf 15369543813)) (node (lf 1621361843598311524) (lf 1130534358286712852) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 139271) (lf 94560952975371) (lf 936849888569327652) (lf 139271)) (node (lf 846773498580123788) (lf 8412679153700431380508) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849485) (lf 9150593972437638709312) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523817079) (lf 1103509462792863776) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 102261695397899) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091751) (lf 11543593004) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761493) (lf 9371981935014948159574) (lf 1761493) (lf 1761493)) (node (lf 3162371) (lf 1130517867491098672) (lf 3162371) (lf 3162371))) (node (node (lf 1827007) (lf 819749693805658136) (lf 1827007) (lf 1827007)) (node (lf 12953575607) (lf 8043618185729653817398) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818464) (lf 1103486371437723656) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195173) (lf 828744803935240200) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3277151) (lf 8560009908611962896406) (lf 1409392645)) (node (lf 11879620745) (lf 8043555121041219354652) (lf 11879620745) (lf 11879620745)) (node (lf 126458200121538) (lf 8265123232001670463546) (lf 126458200121538) (lf 126458200121538)) (node (lf 61030076604459) (lf 1103489670912180246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 864776894657298443) (lf 1044936280029069354) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 126454307012636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 8412670172889455689804) (lf 1712209) (lf 1712209)) (node (lf 17114783927) (lf 1103496268921569316) (lf 17114783927) (lf 17114783927))) (node (node (lf 10404224881745549475850) (lf 1144026463994478603) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953526453) (lf 7084387492795500675124) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 1144034160576118874) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 134705074077790) (lf 3383707) (lf 3383707))) (node (node (lf 12953329821) (lf 837769590141796376) (lf 12953329821) (lf 12953329821)) (node (lf 106115691389089) (lf 9150449851752004452406) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 1103464381473275916) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 936849886690279432) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 8781505945485701529622) (lf 13221798021)) (node (lf 32438747504683) (lf 8264961085922410414108) (lf 32438747504683) (lf 32438747504683)) (node (lf 1712265) (lf 1035930175990972474) (lf 1712265) (lf 1712265)) (node (lf 13503584176538449985582) (lf 1130496975293464602) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7748434236364146507923) (lf 981879282806915079) (lf 999907981276201030) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 9371765739143089799212) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 8412679184486756958292) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 1130512369261789222) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 1144034160575987723) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 918833287144243252) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 15301689444) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 1130514570298343492) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 954868679756480536) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 963870382929657910) (lf 5033730115) (lf 5033730115)) (node (lf 7047258181) (lf 1103490769752735756) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 8191020978444014092300) (lf 3473723) (lf 3473723)))) (node (node (node (lf 614411) (lf 3408249) (lf 828753601639006240) (lf 614411)) (node (lf 26941055131685) (lf 7896071240443822080028) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860459299010) (lf 116561118134336) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056439) (lf 1103475377931894816) (lf 2056439) (lf 2056439))) (node (node (lf 117110136348821) (lf 864791188308672523) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 8412670155297269645356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 981902373625217110) (lf 1761367) (lf 1761367)) (node (lf 141304358953151) (lf 1130514568553513002) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 103914386137229) (lf 774704900767711256) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 8486529193584326639668) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756520526) (lf 1130484879457419272) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3244315) (lf 1103509465611436106) (lf 3244315) (lf 3244315))) (node (node (lf 15369347237) (lf 14227767320) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 125356540198966) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798886) (lf 1103478675661520916) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 7453250294686092181516) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 7453205263087864905748) (lf 1204357)) (node (lf 126456052375714) (lf 1144039658134208536) (lf 126456052375714) (lf 126456052375714)) (node (lf 8412670172895966150788) (lf 918836585679126586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257893) (lf 1130491477466808342) (lf 15638257893) (lf 15638257893))) (node (node (lf 647179) (lf 116553869885451) (lf 828759099599880230) (lf 647179)) (node (lf 3288719399) (lf 8265123215508996046876) (lf 3288719399) (lf 3288719399)) (node (lf 990904631520952460) (lf 125357211287616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 1130494776941264932) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 1144016568389681163) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040023) (lf 9372062999808240975958) (lf 2040023) (lf 2040023)) (node (lf 3227907) (lf 1130531061630828592) (lf 3227907) (lf 3227907))) (node (node (lf 53328528777241) (lf 94565113888792) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551866551) (lf 837769593363054646) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321425) (lf 1130512367248523272) (lf 15101321425) (lf 15101321425)) (node (lf 3227943) (lf 828747002958528520) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 828753600967917590) (lf 4630683653)) (node (lf 15637717129) (lf 6862999529118679597084) (lf 15637717129) (lf 15637717129)) (node (lf 1712327) (lf 119859250413626) (lf 1712327) (lf 1712327)) (node (lf 876589) (lf 1103492969447112726) (lf 876589) (lf 876589))) (node (node (lf 1812111379) (lf 981870486713761803) (lf 999900284157935664) (lf 1812111379)) (node (lf 12953460909) (lf 139648446742556) (lf 12953460909) (lf 12953460909)) (node (lf 1513262256791060496) (lf 117661435084876) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 9372063017957162926262) (lf 1103512761596231716) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12550643867) (lf 14227767303) (lf 12550643867) (lf 12550643867)) (node (lf 1531963) (lf 102266661453876) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 134706147819630) (lf 3260681) (lf 3260681))) (node (node (lf 123158188531868) (lf 1008906378532012056) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115557105825) (lf 112162400469046) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 1130491476795719692) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 5682263784414951669772) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3539307) (lf 8781370839695903424538) (lf 319495)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 12483117114) (lf 1663051) (lf 1663051)) (node (lf 2081007) (lf 1130511268944838682) (lf 2081007) (lf 2081007))) (node (node (lf 29139004497941) (lf 819754091852234763) (lf 999910180299456586) (lf 29139004497941)) (node (lf 12282388643) (lf 9371783753541599313964) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 8412724220483030745172) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 1103503965637296166) (lf 2105565) (lf 2105565))) (node (node (lf 1279039888305635348) (lf 1144037459110920203) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227823600260169882) (lf 954862084163272756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832738461) (lf 139653278580836) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 1130531062973005892) (lf 3195157) (lf 3195157))) (node (node (lf 55528894275619) (lf 105560230330392) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 1103509461450686476) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244351) (lf 8559964867118130970636) (lf 3244351) (lf 3244351)))) (node (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 855785095008075808) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 963875880487796800) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 134702523744288) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519248530) (lf 1008906378532012043) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 8265105209906579554348) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 8412724221582542372950) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099734106334) (lf 1130531061228175402) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8117414157133615939724) (lf 864776894657298456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738356211759) (lf 9371972909123995729972) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 1130488177992351752) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391773) (lf 1103509466014089296) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499013) (lf 1026938369496236056) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 126456051843126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526599) (lf 1103486372243030036) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 855785093665898508) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7453367388276404027404) (lf 286725)) (node (lf 1368103) (lf 119853881704472) (lf 1368103) (lf 1368103)) (node (lf 117111747289283) (lf 136351656640566) (lf 117111747289283) (lf 117111747289283)) (node (lf 8781695141208057757862) (lf 1130512368053829652) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 112711552966797) (lf 3359103) (lf 1044936279357980704) (lf 112711552966797)) (node (lf 97318390292621) (lf 9371864809538799108124) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996941) (lf 119859653066816) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 1130511269347491872) (lf 1728691) (lf 1728691))) (node (node (lf 47832447000599) (lf 864793387331960843) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 8412724198492798189612) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 1026938369899003990) (lf 14430134423) (lf 14430134423)) (node (lf 17249067257) (lf 1130507971886301232) (lf 17249067257) (lf 17249067257))) (node (node (lf 1564833) (lf 1026906483658555416) (lf 1564833) (lf 1564833)) (node (lf 11732417495893935570990) (lf 136351522422836) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14967070935) (lf 1103473177297993736) (lf 14967070935) (lf 14967070935)) (node (lf 3178785) (lf 1130534363252768862) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3359067) (lf 855785094202769428) (lf 1597603)) (node (lf 12416589991) (lf 139646433312792) (lf 12416589991) (lf 12416589991)) (node (lf 12027736546106338197510) (lf 9150539925943575281722) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908965) (lf 1103475377260806166) (lf 1908965) (lf 1908965))) (node (node (lf 2214731789) (lf 196619) (lf 936849888703545382) (lf 2214731789)) (node (lf 7449468971) (lf 9371954881531346681884) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 12885770304) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 138001058660388) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685128) (lf 1008911876090232843) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 7896026217641687826484) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354475983060) (lf 8486529214475047567450) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326211) (lf 134703329247300) (lf 3326211) (lf 3326211))) (node (node (lf 53328528744465) (lf 981883680853491736) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356162593) (lf 7822284278442500816950) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890896033) (lf 1103503963624030216) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 828753600028393480) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 855785094336987158) (lf 11074084997)) (node (lf 828759099600830600) (lf 98966515908636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712325) (lf 9150593969139103825978) (lf 1712325) (lf 1712325)) (node (lf 69826438324327) (lf 1103509462121775126) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10134659219) (lf 1116978477548142603) (lf 1071961177267748926) (lf 10134659219)) (node (lf 3557187619) (lf 98967589650476) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 125358016593996) (lf 6107603027) (lf 6107603027)) (node (lf 25233924200) (lf 134702523793446) (lf 25233924200) (lf 25233924200))) (node (node (lf 12550627475) (lf 1008923970718318603) (lf 12550627475) (lf 12550627475)) (node (lf 1414164371814563866) (lf 8265006135112823734324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029609626) (lf 126458870415456) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1103496270666399806) (lf 3244301) (lf 3244301))) (node (node (lf 2886000675) (lf 1144014369366392856) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545776) (lf 8412670160794827784246) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 1103478675124649996) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 6493920523659648335884) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188959098322862084) (lf 3391859) (lf 8191120065332397817882) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 7896044218846057807900) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979639883) (lf 9372062984415078187066) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 1103509462390210586) (lf 679987) (lf 679987))) (node (node (lf 46732801187861) (lf 981883680853491723) (lf 1044957171689521246) (lf 46732801187861)) (node (lf 1482805) (lf 105564659515436) (lf 1482805) (lf 1482805)) (node (lf 1531270608053633044) (lf 125358553464916) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1153058959936684220) (lf 1130534359494672422) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 88521223397517) (lf 15435874315) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559221) (lf 8486466143189543338036) (lf 12953559221) (lf 12953559221)) (node (lf 53332690001999) (lf 16643981418) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 1130525565549002822) (lf 3326231) (lf 3326231))) (node (node (lf 12148056227) (lf 1026932871938015256) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 9371927874227233570870) (lf 14161600707) (lf 14161600707)) (node (lf 1099005867796758692) (lf 1103469879568367636) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408193) (lf 8560009903114404757516) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 8781559983183671934988) (lf 155659)) (node (lf 10847144907794593103878) (lf 123152416636952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369609413) (lf 8043645209526441345082) (lf 15369609413) (lf 15369609413)) (node (lf 1908841) (lf 1130525562193559572) (lf 1908841) (lf 1908841))) (node (node (lf 112161730035853) (lf 3506559) (lf 8560054952304818077732) (lf 112161730035853)) (node (lf 103915728511117) (lf 116558702215196) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 8486511185782886891584) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 1103496268653133856) (lf 2007253) (lf 2007253))) (node (node (lf 10256777044238889312262) (lf 981886979388424199) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512780695877238806) (lf 125355869110316) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577650839) (lf 1035945569153761366) (lf 16577650839) (lf 16577650839)) (node (lf 17249018049) (lf 1130512369932877872) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 1116978477548142616) (lf 1826971) (lf 1826971)) (node (lf 106115691405495) (lf 7527109351664846848054) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 1130500272620437512) (lf 1843297) (lf 1843297)) (node (lf 3326241) (lf 7453115184498247565320) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 8781343815899115896854) (lf 1409359877)) (node (lf 15637880999) (lf 7084324429206577840156) (lf 15637880999) (lf 15637880999)) (node (lf 15503777987) (lf 963872581952913466) (lf 15503777987) (lf 15503777987)) (node (lf 7449960491) (lf 134702523662358) (lf 7449960491) (lf 7449960491))) (node (node (lf 3288473609) (lf 810733698323546123) (lf 8560081977201117233194) (lf 3288473609)) (node (lf 1450033) (lf 9150611967044938924060) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 139650862661696) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 1103490771363348516) (lf 16712130743) (lf 16712130743))) (node (node (lf 50029725442067) (lf 1144019866924613643) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526455) (lf 819754095341912116) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275530) (lf 126458467762266) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3457285) (lf 138002266783818) (lf 3457285) (lf 3457285))) (node (node (lf 10625756950164750401552) (lf 12080021528) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 175926222913568) (lf 8412580088802280210486) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345375905) (lf 1103512759717183496) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 882806691161735176) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 999900282413105174) (lf 13221601413)) (node (lf 1044936280432230536) (lf 7084369465202851627036) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1613961) (lf 125356808634426) (lf 1613961) (lf 1613961)) (node (lf 69826438324271) (lf 1130491477735243802) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 837764092583575563) (lf 1044942878038360132) (lf 12013723795)) (node (lf 3959840803) (lf 8486322023603420708908) (lf 3959840803) (lf 3959840803)) (node (lf 14430150867) (lf 1117004865827848268) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 1103489671985922086) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 1008926169741606923) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 9150449850652492824628) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 9372063005305799114848) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 1130531062570352702) (lf 3162383) (lf 3162383))) (node (node (lf 12013838499) (lf 102261695397912) (lf 12013838499) (lf 12013838499)) (node (lf 9445602263833815416992) (lf 8043744286519220420662) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258211) (lf 1103486371706159116) (lf 7047258211) (lf 7047258211)) (node (lf 3359035) (lf 7305577262904345001996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 106507) (lf 3539315) (lf 999900282681540634) (lf 106507)) (node (lf 102266125508770) (lf 102265050841116) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291233317385855918090) (lf 8043735284817523802176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 1130493677161185312) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 1116991671687872523) (lf 8781587036667273412678) (lf 117110136283283)) (node (lf 169328347742228) (lf 918828889097732140) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832803989) (lf 136353669906516) (lf 14832803989) (lf 14832803989)) (node (lf 1720444884563640382) (lf 1130507971483648042) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88521223348365) (lf 16643981319) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685058205) (lf 123157382692916) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451415) (lf 1103458883646619656) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522841) (lf 1130534361642156102) (lf 3522841) (lf 3522841))) (node (node (lf 125906229436579) (lf 1026937269984591896) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 9371954895824997842998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1103473178103300116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 7453178241490100633620) (lf 548883)) (node (lf 12282290339) (lf 1035953265466703896) (lf 12282290339) (lf 12282290339)) (node (lf 125908377247941) (lf 9150449853951027707962) (lf 125908377247941) (lf 125908377247941)) (node (lf 197920146923622) (lf 1103466581167652886) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 385041) (lf 100059182202891) (lf 999900283352629284) (lf 385041)) (node (lf 846771849111306380) (lf 8486466129995403804700) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 9371954901322555981888) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 1130531060557086752) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429905047) (lf 12482723847) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091735) (lf 1116987273641803820) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711868629) (lf 14362165334) (lf 16711868629) (lf 16711868629)) (node (lf 3187075) (lf 1103503966308384816) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619568790) (lf 864785690750451736) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 140200686117047) (lf 8264979114614571089974) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457250336) (lf 1130507969201946632) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227941) (lf 7305586267904576503816) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8781370837496880168982) (lf 2483134469)) (node (lf 15637815461) (lf 774704904928591900) (lf 15637815461) (lf 15637815461)) (node (lf 14027382981) (lf 8412697184591615311930) (lf 14027382981) (lf 14027382981)) (node (lf 13355938164155175485482) (lf 1130511268676403222) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436219409) (lf 954848888546885643) (lf 8560199070791429079082) (lf 5436219409)) (node (lf 1369121227842879504) (lf 9371981903129110954012) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12396644407632502292496) (lf 116561923440716) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781975) (lf 1130525563267301412) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368996933625331722) (lf 963886874261880843) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 16711622837) (lf 7822257255745224917044) (lf 16711622837) (lf 16711622837)) (node (lf 12765570287405265141786) (lf 136354072559706) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 138003608961118) (lf 3178761) (lf 3178761))) (node (node (lf 15100813469) (lf 864791188308672536) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744825) (lf 9371810780636921724982) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 1130485979237498892) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 999900281473581064) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7231862348606289805445) (lf 3441003) (lf 8781695096670051434518) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 8412535038512355262492) (lf 58827026571307) (lf 58827026571307)) (node (lf 15638077577) (lf 126456320278586) (lf 15638077577) (lf 15638077577)) (node (lf 17047609574) (lf 1130500273828397082) (lf 17047609574) (lf 17047609574))) (node (node (lf 1220629) (lf 1008900880973791243) (lf 1044943977549987910) (lf 1220629)) (node (lf 12148170915) (lf 7084387488397454164012) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 117661971955796) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 1130514568285077542) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 1026943867054456843) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029082) (lf 112162266251316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 1117018059967381604) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 1103496271069052996) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 963875879145439256) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 117659958689846) (lf 5033746499) (lf 5033746499)) (node (lf 7047258149) (lf 1130512367516958732) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 8559955859918876213260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155085) (lf 3424633) (lf 8781415878990712094752) (lf 1155085)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 13691871426) (lf 9150539929242110165056) (lf 13691871426) (lf 13691871426)) (node (lf 2023651) (lf 1130496975696117792) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 954863182198259723) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 954857686116761644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232641470535) (lf 119861129461846) (lf 52232641470535) (lf 52232641470535)) (node (lf 141304358887647) (lf 1130517867088445482) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6936696433977169445004) (lf 810733698323546136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738356244535) (lf 1026919678201331764) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932669026382) (lf 1103464381204840456) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3277083) (lf 1130531063375659082) (lf 3277083) (lf 3277083))) (node (node (lf 12148056197) (lf 1117009263874179096) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565911115702338) (lf 9150611981338590085174) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 108203214755541699262988326) (lf 1130500273425743892) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342661) (lf 8560054939110678544396) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 8560009907512451268628) (lf 1335429)) (node (lf 11879637157) (lf 126450951569432) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 9150503897146556252218) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 1103472078725873686) (lf 16712016103) (lf 16712016103))) (node (node (lf 647175) (lf 117653515730955) (lf 855785095410728998) (lf 647175)) (node (lf 4228259887) (lf 9371927859933582409756) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989720716) (lf 9371972915721065496640) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 1130496975964553252) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768329) (lf 954868679756480523) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 9372062976718496792620) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843413) (lf 8412724223781565628506) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 1103512762401538096) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732817) (lf 11543085080) (lf 35736342732817) (lf 35736342732817)) (node (lf 17114325179) (lf 102266795671606) (lf 17114325179) (lf 17114325179)) (node (lf 17248821471) (lf 1103492968507588616) (lf 17248821471) (lf 17248821471)) (node (lf 3260711) (lf 828750301493461000) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 8560036930209727168534) (lf 4630814725)) (node (lf 12416589961) (lf 7084360458003596869660) (lf 12416589961) (lf 12416589961)) (node (lf 15638077639) (lf 9150566947541339553850) (lf 15638077639) (lf 15638077639)) (node (lf 827469) (lf 1130514567211335702) (lf 827469) (lf 827469))) (node (node (lf 1812127763) (lf 1008892084880637959) (lf 1044936280431722544) (lf 1812127763)) (node (lf 12886352044) (lf 7084360466799689891884) (lf 12886352044) (lf 12886352044)) (node (lf 15101206733) (lf 119860458373196) (lf 15101206733) (lf 15101206733)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 14227767307) (lf 14698127515) (lf 14698127515)) (node (lf 34638576115755) (lf 9150422829054728552500) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 1026943867457142880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 138004682702958) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 1026920777309929496) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 9150503894947532996662) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181459523) (lf 1130493675819008012) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 5903624713299868942348) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3285391) (lf 828753601236353050) (lf 581639)) (node (lf 90067113590792198824411146) (lf 9371765730346996776988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50033081294923) (lf 1116994970223198266) (lf 50033081294923) (lf 50033081294923)) (node (lf 17047609574) (lf 1130512368456482842) (lf 17047609574) (lf 17047609574))) (node (node (lf 46731190542357) (lf 864790088797028363) (lf 1044946176573243466) (lf 46731190542357)) (node (lf 12282388627) (lf 7896071249239915102252) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 1130525563401519142) (lf 2105533) (lf 2105533))) (node (node (lf 1279039888305635340) (lf 15301640199) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953559227) (lf 116560312827956) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 15435907174) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 1130534361507938372) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 12885426200) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8412697182392592056374) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004484) (lf 1130534357749841932) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3277119) (lf 6272586616372495335436) (lf 3277119) (lf 3277119)))) (node (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 882806692772347936) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 9150449837458353291292) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 117660629778496) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 138001058627616) (lf 2056403) (lf 2056403))) (node (node (lf 954862087049461892) (lf 100062672109575) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307680279) (lf 117659287601196) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248672326) (lf 1008923971389489238) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445881521099734106302) (lf 1130534359763107882) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8117414155484147122316) (lf 954848888546885656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823350956087) (lf 126455917625396) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321435) (lf 1103469878763061256) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 1103512764549021776) (lf 3440925) (lf 3440925))) (node (node (lf 125906229502117) (lf 1035945568885194776) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702276) (lf 9150620988537844842550) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805726941383) (lf 1130507970007253012) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 882806691430170636) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 7453376395475658784780) (lf 548869)) (node (lf 56628540137507) (lf 14630469656) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907840311491) (lf 139650191573046) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076843046387410583718) (lf 1130514567077117972) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 94568470126724) (lf 3383707) (lf 8560172043696106668064) (lf 94568470126724)) (node (lf 95119232770189) (lf 8265096193911231774748) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448837) (lf 9150566950839874437184) (lf 5436448837) (lf 5436448837)) (node (lf 9224480056518695862450) (lf 1103490771094913056) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 47832446984211) (lf 918836583665713159) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 123156845821996) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038151) (lf 125358687682646) (lf 14967038151) (lf 14967038151)) (node (lf 17249067233) (lf 1103489672657010736) (lf 17249067233) (lf 17249067233))) (node (node (lf 1826977) (lf 1035913683047514136) (lf 1826977) (lf 1826977)) (node (lf 11732696719620923932718) (lf 139650057355316) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 17114587355) (lf 1130494775062216712) (lf 17114587355) (lf 17114587355)) (node (lf 3211553) (lf 1103512766159634536) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106663500726404) (lf 3391835) (lf 936849887495585812) (lf 106663500726404)) (node (lf 11879637129) (lf 16643981336) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504384708614) (lf 9371900854828492554298) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040041) (lf 1130496975025029142) (lf 2040041) (lf 2040041))) (node (node (lf 3288473613) (lf 139646432641035) (lf 999900283486847014) (lf 3288473613)) (node (lf 4228243495) (lf 8486529180390187106332) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 1116998268758081600) (lf 5302214727) (lf 5302214727)) (node (lf 17114800375) (lf 1103486373316771876) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261025489527668744) (lf 105560230330375) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9076653868811560468630) (lf 8043600170231632674868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 1026940568922259546) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 134703463465030) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1008905279020367896) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 7896071254737473241142) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821457) (lf 1130525561388253192) (lf 17248821457) (lf 17248821457)) (node (lf 3244331) (lf 8781415865796572561416) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 882806692101259286) (lf 13221568645)) (node (lf 1044936280432230564) (lf 9150395794262824747036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15638077637) (lf 9371954898024021098554) (lf 15638077637) (lf 15638077637)) (node (lf 61030076833871) (lf 1130531059885998102) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 1144000075715018763) (lf 909834889216999492) (lf 10403094675)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 9150611993433217990732) (lf 6107619411) (lf 6107619411)) (node (lf 17249018103) (lf 138001058676774) (lf 17249018103) (lf 17249018103))) (node (node (lf 14698373275) (lf 14362001419) (lf 14698373275) (lf 14698373275)) (node (lf 1414162721943142426) (lf 8412580087702768582708) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224362949183415074970) (lf 15033253984) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 1130517868430622782) (lf 3260685) (lf 3260685))) (node (node (lf 87650737709102135901454371) (lf 864793387331960856) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9445602264933595545760) (lf 954863183674900534) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504007331) (lf 1130500272888872972) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 828743704692031500) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188963496369373188) (lf 3424627) (lf 8560054946807259938842) (lf 1188963496369373188)) (node (lf 102266125508770) (lf 8043618171436002656284) (lf 102266125508770) (lf 102266125508770)) (node (lf 58829979607107) (lf 8412634137495366893632) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1130531060154433562) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 1026919677798285323) (lf 1071978769453793374) (lf 83417800140907063963435012)) (node (lf 169328347856932) (lf 9150449846254446313516) (lf 169328347856932) (lf 169328347856932)) (node (lf 186922681532436) (lf 9371972926716181774420) (lf 186922681532436) (lf 186922681532436)) (node (lf 2089087) (lf 1130500274902138922) (lf 2089087) (lf 2089087))) (node (node (lf 86322065875085) (lf 868359) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559213) (lf 117659824472116) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 17046683754) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408153) (lf 1103509465343000646) (lf 3408153) (lf 3408153))) (node (node (lf 15369281699) (lf 13690830872) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 8412724203990356328502) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130491477332590612) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 828752500785184780) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 828744804740546580) (lf 286731)) (node (lf 10847144912192639614982) (lf 15033171992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15369674949) (lf 8412580091001303466042) (lf 15369674949) (lf 15369674949)) (node (lf 66527500755045) (lf 1103509461987557396) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918828892453707908) (lf 3539327) (lf 828759099465662500) (lf 918828892453707908)) (node (lf 103915460010125) (lf 9150539909450900865052) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1008911876761583680) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 1130517866417356832) (lf 2007221) (lf 2007221))) (node (node (lf 10256777044238822162438) (lf 981886979388424203) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503480342) (lf 9150611975841031946284) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798001593970114710) (lf 126458199326806) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 1130514568956166192) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564823) (lf 1144000075715018776) (lf 1564823) (lf 1564823)) (node (lf 12953575611) (lf 7822257256844736544822) (lf 12953575611) (lf 12953575611)) (node (lf 53332689952801) (lf 134702523547656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522851) (lf 828743704423596040) (lf 3522851) (lf 3522851)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 828750302432985110) (lf 2483101701)) (node (lf 15637733513) (lf 7822194192156302082076) (lf 15637733513) (lf 15637733513)) (node (lf 15503909063) (lf 117660227125306) (lf 15503909063) (lf 15503909063)) (node (lf 7181459531) (lf 138001058545686) (lf 7181459531) (lf 7181459531))) (node (node (lf 5435957257) (lf 819740897712504843) (lf 936849888971980842) (lf 5435957257)) (node (lf 35737416622125) (lf 9371972895929856196636) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 9372062987713613070400) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 1130512369127571492) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738724379) (lf 13690830859) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 100067638165556) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275482) (lf 9371981937213971415130) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 134704134553680) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516209168) (lf 1116991671687872536) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691421873) (lf 864791191127326774) (lf 106115691421873) (lf 106115691421873)) (node (lf 9445746397716005126304) (lf 1130534357481406472) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244337) (lf 891813890416492552) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 1044936278686892054) (lf 11074183301)) (node (lf 1044936280432214152) (lf 7822239228152575868956) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15637979273) (lf 9150611983537613340730) (lf 15637979273) (lf 15637979273)) (node (lf 69826438291535) (lf 1130493676758532122) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 954857684640038923) (lf 1071964475802632260) (lf 14161207443)) (node (lf 3959840787) (lf 819749697295401004) (lf 3959840787) (lf 3959840787)) (node (lf 14698586323) (lf 136353133035596) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 1130511269750145062) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 119853881704459) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 9371810779537410097204) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 1035953265735155812) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1130534361105285182) (lf 3211535) (lf 3211535))) (node (node (lf 15235063971) (lf 12482723864) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 8412679167994082541622) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 1130507969470382092) (lf 57731139264549) (lf 57731139264549)) (node (lf 3391803) (lf 7453151215494289850380) (lf 3391803) (lf 3391803)))) (node (node (node (lf 221195) (lf 3252619) (lf 1044936278955327514) (lf 221195)) (node (lf 12483649698) (lf 9371783744745506291740) (lf 12483649698) (lf 12483649698)) (node (lf 99740291233317385788735498) (lf 8412670166292385923136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 1103473178908606496) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626117) (lf 1144013269854748683) (lf 8781650087062056714310) (lf 99516339626117)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 139652204838996) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563509310) (lf 1130511270018580522) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 103914654638221) (lf 16643981323) (lf 103914654638221) (lf 103914654638221)) (node (lf 12684992669) (lf 9150593965840568942644) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 1130480481410842632) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162395) (lf 1130517869235929162) (lf 3162395) (lf 3162395))) (node (node (lf 12148121765) (lf 1035944469373550616) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 8486529194683838267446) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1130494775867523092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178821) (lf 7453232280287582666764) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 828750302298767380) (lf 548899)) (node (lf 15503515811) (lf 125351439925272) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289221) (lf 9371810782835944980538) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835916005) (lf 1130488178931875862) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 102258473893899) (lf 1071957877390688292) (lf 647185)) (node (lf 846773498580074636) (lf 963856089278496796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769924) (lf 8486529200181396406336) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8121147479) (lf 1130534359092019232) (lf 8121147479) (lf 8121147479))) (node (node (lf 117659959222418) (lf 12482723851) (lf 117659959222418) (lf 117659959222418)) (node (lf 101717107859607) (lf 1144008871808679980) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843415) (lf 136353804124246) (lf 1843415) (lf 1843415)) (node (lf 3195139) (lf 1130525564072607792) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 954857684640038936) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 8412553067204515938358) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457250336) (lf 1103489669972656136) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 7674521149379438624776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3342687) (lf 828752501456273430) (lf 4630618117)) (node (lf 12416491657) (lf 94568469331996) (lf 12416491657) (lf 12416491657)) (node (lf 1630405) (lf 8486484160886587736122) (lf 1630405) (lf 1630405)) (node (lf 876645) (lf 1103490770423824406) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 963856087935844363) (lf 882806693846089776) (lf 1204243)) (node (lf 1369129474381430800) (lf 10469851164) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1513254010252525584) (lf 9371900864724097204300) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577781943) (lf 1103509463061299236) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426366930954) (lf 981901273039798283) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16711688377) (lf 8043618184630142189620) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 139652607492186) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 134705745166440) (lf 3211529) (lf 3211529))) (node (node (lf 15101075617) (lf 954863182198259736) (lf 15101075617) (lf 15101075617)) (node (lf 106115691323553) (lf 8043699250522946633782) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806307) (lf 1130488178260787212) (lf 6778806307) (lf 6778806307)) (node (lf 3375413) (lf 1044936277747367944) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 3457387) (lf 6272613645666841002010) (lf 73735)) (node (lf 58827831877675) (lf 8486322014807327686684) (lf 58827831877675) (lf 58827831877675)) (node (lf 1908873) (lf 9150620990736868098106) (lf 1908873) (lf 1908873)) (node (lf 17047609574) (lf 138001058578458) (lf 17047609574) (lf 17047609574))) (node (node (lf 29138736029715) (lf 11543085067) (lf 1071965575314260038) (lf 29138736029715)) (node (lf 12148170899) (lf 8043618180232095678508) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 119860995244116) (lf 14430134419) (lf 14430134419)) (node (lf 2056381) (lf 1103496269055787046) (lf 2056381) (lf 2056381))) (node (node (lf 10477894764999764770828) (lf 15033171979) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9224227824150619963546) (lf 8265096207105371308084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 1144039658134257764) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 1130525565414785092) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 1008911876090232856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5570650179) (lf 9150548930943806783542) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 1130514566540247052) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8781316788803793485836) (lf 3522875) (lf 3522875)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 828759099197227040) (lf 42334217805837)) (node (lf 3288703019) (lf 8412580074508629049372) (lf 3288703019) (lf 3288703019)) (node (lf 14631403723) (lf 9371900858127027437632) (lf 14631403723) (lf 14631403723)) (node (lf 2023635) (lf 1103478676466827296) (lf 2023635) (lf 2023635))) (node (node (lf 810733704834072708) (lf 963870381587218443) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 116559775957036) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641470487) (lf 9150566962934502342742) (lf 52232641470487) (lf 52232641470487)) (node (lf 141304358887615) (lf 1130525563669954602) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8117288054694580748428) (lf 819740897712504856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356244527) (lf 125356405981236) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913288357382577635406) (lf 1130485978969063432) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3293467) (lf 1130534361910591562) (lf 3293467) (lf 3293467))) (node (node (lf 15369412773) (lf 1144030862041055256) (lf 15369412773) (lf 15369412773)) (node (lf 11953868503918561476612) (lf 9371972910223507357750) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777095) (lf 134702523645972) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 7453277316283856453644) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 828753600833699860) (lf 1597573)) (node (lf 12416508069) (lf 15435874328) (lf 12416508069) (lf 12416508069)) (node (lf 56630687883331) (lf 8412670162993851039802) (lf 56630687883331) (lf 56630687883331)) (node (lf 1908967) (lf 1130493676490096662) (lf 1908967) (lf 1908967))) (node (node (lf 647215) (lf 119852807421963) (lf 882806693175001126) (lf 647215)) (node (lf 7449485359) (lf 8412724189696705167388) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1035933474525855808) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 1103478676735262756) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619751945) (lf 963875879145439243) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 6863008549512073887796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 123159932829786) (lf 16711950549) (lf 16711950549)) (node (lf 3285391) (lf 1130534360165761072) (lf 3285391) (lf 3285391))) (node (node (lf 53328528777233) (lf 819754091852234776) (lf 53328528777233) (lf 53328528777233)) (node (lf 17114325175) (lf 9150422830154240180278) (lf 17114325175) (lf 17114325175)) (node (lf 15101321377) (lf 1130514566271811592) (lf 15101321377) (lf 15101321377)) (node (lf 3309863) (lf 7010483398720960593928) (lf 3309863) (lf 3309863)))) (node (node (node (lf 78582687194285503361908741) (lf 3490145) (lf 8781415873493153955862) (lf 78582687194285503361908741)) (node (lf 15637881009) (lf 8264952078723155656732) (lf 15637881009) (lf 15637881009)) (node (lf 14027382921) (lf 9371927876426256826426) (lf 14027382921) (lf 14027382921)) (node (lf 827437) (lf 1103496267982045206) (lf 827437) (lf 827437))) (node (node (lf 3422740499) (lf 1008892084880637963) (lf 936853188446388286) (lf 3422740499)) (node (lf 1466419) (lf 7527082324569524437036) (lf 1466419) (lf 1466419)) (node (lf 15034097868) (lf 9371927886321861476428) (lf 15034097868) (lf 15034097868)) (node (lf 206716307161192) (lf 1130496976098770982) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 102814874558611) (lf 1117009263874179083) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 9371783757939645825076) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 125359358771296) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 1130511271360757822) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 1035927976698888216) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 9371864823832450269238) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504023779) (lf 1103473177566429196) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 6051198665889813790732) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122313) (lf 3309935) (lf 828755800259641370) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829174317131) (lf 1144016568390074426) (lf 58829174317131) (lf 58829174317131)) (node (lf 17047609574) (lf 1130514567479771162) (lf 17047609574) (lf 17047609574))) (node (node (lf 29138736029701) (lf 918833285130780683) (lf 999913478834339920) (lf 29138736029701)) (node (lf 12550824099) (lf 8265006130714777223212) (lf 12550824099) (lf 12550824099)) (node (lf 186922681647172) (lf 9371954912317672259668) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007261) (lf 1103509463195516966) (lf 2007261) (lf 2007261))) (node (node (lf 1279038238836817932) (lf 15301640203) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107381) (lf 9150539922645040398388) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 136354877866086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 1130514570432561222) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275589) (lf 1116998268757737496) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 8486484158687564480566) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867797004452) (lf 1103464382010146836) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309887) (lf 7010456379322219577356) (lf 3309887) (lf 3309887)))) (node (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 891813892027105312) (lf 81000834017453136196747268)) (node (lf 3288702989) (lf 9371810766343270563868) (lf 3288702989) (lf 3288702989)) (node (lf 5436448843) (lf 9371909865326282195008) (lf 5436448843) (lf 5436448843)) (node (lf 2056371) (lf 1103486373048336416) (lf 2056371) (lf 2056371))) (node (node (lf 954862087519248516) (lf 100062672109579) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 9371909854331165917228) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 123159664394326) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445881521099733975230) (lf 134702523875376) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414157133615890572) (lf 963856087935844376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34638576148527) (lf 12080463924) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862871) (lf 1130491476527284232) (lf 140202833862871) (lf 140202833862871)) (node (lf 3473693) (lf 1130534362313244752) (lf 3473693) (lf 3473693))) (node (node (lf 125905692565637) (lf 117654858416152) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931139) (lf 12214681654) (lf 13758931139) (lf 13758931139)) (node (lf 131407143297191) (lf 1103489670777962516) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 936849886958714892) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c028ebc059239218cc589863309561b3c8eb82731c9e3ad42958d30a3af39e472a8d8d1e2e047405591d68017002c71351c9854a01c47878eb11d163dc413980b1096246f2005ce751dce394c77b8ef301620a7c03780bd096214ac00551b18da247e212dc6d70da2096c8d891c923ee47ee14891f983a209ba8fbd1c923e23cf28fac1c100e212542478f5d1eee00f41e98018a3e7179c21551f18da21b341d891e586260e828e4cee523e23c7c8f9825b23ca0a1477e82a100e2016c36886cd03263e148db80a10ea21c743cd91bf05f647228f9d1f11e3e061474b86d10d9a02ac6d7818f23e647268e483a0a3e719fc339823d064547c68d88ebd1dca06fc12d8271031639a403791f123de02c40c28e96a3e346dc0c98f84a3df0a6c02d86d10d9a02848de875107461c741d0879b05f6082a8d8d1e504b609c436886cd050e0a2c77e8f1f00e20a640c9818f030a3e147248e97236e016405880a10ea21c743cd91b11dca46f48f6d1bf23d70e8c17d83a0a363479412d82871dfa01c41458f1f0532064c7c291b7031e392402c81851d2e02c4050874d0e2a1eac13882b30da21b341d191b10741234e4698796a38346f48db91c0a3d321fc3cb51e59bba096c8f181851d2e029403686d723ca3bf414a8193031e062c7c28e491cd205448f5811d23d147ae02c91b723a20284150821d1dc947a61198daea3cf22043b851e59bba096c8f181851d2e029403682710da21b3c141826f1d7a009401a818b1cd2054403c87410e2a1dbc0c9818f08f23e147248f77017a14ac09a51e38dae1b4414991e1852e477e0e5826ea3bb21fc3fb51db89420174050874d0ea21c5438e88090ff612d42af8422a3b304d405088078ee21c7e440874e801704d43b887750e321c7c3a788070142002c234425b84b63cf28ebc0bd00b201c436886cf0d9a4744050825304aa317c0998c390ede158c38a91d58f0a06b28e8c0bd00b2474212dd1c71dfa1b4436681851d2e096c78f83b107420bec18a83131c923b9402c81c5054208c411e820b1d7a36bc3cb802f0156047438a873500c1096e8e38efd04b609cc75e82751bba012c74b82371b5e47540a68086a3ab015c058829900e2064c0c7818b1f0a392473491b7023a474e05e80a123a31d343a787510e2a1c6438e87850ee21d7c0d681350abe042a8e7c71d0e7201a28e6c20b23971d8457fc85d0f392be6084806114631d74469c87f0e69096e51886cf11a6471c77e867d0ce6064c0c7818b030a3e147248e69017a096c7bb91331eda143c27d8af8946328c436786cd0cfa19cc0c9818f03163e147248e690a563ddc8998aff1ed947261d88f3c95ff143c27d8afea38f1b4413551c5891e11da57dc7230f3d28c636b86d50da61b3c33e86730326063c0c581851f0a39a474b856d0ac614ac8dd8f77226611dc2878a3115f605ec24785ae90a7220c42951c38f3e02843918754a383061c7c251bf838a082a8dec2b301421eac519c87f0e99096e7348e97237646dc03786d70daa1b44367852b16022b5c12d8a33026a05ec0bc87710eea012404587190e3e11ec3a7880708d202841e980b31eba12547bf51bb829a053c0a88e131bba46e60248086a36f1b3c25684a9236b3db48998f76a367440c35f51078d26441a8d8c3131e791f2e366865e8e631cc43e551af85d245c68b887cca35b138440c86c30e5f1cbc43d51ab8e664602442c69323461cce3998884a353066c2c951a7825e056a8d2c81905861cbc3df82e8a3471a4c3775165a2ca1f328d0c2e9233f21cc8cec8830f71466e43986c2a32f1a3c8cb481d903a1cce39988710d85466626184e0a32f0b4417a519581aa0ba28c9c66505d1464634986c2a31f073c013518d8342164a8c5c1a70b25462639987e2a30f164c261883d230b205c2705183898a14ba8c0c69f0ddd45fe0d383aaa2fb1ccc3f183aaa2f71f8c3e1c8870f8545e640a8883107545de0d083aaa2eb131c2975173910a45c644387b6a2df0b04174516d820a0c2a8b5c77d102f21dc40b4825904a221c3bc476b8e5e1daa8b4c81322cf221c4125165910e21c2395c72b0f8e0c2a433c667105221dc433516390264586443881ca2bf1b441aa835705be09a28aed1590d0d456e3be87bb90ee1eea8acc021004617228abc1d504d145563529153820a13fa8a8c67b0cda44428a7c3690dc945362ab8415092d452e35f91498b22451e43a88771079177634585dca28b1c1436551438d3e0df418451418986137a89fc1cb04d144f61c88354a2731b6c3718551227144ee36d86e30aa644e60dd8185078944de17780c901ed44d61f18472a2670f8c23c51318d1e0ccc1b282f2a25f031407b512d90fe1eaa1acc6d106b144ae366870922530d9c37251278ffa449642e8760a2470d7c16982f2839f07340e78686a2430bc407b511f818a03e288ec55309392b9e57383611829446e36686d118bd16b643f88088b4b16b42d286e4a233367c2958da6a22f1a3c0fb85e4a22b08040f68026a227156c1b786e4a2230da4887c55b0dc944360e88266908b220c422510b8aa61b92884c5ff21e9441e36091058dda440e4389101910e221287fc6970d8543f634c86c2a1f713442698026a1f343e431d81f716fd43e60f981f7158943de1638375068143d60e8821aa1e7157c878c4c70a59) (ReplayFast.packedGroup 6 0x1c643d5879923da0aca92bc67b0ce6180c93b8e94a3af016c14f86d10d9a02843a687510e2a1c743d5879b237e0bec8eb4cc9a4f649d4394805b04b612ac039922d053e33248e39257030a39d405087510e3a1e6c93e8d89048608dc77d8e9d0bd606fc106527d80b602843a8871d0f361d3438a87352402047474e80610472001477d85eb0419495e8e380b123c7061473a4cc9a4ea1ca402d825b095601cc916829f0dae09c46648291046e3624056922e9993478c13892750e52096c2558073245a002c36886cf0cf619cc1378185037a062c8f780b1015a39346bf82430c063a542f58d2d24ae35742318085199149ee93a872904b612ac039818f245a002c368927b1c4e09ac137818504e206f470d80b123dd49ee039829f0c66071493c8243047235dc70f80ad04e6097c3d287ad056949e633d86730c06391c93bc5eb1ab949d6005818f247f061491f526f84e636f2394c00b0e523b1a8d0c02d00c11ca612d800b245a063c9378ebf0c66388c36b86d10d9a0dcc93a8e7107660e84198832b0e52183412182391b0e0a4474d8273162e2c5456c899b15861a4c08d82c30f73468436047298da219ec339866b0c063b846ae8c5b1aca2dfc90d860f05860eac6a987e50bbe1ca40ec87b905cd49d612d800b245a063c9378ebf0c66388c02c84ab00e60a7c058922f04e63a6c11b8d8724e704745115271848608e46c392011d3549be7118059095601cc14f86d104d609c40c28e7124db02c4917526b9daa17c47af526991021d0a933c0b5014e3b648e28dc0a4cb1b3c7288e5f0be244cc72e52638096021a930c07100b6071491e825f0f3222043d25217a42e1e6a92fc1b9079948d636892351ab949760a880a100f6496e3a6887f0e8149660208086a4af1b443678d2d18aa04bc55952558dae1b54020804302f9494e25584af1ebd1c9e40080a10e4e1d5a391c7970f3e1c5439187350ffe484a928c7510141493e050874d0ea21c5438e87350ff6484e9098064a49b21bc3fd524b8f3e20d43ff52498da2357462a82570569491e3d982b4a48b016c02e8ed2a4870834920c1bd04dd48f60e2820ca45b063c916523987aa10928e2c6cf238948d612b8c54a45b38ac91c8091246a096c919800b1d860aa40c9818b030a3c5c72a8e79017a02cc0558f131b1a48fc91682371e3617ac91e523f8dae1b4c36886cd0cfe19cc19183cd074148f6020805b0dae1b4475081bf041a1e643cf87190e461c5c3ff923d004a0f3c1378019052200f404584951e1148f63678479087e3c3c786923b87aa13ec215523984b648cc0058ec30552016c368818f0316061472a806f01421d4438e879b1e0248b478d85eb041a06f40e2826f1dcd48de2f88424a45b08e4121922ca46b096c919800b1d860aa402d91e31b8e471c7739235038a01b4154805b0d9e1d3c3a887190e3a1e943cd820d0bd617c478d8f0d22663c3c319825f04f23a8411c8f00a46b01b40c280a1014a39e2919c6cf095612bc78791331e1948c631983d50a5611ba8fbc6cd162248c4589409d943e28a43228a228017096c8fb800b030a0272918c6451635027636b86d30da21b3404e83cd07420c6c0c98f01054a01c46e58275014e3cd471784b100b248be050874d0e2a1eac15a409d854a01c48f191c70da21b3410f831304560e841d18193031e027491691c91b7636d46de92011add48b673c8ea11b1a480471551c980e209d40539210813b1b3c04e84ab096212bc8e4922ba2663d928fbc00b23c6471c8fb825aa4531d7c08452278962061c77b52259cba44cc72f522380c2000c084522180f20acc3a187ad91021eb28ffc6d1173a2b4412b8bfe8017002c10f800b2362096c36b86d30da21b340c9818f031606141e683a105f6088471791ff1e01487e90c80a0a3ff48348ff5215a42a028290ec86f0ebd486e3668cad194a191465052198ebe485e4378750a3ff364402c829f015a39f472b91ff023a02f490ac753224a04223d9c7230f65484e0038424a4230a7c36782b3237a1eac004805900ba1c547138e390f4644cc12f920f8c6638f2906c06f00e2394a905c0b5015a368a903d2071d4948260b691b8a40f09cc775520590fe1d72005c6d723620a4412d8193031e062c0c291f700e20a940058ea11c3e393c7368eb5016212c490191d3023a3a941158d82a40705340a78087009237aa005c25b236247dc1528071030a063c0c9800b1cf238ac78b84b12402480c6c651d380b2474a901c22b1e01480602c802f015647f608e8b0180c228ce050809394661cd2005c25b2362002c8fb81c1054a01c40c2818b031e064c36b82910da21b3c366867b0ce609cc0498b0106260e8410d83a3045a0acc30087ab22661c543d1825f0c6638f402c91c8960347f4049c6cf012602c405a8b011d1e471474551fd854a01c48fe87ab0e2a1d348ffce2f1e6a016425880a0a3fb0a9415a51f7830a062c0c781931dce394c7138ef71cea0a7c0378059096202c4050874d0e2a1eac775829f0da21b3418991d787420e8c15b477590ba1dd2580c2a500e21b3c25586331602097c3d287190e9e02840588e4d0a563a42005c18b004a007436b91b10522096c36986d10d9e1b3410a83a10746022c0438193031e061423d814d08f20f34115800b23ae38ac70f8e171c7a390c13986330a56)) (q (ReplayFast.packedGroup 6 0x2e0c72a81dd1aae177c11f8e56867b0cf4952c38125431b346b351ff8f821fb443e90fc867b062419e83730cfe19cc94f8379254207648ff821f064e2ebc949833718020b9c34992a2a3ff0624138867f0ce647fa950c18904e219fc33992a123ff0c848ff52a18cfe4a841959131175d4a860c4929f0dae19ac33d86d325422cb45d7833718021a4c95281dd17e2177c11f92a783020f22952c2e725471f043f6887d0d854a86335867f0cf619cc193832d045a177c31f8c98a53f19ac33f867b0ce61b346018321064e087c11685df0c7e355a167c343068a0b3c16382c304a61d623adc18906411d663ad8759031635ec72b929d847a08dc72a82731c9d4a5605980a08eb309c472c8d95031238c494a8dcf24b24a5c0b28dfd1d0204640c48e31252e37f402c81090eba1d8443f885d0eb21e7494d91bf00723b2c1108ea8a52b09e413a8ea904663c123add2951cb21d6c0c08e808eb7062471880ab023a4a6402b827100c21cd439b887f11021e5c3ad91bf1d964a6c6e7827904ea3aa410e8f04a5371b3c36892971bfa039c0a6814b0036021a94bc6cf0da24a5a94cc6cf0da200ac0168dcf1bfa4a5e063816702954a5602b80710316063c0c981851c2e398c72680ab023a04243ae876110fe217439a8753014212b425484a324ea397a949c32d06662cb2948c2c707020d0a947c49501154a363ad88810e6d4a2e72986331cbd446688c8d7aa513063c191528785320a6c75f423ba48a3afc7788211041617b40df8efb04763a72942c5e70cad1f2e36686d1074208643e54729895a12a43945283a5064a146d8814f1b6d4a160aa81511bc54a0e6f38e4d02a636ea940cdeb0232387a93cd27924fb1b3432d5279855a1c528fbc2c323ed49be12f80a10e3e1e92924d24924de370a93ac6cf22663d8c71c802b24e3047403052678d9e3bcc8998ef0a4c31b3c23b8f6308f600ac03d525790de1e6a924c27b04ea3a7291fc789246b21bc39c51a180b64682916c06f2501482e36784ab095e1ca676a91331da51c7602c80a12432043a38cc0bd25011c56005825b0d9e19ec339922d031e1ca438a8ed51c46499c899860b1da648fc8eb8ebf0e320614738471980e212bc02c829f24e23b842f49235245d1c560c7800b247e1c64394818f04b648b4005867b0ce61c5411c82370c061c7471e8d9f1eea17ac92b8a1e8e3b08dc11c805b053e1b3c366913324163d4c38e8d6112ca192c91751f785ce45c41a151e3910e1f3238ec6cf22663d4c8eb920b053e1c727a9c5eb0be23da238ec6cd1ac2259491a864b1b12389c93e91e28e2b1ca4916800b04b61b5c33d86730e3a180c38a8eb11d72475c2f582911d3a48d48fb47158cf619ac2ef82490dae3d4c38a91d7052247dc139827b1de2370c77d85f10082354404585d709223bba8ebc6d10d9e49ea38ac1bf00b60a7c9359249041a1e5c38a87ab030a0ad40588e8a9ea71b3c8998f750bd635442eb84391ea51c76394818f04b648b414f86cf0486475c8998e3d1d62367c0df80ad005e492438e82b4a4af04740c28e8a8e3b016c36886cd0f561ebc38a871d0f2e1ce4105806105f604741d083b31d154926138827323df471c77951d784861c6412d800b0cf619cc30591d71d5e17c431291ed8c6e35428ebc25b245a1ca402d829f001606fc8f68d9f24d6494c7af80ad23ad47b612d922d031e47b438c91ef0be219146cd86cd249228a28f7d22d241606fc00586730cf6182c02d825b053e08343cb87150e6a47bc6cd802f00c2492608e81851d11482e05680a7241647146b751ef84b612bc3cb87150f561c8c12d922d053e0ad49248271238e36228f6c05b053e387c6bb8e39037e02b425785f123af1c8c10647198e52063c12d922d053e002c36886cf0d9a19fc33991d707420c8c8f787191c4638f493c9133047238e470f85f104e6498238cc00b245a063c39491d723de19cc33f86d10d9a0e8419182fb04b61b3c33d80590e3244cc305925723da49d2940c18b1ca1495e00586730cf61b3c12d922d0e521b4436691d707420bec33f818f064647bc02c87192266182c92b91ed830a47b292bd2771ed217c46ae471980e20a7c33d86731daa07148df87990e321e9412f82731d6208e430192771ee947be12d86d123de1b443679280a3af1ca40c786d10d9e475c92b92819c7a49ec7135257a3ae1ca40c7922d0016096c36891ef8d9e19ec33991ef2266182c92b8ebf24f709bc0128478a4af1b3c89986d10cfa19cc0c984790a1e00941378ef11dee17c427d8d0ca3df1b447798ed504d609bc0c28271037a3a2c0c580b11cbe01bc0c991ef09623dc28ebc00b031e48fc0388729245a002c12d86cf0cf619cc1d991ed0c0649d493b92571eea02c48eb9133095e3da27b1c6cf226611dc6ea848f1ec549d63678ed51dc244cc76985e91ab947b60388729031e096c916829f00161b3c8f68ed51c4639c48999271095e3b4a8f6d22d0486332411c80710e52096c14f86cf23da09cc75891331d5e12bc8eb4cc9816202b46bf4729a45a002c12d872924ea3324319927b016202b494083b324ae090c6bf52818e5233240e2825b0c66016c039922d053e1b4436683a105f646fc3cc87190f4a49fe13b825ea4f7096c6648729095601cc8eb922ca3db071402d86d10d9a097c3d187a50e2a) (q (ReplayFast.packedGroup 6 0x4b863f18c108e3f0064050871f0e2d4b7e3688ea123be3b9a96ed2dd1cd14b1e0e592c6a5bb0cfc77e52db88f23c3a3f9c86f0fe520063f08800a5b31b44142826aa5af1b3490592d58cb63b9292dd25b01414b4e3a780a0900f0cfc0508807026516b605085ad09694a3605084b90b5b16b43a640e7805a015c055814f00c64a3407352d18156060473852cf817602e472881891c454b36773833f1e09479636686d123c94b2e52183aca59305340a88b5b1b954b1e368828304d94aa608d92a8a58b48fc0d552c397f60e046b052c1867e04ca6f5c05701464b026d8c02b005a37ac6d88b5b1be94b0603c8063257f48d43a252bd817a042295dc33f04b94ae6263855f0a5d4ade2af8d42a56b01c412e52b386f20ea2956c7550e92028425184a9095a498474547cf91061f3a955c057015606ac084921d0f114aa608f8e1aa54f20443f0874a8f531ea4952c8350e912d6e1459262948721d43f349ab93e226ac5ad80dd148527c64f880db01c62a2a4f8c9f101ca2622950c7a9003220d4390529f83121b340c6865b253b390c3748e488127024c031529b90ba1d4a939c4c523591cbe3978818a2fb451c2c9512d8d9a1b441d883a0940b1a4c36048279106209a3e6d17d0f9921d643b887492531d540504821904221044464815910620523e5c2c305d1094e36786d104a61f2c9398929031228147828e3100b2060474080b1031a3d248968eed04de46c40128ecb08f20a6c7a18073095248ba896c6cd225a4a4e32d8f4ea25b12c4896527988f23d0a896c29900e249b2601c26f1dd928160c486d70da6281460192a7162d300e36b867f0ce60c9c19091b1043e0cb41488ad8940b1b5c33f867307462b643f18327064246c450247e387461b4494d87e322351e8e3d1912d05652c5e368929295b31b343688ad9162e0de45714929a4e639643e582530dae1b4c93c8e5112520f141e4832d180549e672c86d70d9a1b4c36891b124f24a7456c8b1706f22b8c19683c4a53b1b5c94e52799cb21b5c93c929d8522087c72b5293a536304293cc6cd0da24a7456c4c038d9e1b340c18187036e385c731830118062f842b18be89953016c36891bf041649047294929a4e632a449481831c9932a67288e590cfe19cc3688e17064e0c0494d8b9a9253394402d87cb1caa49cc72c829d04a61b3c33f86730d9a1b441d280b1182224a46418ca9253646f4193856f0322398a939c7cb031649e472a5189a4fa1c52512c79b0415281610f82908f97094c502818b04a6281436686d10f960e841d88e568f97094c5128253140a0614726867f0ce6063c70b87cb064608f49398d7a8f97064c731818f1c2e0614726821d044e1f2c8d88e4f1af6096c729920d09620a949004a05867a1b345028e5923120de46b34a05867a19fc33986cd03122814112832725264a6c15d929d962e0e04567529b8d9a4a6c1ba838119514a6e3668c0306f22eba949c67b0cd62814118823f0bbe062433f8673044a0c9c7548f4d23124a4c2ea8bf0a5270cf415682c7165a0d0a8c4ca2519492cb61d491890f99289615d8b12940b062419e867f0ce61b341908a0505762c5c5128ace940b19fc3398321067a1b345028baf195228961c08f22940b19fc3398321067a1b34791837906ea300a3f1c37d1735094e129833c8eb3467c173433d8da2316a129c33d0316094c72b42cf8d3a159c3774253867a09c48e38b2d059e1f3444387b70d9e1b340c2818f0316064c7268e171ca648347318253253a35ec08e8a2513822814195856f135648045a4433d965a0cf416787cd110e1f8c3ac8f05252608c475483a925554a4e19e8f228eb32cb419e8e59031238c413891c71dda094c16787cd110e1edc13982751b9e4a5c6fe80b90eb22d2616182e6965b0cf416787cd110e1edc13882c7165a062c8e38eed04a62d2476591a19e46087c1128ea904e63c125a4c18b04e2471c7768071031238c47918b4904e609e4782823d1b2a06340c08f491d02480425484ad094644c67b18f42994f3d0c2558f4e96933c8c13886d11d520b9c11b82311b2a3c145a48dcf04ea3bb4600c1cb04d92d260569299031238c494b8dfd0172046c8d0928d25352cb616382fb067a0b3c3e688870f6e09c436686d11cb2471c1d08e53031e061470b8e4d1cae0ccc1d8929d1caa35ec139811d05ce26aa19ed2a5067a0b3c3e6888710e21edc13886d1165a30041bc8b4904d63baa600c33d06e64a7c0c492a0969319ac33d86cd18020cb4198832b1952329c5a486930d820b9c30681d90bbe4aa2600c66b0cf61b346018baf25260cdc1738c0103b2077434986c117e218342ef4b2d867a0dcc33f867316590b3e33f8673059e0dcc19e8347058e2cb616192a103124a7c1bc8b2d2262087c9498327175d44c60c486d70cfe19cc3698321175e06041e34b2d8cfe19cc956929322620c8459652ad8dae19ac33f8b49175e0cac17952a184e21b445c1c26b1ca50cf6129833d17064a841bc92ad1cae4a7410f82311af6394472a8057015a46fc3cb92b190fe1eac15b52af80620192956ce4f04e6395472b92ab8cd619ec11f85df25522ebc5f881dd25254aa6196832b1692077464c4b83867a0dcc36b86cd0da60e041ba8ca91706395c10f82311ca20f2418081831c2d2e0e335867f0cf61b34727913104e6) (ReplayFast.packedGroup 6 0x6040c6818b00ae3d247488ef7015601c4151874301421d343a8887f10de1e143af92e9074a3cd41128f168e87063436786cd26523dc48998f65095e196c7c24107a42623cc0c0818d0316015c36782fb0e863b747a48e91236202ac08e8ef71e6a01c4151821f1d6a00bc0e0920100c21cd443f87f70e264ca47b8913308f23d9401283cf043600642f38107084d4ca636684a709563d947c293278bfe197a992cf85247718cc7b84743a42623cc0c0818b00ae1b3c368923b25a23b2c738811d0e524c849918ebf238e09bc1388021004a052c23c814d1daa01cc99288810e8601e46e092d91d860e9414e91bca64b1d3c3c380a106f606aa991c8f326421ca490981811ce204740c58ecb25a2015c03882a316014c86015802d1b824a5c6f7531b80ae4c5601880628e531b3c394523b8d9a48ec938c4b10cb646da91dd2130302062c02b923b0fee21fc39a9315005e4c6c9388e80a6374c54017923b0fee21fc39a91b12426060402b931b1cea49c60559270a63f0aac77e531ba4761fec43787510302015c02f807105464c6c05080ab19924c761128e78a63318cc97f5315a4761fec43787510302062c02b9315043e4c3c7548e6d00e20a8c98c5315a4761fec4378751236206040c58eeb262a01c498d8ea8a62b46c477582fb0252094c36681c90436088c98a8f2d0c66196c97b531b80ae0a8c73e93198156028298bc3a5056d4c56367867b0ce61b34899930b8cb6180291dc2fb2426015c367923b26164c440e4821f04363cb42f3913308f23ca4989c3cf08494c4602b86cf1d6244cc23c93091d5d4c3e8d88eeb043e3a72985d21300ae062c17d923b23e646c4367930b1de6499c986d30908f147ce3678f43226611e47a08025079e13ec8f9821aa61701c491d92130302015c36782a324023a2c89984791d124c261e7930189f6108a977c4fb186148ee8d892130252094c0c0818b00e648ec3198eed1cea0aac775821f25cf480474e523b85f6484c02b92e725de179c91d92f70bfe3abc10f8f28a5ef3af410f8f3ca5df1b3410d865f03923af2973c0732362484c0c0818b0d9a4bbc32f80732362015c2f3923b0bfe3d0474492e71de14bbe7a78e971dfa4b9e1519200a42723cc0948253030206340c5818900ae388c70d8e311c8646c405592eb1c4e01c415180a10e9a1d4443f886f0e6a1fec97382fb25de38f431992131c914bbe02b86cf226611e471c8025079e086c2f38424a5cf06240c68e4325d6062c71888f31c4646c471382a30302386c055805700e202843a9885d0fba1d4443787fb0e9a21fc39a92131c921ba41c483a51c5e0894715521380ae1b3432f85ff0bce484c71c52ad8b1e12e2479c181031a062c0c4805725ce4ab470d8e311c8602ac15392eb11e64bbc050875110de1e6c920c6d1237e082c9208e2691e706240c592ad1c620a9c0c08e1b01564b9c33f8673040a0c9c094825300ae1b5c36983c91c560e94479929ea55b060402f9301255a02ac6648e78a55b4b9c0c0818d0312015c36786d125ee0a9c98292a9023a379c7489297018e36ec0a5806d029a4c1c3cf883525594c1e36891bf0416490473a530580ae488c41a879f0416004c0028af8a6034b9c0c0818d00ae1b4497b82a7260a4c04748811d244620d43cf91bf0416490477b522380ae1cf43b19222a60b4bdc15392e70302015c05580a31b764a5c96c8de71cea046c05c91bf23960422980d2f7054e4b9c02b86cd260221743a9879d0416084400785e70142197c981c4b1236d4c0697b92e70312062c33f8673040a0c9c366930125f24c0c6035217a42e0842981c1810d9a1ba497f53018f161d8497b92e70312062c33f8673040a0c9c0c086cf0d9a2f9497e86e925d24bfe32d8e96a5ef4b9c0c4818b0cfe19cc10283270302063402b86cf0d9a1b4494c8e811e9202ac08e80610e6a1ce439d887f10de21743ae878925f204240868be5016e159c97b52fd8d9e1b343688be506f22e4a97dce8b22663a2297cc78b0ec2015c36786d1023a042408680b70abe4bde0a5814d03594bce050838925e31d4c42e87dca5d3015c36786d1023a04240d580b725d14b9e973812904a606040c5818900ae1b5c36686d30da2386c71880ab054e4bc41e492e5074a4a7c482838112594a7e0c481811c36062c71883a5031a390c97586cd0da246f413891c71c4e095c94f8c16a5e306240c68e4325d6062c71882a70302386c055812904a6015c36786cd0da24bbc050874d10fe1d049788db500564bcc9548de1018e052c0a6807b00f211ec1388477238e38f4713863325eb196c72452f383124bc46da802b031a390c975818b1c620a9c0c08e1b0156015c9778b00a5e306240c68e4325d6062c71882a70302386c055805725de02843a6887f0e6a4a5c6f0802d023e0182977c07100da389c976d2d91b694bae36784a9095a38f48998e38a5cf06040c580570d9e1b4418092991d0202ac08e80610e6a1cdc43f88810e9a1d743a192e701320a6c1508f051dda471c96c826f04e2373c010807925d305340a552e783160604740811d015606347a480570d9e4b9c6fe80b9021613ec7a091331e8601cc25480a0a5cf062c0c08e81015606347a480570d9e1b4494b80c71b9e052c036814d014212a425184ad24c23d0a972cf05060238aa971d21d0ee5)))) (q (q (ReplayFast.packedGroup 6 0x378c78b858f1705378e14d82b69707371c78492d11e251d0e055811d035605340d88b830da61b44366874305f60e8436b81971bde0f340c9809300ae378c95491cf0f5d378e7278e6323a2042c05b80b91bc6013c8904b838da237bc08e80ab0126015c6f587350e7221fc437875d0f121ebc0d881ab2552395414d82b304e209cc5c152a9829a064c05e814f02a2042c8e88f171bb2383414d82b3243f09c48dc51d18d9e1b342af8567141137be3a182fb03260474055809300ae44b472b8f35017a37bc7528deb0e6a1ce443f886f0eba1e2408581b109f6163c794843b1e6137be0498e5700de04740558057258e4b2477581ab23a20a843c580a110ba128c25484ad0e8e49847964deb80ae487a083c069023a02ac0498057020e37ac9098def1cb23c1405e92bd25561d740a6815110fe373c39a806316b600bc7544def820e37ac08e80ab054e4c126f5c107032e0404049819500d2047405580571ca23b2c05e92bd25524aac3af8dc1029a053c4378def0fb646e49908ebf05460bf619f8384820f065c0808093032a1574034811d0156015c0838e511d960c0c17e92a91b824b5c0a6814f1bde46e49908deb012639447658ebf067e0a8c1388def1d8e01bc02b86d70da61b4476183c905220bc459982e90f821fb444786d10d9a305c8de920b0dd54c86138805725b20a1c7618e9b053a00bc1598061263b48d43d752d7a55237040498e5100d2047405580570da206ac519878b06fe0cfc42e8ebf0f6209ac96c827105663b0a954c0931ca201bc034811d0156015c3688151035628cc3c5833f10ba3afc3a3826b04e200ac03c4deb80de1b3496c8b5b1d7e3a6c151833f038228cc0a78def237209c412e865b0f4a3b94440920b25a528ce05e806f245204ca083c197023a02ac02b86d70da60c047918107029a4aa40d583c90f1221bc39c8063005e08c4754410781260c0472c806f180602ac080805725ae3d1c98e8029005600bc0188dcf1d523cfc043808916b609c424892e51e860a6c24f91bc80d3047405581010126015c36686d10746041c17d83a11bd60c0472c806f2552300c96b8f47263a00a4015802f0062373c7548f3f01122d6c24892e51e860a6c24f8a3300d14c760498e59017a01bc08e80ab00ae1b3c031873510fe1c4c00c83cf08f23d0c1e983d51e7e10dc7a052d78126396405e806f032e04040ca811d0156015c36786cd25f2018c39a887f0e261d7400c810b079e13cc23c858b1e86163496b52f9805200ac0188dcf25a23cfa96bc0931cb201bc055805700c61cd439c887f10de1c4c3c48019035a0f4c96b8f3e98071b440de81c518054b5e0a781511bfa373c02492d1892a0222954c11d0156053495481ad259f1e24437873925314aa60cb80930da21b3417d83a10602396405e8101032a047402b86cf0b1a162c279810b0eba21fc39a9299823a4a1e055927180ae01a2914c6cf0d9a1dcc3b8886f11021d7c3c3810b244706b4279858d0b1537ae1d186d10d9a041c17d83a1023a3b2c1ba837d13a1041e08e80ab0126015c08387431ca201bc95e875d0ec221fc42e87350ea64b5c0508deb1d36487e01780609bd702ac02b8061005200ac6e08b5b010e3b0c143928695f300ac90f4743823a02ac04992130e8639546f58e4f258e2be47294deb823a02ac04980570d9a06fc9829223055220d4734879f24511d0e9098743023a02ac02b92bd0eba21fc39a8deb1b8e00ac0305213823a02ac14d93049bd7015c08e92bd0ec221743ce875d10fe1cd405586cd1bd64c1403082a9000a00bc9099229a50a083a90fc15100f1484e77e92c71d7937ae08e80ab15f30a8498248f38cbe3c7a083c1070dae1b540cb809302f61d0e02b811d0e864af43ae887f0e6a1d8442e879d023a02ac02b86cd260a018414d82a10552001401792df041e4b642f3865f1df91d0e08e80ab01264c1414d82a11caa4b6472941078dae1b540cb809302f6053408e80ab0202015c3678e5100de02f495e875d0ec21d7c43f885d10de1cd43a98773026604d40838ed508ee124498a8ece820f01bc33f86730a563b740c983271d961f8c1bb84650141024e367867f0ce61b440c4818b031a06044799213020e024c19392d11d963b74738932126463afc8e3826f04e20084012814b08f2053476a80730e860e9497e8ec325f24b6442e8dc10e8e01e23a1c11d26424b440d592ab0f164b3c42e8def0e8e4a5c03c8dc08127484c0c0818d03121b348d8874304aa49c404942558daa1b3c33986d30cfa01c403680731cea370c77992672266471427d850f0b5e3bd42c78944812746c408392130302062c02b82551dda39d4055811d15f202843a8809310de000c9144af9a3621b34155865b1df9024e9098181236239d408e80ab0125095690981810316062402b86cf0da237ac12a92a9023a39f474092e91bce0a8c01580c70142052c3a6814d10fe1d0403c8275263909566f581072426062c02b825500064a6408482a3243d09566f581072426015c36786d104aa052c05b8af89bd7028c6f5532b80ae2c0298cc2a305323c1212ac18b00ae1b3412a8deb0126028415182a52525024e02b8092a5d336ec94b8de69bd704a412981810d9a02ac0578e8f1b76471498c8e8a84ab0534094825300ae028c6f5825516011d0e8d881072426) (ReplayFast.packedGroup 6 0x9ac96c827115f236d2083c06f054e1b3c36686d124821e7c3cd883510de1d543ed80a1070a0cfc713826f004a11e471e84ab25e901a602b867f0ce60404034810705fe0e9c1b982a706020c9c3ae8aff0e86028c0db8187144a4c1c6dd879b25b221bc73a87db05f906de18083730202024c0ca8ba1017a0c0415380570d9a1b441ec833f036e084410585e7037a06fc32f826f25be3a7477e8dc30dd22d6c0d98bb4836f1b3c3cf879b106a21bc3b187db021e0e242b3856d0e3206dc5ed474386021d7405e806f054e0dcc080809300ae2eac0ca8ba10e8606fc105879f0f3620d443787550ec61f6c050810f0ae20e225d5c301054e1d7403780570d9a061c983879f106a1d5405092ff17531b3c25584af25f52e861b980930da2065479a8f17077a1c645d48b8a95ff01a408382ff074e0c04080867f0ce60dcc193875d00ae0ab4056927d15fe28945d08f84944b0c043ae83730dae1b4c0c383c90e3228945d74ba180de0a9c36686d117563bdc19f8ba11bc62e6a5d5c6cf0da209bc135802504e211e48de84ab1ee12bfe02b82a7060202b493e875d00de024c57f83d917561ba425892f299534bc40504bab8da2470496e890384e209aa3aec2a701261b344818ca90f3621bc3ed83890dd2196c73447438d9a0f6419f92df0e860ef438c8bb5025e158c52681b517551d0e77592c71d490f6636786d10e862e4a1d3c093074e39640348e81020e040433f8673064e0c145f682ff22423c8c3ae83d924fa3d3a1eccf23012639640378c030202015c36782a9096237bc9728f13041a1e7c41a87550ffe02841ec80a31e86373c29592d9190618cc7764f138bd608fc7a64def8552015c05680a125621d323aec0931cb201bc02b86d103660ef497280ad053649f47a784b1237a09c41358eed239209cc6e792631d510e9e034830517da024c0c28e4d1bde1b3473e83b1074e4bfa1ebc26f1ce90e9e321871485ff01a4049875d060a0bfc72c81851c990c160c381931d010bfe08080690eba2fb41d181070cfe19cc3668def064e3c4c60180bd00de015c36786cd05fe3d1c05784a301421d343a7875110fe220443787350e2e1dc4402879b041a179c32f8f4f0be23d048998f430a5604d40a68305000e0192182c057003211a4014802b08f602246e742ff9d02448418282ff180602f402b83d7041a1e7c41a87ff07b23d0c254852b074d0f66367913308f23d041e784fb095a10aa1ebc6cd0bce197c7a785eb0be23d3421e8f40874f01bc02b87550e421ddc0508135015a053497c83a700321f941eb83d910cb220c4328666a243300c05e806f00ae1b3c366912104161e7c41a87550ec6043c27d8f4122663d0c254852b01422f9405785671e8e16a45ed51218d9a3c4e15492929bdf041c03486cd0da206141d082fb15fe0aa497f4aff80ae02f457f8e8b095201bc983879f106a1d543b180a1021e02bc27d8e8f08763a2257fc6cf0da244cc23c8e89004a13ec137810f1cea1d841508aff237d2fb67a481851d211d761d1810700d2040404980570dae19fc33986cd0da20dcc1538301064e4bf43f1875d120601bc512819517da3c5c0569305023638346f18ba1067e04bc77b8a5d04de09ac0b681cb052d378e6f182110f3e20d43aa80a10c9649f47c24de38d9a378a5f6c3730202024c0ca8301054e015c36686d117522e845f688350f3e08446f1c5e70c8a197c7c24bed817a01bc02b873d0eee04cc0a68f35037608c42d48eb51ef200bc0578064975301bc15380570da20cfc0978ef704de09ac96c81bd04e2376410580a3005601e4952879e944b0c041538a24970709c412e4a25830e02f403780570d9e1b345c18e89144a3a3c2cd858b09e6043c3b0885d0f3a4c1a512c18700ae02bc2508a249707061c03780570d9e1b3489985071d16162c232859b1d1e02bc512c0a10ea221bc3cd93069207398c0c38e4c8ebb0c0497e82a70202024c33986cd0da219f42ae875d12061ba41bc856d1cd22e4432f842f0a1d240e04980570d9a240c51284fb0ad639745c180a10ea221bc3cd8ca8944b1b34481855d0202024c02b86cf0ce619f45ec850f2266397c2548b8301421c743a8801310de28925c1c093015e10ec730475d86e60404049855d032a4bf436786730d9a19f403780bd0a561d0c1bc812f14ba06d45f6855f0ac22f6438e850f015e44cc21d8f6e8e871b343688ba10ac615b45ca85171721041e034810101261b3c33f86730d9a1b4433e8e511ce206140c383271d963b7408387290a563b5489984791da6143c01284fb04de3afc19f8b9106fa30c2394c6cf0d9a1b4497e837506fa30fa083c6cd020e4b5238cc6cf0d9a1b445d48c8907023032083c0691ce2061c76e8101030a3b2c33f8673064e024c72886cf0d9a1b4433e86e9020e3afc19f8ba1187e14ac4e88ed5020a44cc2878c30820f01a473881871dba061476586e905561ca40498e5100de015c36786cd0da209bc135802504e211e476a852b19123b1c1de8ec3015a46f2034c069020e1d0c3ae871905f644b476347198eba01a4083874303263b743948719245a024c728811d0156015c36692bd25561d840a8885d1b821d4c96c80a11d7e0a9496a475da312041a3a1d2cf1bde064c08e80ab00ae06c40d5814d0e861d7443f87350f560184014802b0062)) (q (ReplayFast.packedGroup 6 0x394c77686e9026204bc1c08ef70322389c08e92aa9d9f46c41d291a11dd9391e03491b10d9a196c00583d90da61b5c0cb83c90126015c36a8ecf074a391c72c807502a205ec1498a369d9f483436686d1237a32b46098ca50c964b747a74e47874a3d3c72384a5095612bc8984e47812601a48d8920d00ae48ba6f7d2531eda129c7bb4de39e9206447184c038e9a02825d5d1c51e852e86002806495f30e9419f8ad487b34c6414e8eec80d31b3432d806887af1b3c25484ad24490e1636881bd038a0f5a083c6cf095212b47a191331e8101a6034818f020e0bfe17f82a905563b2a17fcee5054e3d3a083c2ff00d2060c0c781070126015c36883851dca39a474b8f4f1f0a46dc03780a10e9a21fc39a83d91dfa09bc0e58ebd0e8700bc03243d9812639a40378057236e02843a788810f4a1dc4367833f038a097413891bb026604dc00a80030a563ddc89984771eda11ec92e8ddd238a476c7bf438585fe01a40c7810701261b3c1c28edd1e92398c1ec8ef7067e1d0c25584af144b48ac7b8474387b23bdc0e280931cc601bc02b86cf01421d3c3a8888110de1e943fd82630c663dc489984791eca0f3c91b43d98126398c03780570d9e1b441378025039611e475a8f71005e12ac3ae438585fe01a40c1818f00ae1b5c36786cd0da612c43a183c9070a289403780a10ea221bc3fd83d915f239c47658ed51d862bfe3748afe95f32be436986d7031e060c1e486cf0d9a1b440de81bf180609bc96f86e91cea3bcc57fc3a50a56322257cc4b100ae01bc050875110de1e6c3a6887f0f561b4c36b818f03060f2410582fb17421ba457c8aff1d1614ac3944ba18da23bb4782826b04e20ad257cc6e915fe0e9457c872895ff01bc25886cf0d9a32246f78af98a563c3a512c6d30dae01a40c78183079212c404986cd1ca239647268e550dd20e944968dee870b01a40c781830e8612c40498071070a394472c8e4d1caa0e946f7474389620bfc04980570d9e1d0c1298a25241a394c94580a10c6644cc23c875124ca39741e7886f0ff61092512c09300ae4b646db806d00561d76050874d10fe1cd4032474389620bfc0348183031e015c368806f01421d443a9886f10ba1fec3cd8833070a0f643a18e711d023a2c73a86e90a5609bc2bb8021260e13cc17d81168e8712c417f805700de02843a8886f0ff60e141ec875310ba20cc3a6887f0e6a1d04034818f0da21d0c51286e90eba14ac779826b25b209c457c8dd6944b01bc3688eed04d64b641388af91b9d1d7617f8069030615d42c7875d0fef3bc43edc43b1de91d7604986d70daa1b3c36692d9258e05ec54e819b02a237ac6de474389620bfc02b806f01421d4443787fb070a0f643a78881100a01a40c7867b0ce6107430587431daa14ac1ea87498c5611ba3a1c4b100ae01bc050875110de1e6c36885f12486191e36786cd1dda3bcc374852b1a5d0f6602b86cf0da2116c23c8025079e09bc75f923724cd0e1625882ff00ae01bc050875110de1e6c3fd874f110220143d2874d10fe1d040348183031e1b3c33d8673070a44cc23b84790c1611ec1e783d907ba12cc8e286470e921d0c6ea815124c11d260378ecf1b8200c40a8807a8e87015c2f8923c8c8f015c32343d98d9e01a40c781830962015c03780a10e9e22043d28805070a11e41e791330ea221bc3fd83d90c8f39c491b8e8887b3041c03481830da61b542d786cf031e12c402b806f01421d3c44087a5100a1d4c42e87dd070a11dc23d874d10fe20243a086cd0da20f64374833f070e316462381a10b1e49842f88ed887b33d1c2c784b4870b01bc25883d91d96300c7a1852b0c660e121ecc6cd0da21ba419f862d18bd06de36786d1036e3a021d3c63318710bfe0348183031e041c04986cf0da202ac05680a3015e39347408e911d2e39e46dd8e8f25b2471473a81b79d160cfc319852b187101a608380690126015c70b8e231c8601bc17f92eb036e389c93e8e4905520e9c1c480ad01464bb471543a78be217ac71c84411c8d0e268e1820c836f01a436692f500d2388c15081071c864bac17f80931c2e01bc02b86cf0d9a06dc71e852b0c6634cc3748e31030a386c05580a10e9e22043d28805070b097c320846c836f0bfc0498e1700de015c367913308ee11e471c847b0046007c1e783dd0be238d401884250fee1fe43fd887f110221bc3f787170ea20fdc00c80a109ba02ec05580a31bc2386c6da816d01f1041e03481911c46064c71881871c3619fc33983270d9a041c3f1872925ea38bc1d28e2b05fe024c70b806f054e02ac02b81b70f3e20d43aa873d0142119425284af24ea38f20dbc2a7041a17ac11f8e46820f01a40c88e2305fe024c70b806f032638c415381871c3602ac33f8673064e015c36786cd020e08342f383850cbe38ac72485f11c7244cc71e84ab01421d343a7887f11021d043d281b71c4e0cfc3198262870b024c70b806f1c621b5c36982ad07922c5c93e8e490c8e37ba17fc6d1037a07141378e26820f015c0348191032638c40498e171c46061c70d80ab020e0a9c3cb887f0f560bfc15b92e485ff064403481871c3602ac0498e1700de388c0c98e31054e015c3cf88350eaa02843cd886f0fb61e9c3a486cd036e389c0e2833f070e098c32592f4836f024c0c88e1700de061c70d80ab0da2) (q (ReplayFast.packedGroup 6 0x6f41319325067e489491683d5226128ce0c3818324fa385c915833f1b96024c03491b1241a470402b8eef01421d3c4408771004e02dc09c8a33245a14ac898c6e91eed28ce93e8e1724560cfc0498069236248348e080571dde02843a788810ee2372c01380b70266053496888050f4a28cc7b88dd907aa48da6e5d27d1c2e48ac0498069236248348e080571dde02843a78881100a1e943b8841d0cf619f400f83cf07da484419f92251466372c0c391309b970cfc04980692362483402b80a10e9e220440287a51b960644898d1311ee1372e19f809300d246c4906805701421d3c44088050f4a0dcc0ca8dcb226238f26e5c33f012601a48d8920d00ae02843a78881100a1e943b880bd026605349688dcb1b763a2c91bc63304c201dc2354dcb84ee01a402b811d1b9528ce19f827700d2015c7c2818703223a5c724811d1b9628cc0a692d0a44b0cfc20e86cf0ce61b4433e855d244a060c287922d0dd239247bb84fb0a5630a2916c67d0aba19cc20e850f0d9e1b343688c3f186214ac27d8e3ca45701a48d88093244f094c9458e68a44b0dcc912814d25a2489c0a881b71d2d489e6eb8ddd0a5611be319846ea44b0cfc36b86d50d9a1b4409b81330a56004c7bb825d0dd209c4537928f02f5484633d841d1c2e19f41f6801f012601a48d8920d2382015c93e8eef01421d4c42e88330ea221bc3af874d10fe1e1436786cd1dfa394c77991cf1cea47cc24a8089029a476c77b86e90a5634cc31c8cbea3b7024c03491b11ca6015c8ed51f380d246c473a80931ca6015c36b86d51b8605ec0a891d11dee476e0c88e27023a4af451983750355474636786cd0dd214ac54e51cf8306061c7138ef709f61ba429585769ddf0a8c98f4e17a38249f404980692362483402b86cf08ee11e424691c508f6385c77e8eef055647268e180a09c2f0f3c00f8023238249f404980692362483402b82a30142385c8e18f5d1cb63744374833f0056472492e81831d0947262ae841d0ce61b34368867d0a1e4bbc71a51c38e9a21fc39a8057255d385e0498069236248348e08057054602843a6887f0e6a385c0c392af1ead385e0498069236248348e08057054602843a6887f0fde1d0436b86d502f6385c7428dbb00620fdc03d84dd01f24a0a70bc2a32382024c03491b1241a015c70b81911cc63d5c8e48dd89c2f0a8c1b991c1012601a48d8920d00ae06548e18e351b6a385c8e4c03124b9470e0498069236248348e08057054602843a6887f0e6a09dc08e8dcb262a396a6e5c33f146605441128dcaa38349f420e80692362024c02b84af095a12846f78e691dfa096c7c28f7f238a3d3c0c381911bba0cfc74b8e4902a246de08e8a32a343163c9464bed860a2fb2786d1f11c5d23ce91a880c84ef01a404980570d9a09dc72a88f31e0a06140c78193001639e47158f170cbe3c4c08e80bd0bce3c3425684fb0216449c21448f384ee1b3447992330cb63c7a479c069236209dc77382a30126395419f920d00ae1b3c050874f11021dc43d2880511e63c348998f0f1db23c4c78f91318c664486130864108d53c4e36693269db30a8c19f8015002e04e4233826291e7024c03491b1241a09dc77382a300ae02843a8886f0ff61b3c76c8f1b11e610941e783d525b523ce36685e70bd223ca76cc27700d208b47804c8589f61ba461842778d9a196c13b4ba980ae493a13bcc85012601a48d8920d00ae002c1ec8ed904ee01a48d8800b07b23214049920d00ae1b5c36686d30da2448451280a11e261d447268e75079221bc19f8c1718221fec3198ba8944b12ac5124f13830e3214034800b23620f6413b91210126483402b80a10e9a21fc3d591310dd23bdc79a821f1e263ad2898c09300d246c4906800b07b2015c050875310ba1f740c18277070e44c4713833f1c2d44c604980692362483400583d900ae02843a9885d0fba09dc1c3874d10fe1eac39a8183190a448436b91311dd64c3c10f802f05220acc0309249023648246f85131812601a48d8920d067e094c12b9210a243024c03491b1241a015c74b8efd030e3e148db80a10e9a21fc3d592f71e2709cc159427780d246c400583d9190a024c90680570d9e3c4c13b8e691d2e4b740c181871c923e1405e91b701421d3c3a8888110de1dc43fd81390a563ddc899847926123db213bc057012601a4642800b23620f6478982770c5a44825d4ca2500ae1b3c37486451752061c745913308f24c4c7444ba980ae1b3c7b8913308f24c4c7b24a258d9e2ea42588a24a243483436786730d9a1b4433e8e751ca6489c0c181870142389c77b8751017a1ba4437875f0c563bcc933913309f6143c0878375186109de90686cf0d9a094c3f182fb04ee39d49138183030e389c77b80bd0e3a1ba427d8d330a56499a13bc6cf067e446c374912104ee1e94440874f01422ea4512c4af030e2892896d1331ee1448625580a10e9e22043d2827784ee0982789d1b1241a3b661828e811cb23d3c7768f490306041c71880a1017a1d3c44087a5100a3b3c319852b08de005c93f4ecf820e02843a8886f0ff61b3c7a191f322660bec7a084fb0e39391e03491b11dda024c90680570d9e00bc0e0801904be0f3c3199278990b1b4c36b819700d21b3432d800b079246c404986cf0da2391c7678cad190a304c65282571dfa) (ReplayFast.packedGroup 6 0x6548f88e7d1c16384e08e81ab23d64af2705cdcb0d9e390c2958e3d08f2470c1ee8e349b971d0c8e0927d012601a48d8920d00ae04040c78de31dda3d3c15280a10e9e22044028dbd24623d0a6dec09300d246c490691c100ae1d0c93e8f4f1dda0a9405086cf08f2470c1ee8f3e82571d0c93e841d012601a48d8920d00ae1b3c339867d025e04ac6de8197030606140c38bed1c62143c7768f4f09f60a9467986331d9d36f63a4819324fa1d2412d818f083a01a48d886cf0ce61b3433e850f146636c61528e271dee13ec679864d19f128ce3a4818f04ee01a48f891c1012646c4906805701421d44437875f1cfa38bc8e484fb1e691d260a68743238249f413b809300d246c490680571dda3d3c74082a5029e05440508dfd1b9e1d3c5ad91b911023aa413887170f4a391a3a1d1c124fa09dc04980692362483402b8eef01421d3c3a88753110221bc42e87710f4a1fec4198ba10e92060c0c38a330e8636f40998db1002602ec05e825d1bc209c410e92091c3e09e46da4dbd830e060c03491b10126015c36792dd067e473c7138ef7261a3bca519d20d0d9e1b343688a33187e04e405e929c94674b7419f8e271dee1ba427d85768e8705340498069236248348e0805724fa3bbc0508ba10e92061c0c187430ea221bc3fd874f11021e943b88277025e36c45198dbd043a372c705827104ba38040e08e1e9c171b543678087011a007c0268dd188f2125a6e5c67d0ce6107428786cd0da2372c6ee8c851b6936f633e8673083a143c36686d100ea054c6e58e13190a3782519c069012646c49068277238249f4777805701422e843a48183030e36c47ab87430ea221bc3fd874f11021e9436a86cf043a36f470b92112262380413891b91ba228cc24c4e01812601a48d8920d04ba09840e08ebd1d6a18cc9884dbd8056024c03491b1241a470402b927d1dde1d726d8c67d0ce6107428786cd0da23bf47138c851ded2e8693e80930d9e48ac23c91c307ba396a3a4c743012601a48d8920d2382015c93e8eef01421d4c42e88330ea221bc3af874d10fe1e143a48db11dfa3bd473a8ba123b63bdc374858f0ae936c63a4809300d246c490691c100ae49f477780a10e9e22043d28771067e36c40994ba18e921d0c0498069236248348e0805724fa3bbc050875110de1d7c3a6887f10121e143678ef51cea476c77b852b0b1e3bcc25a847b08ed1d260498069236248348e0805724fa3bbc050874f11021e943b8814d0e922e849418dbd067e3d5c09c8013017609747008271009a021a6dece75029e37c25d0c749012601a48d8920d2382015c93e8eef01421d3c44087a50ee22e8419f81391b63004c12e82711eb92e860a68743012601a48d8920d2382015c93e8eef01421d3443f88090e6a09dc77a8e7502a2370c5ad804901123a7423d802f096a066c0314749829a024c03491b1241a470402b927d1dde02843a788810f4a09dc156812f0e92382c5d08005005e36c474e8dbd243e09725d0c743012601a48d8920d2382015c93e8eef01421d3443f87350daa1b4c5d085af0322480c8fe8e1b1bce046c03151fd829e47f46f052038e861b4c36a8ba10b5e06442c680692362024c906927d1dde470402b80a10e9e22043d2812f04ee1d24705814d0e9a21fc4048e17242247f47478dbb011211ec25a51fd812601a48d8920d2382015c93e8eef23f92e8603491b10126483493e8eef2382015c050874f11021e9409782770ea221bc3a48e0b025a05343af86cf0d9a2e840c8858b09e6480c9128e1b1bce046c0855225829e47246f05203812601a48d8920d242247246dd8e75240639b2908ce271b6a387c901d1b9170707045c151c980ae04740854e0b82a239d473681c104f209725d0c27724fa024c3a1812f0e9205341b981951742053c0a891c90d9a1b447058e131c1a163c3748c46a39309dc03486d70cd619fc0628e1701ee089417951318d9e11dc0448dd70a56376270bc069236249f477791c10126483402880491eae37425d0c069236249f477783732382024c90686cf1d2e39d47488f57036e3a14519c3dd08f11d2610e80688e87024c03491b1241a470402b927d1dde02843a9885d10661d44437875f0e9e2204402874d10fe1e1470b922b14663bf477983d5239e39d48f9874323b63bdc29587488e871d3443f873504ee01a48d88057029a2d6c3a18e9c946749f470b922b012601a48d8920d2382015c77780a10e9e22043d2833f174209741388a32974349f40498069236248348e080571dde02843a6887f0e6a2e82519ca3324fa385c915833f1ebb024c03491b1241a470402b927d1dde02843a788810ee21d3443f873504ee08740328003005600bc0998e6d240636f27abc057239128ce93e8e1724560cfc0498069236248348e080571dde02843a8886f0ff61d3c44088050f4a1dc40c1818714663d747ab8e431f0a3dc41e980bd0c6604cc130846b029a09c423d8077011a37627aec057245a1ba47ae8f771c920f4c9804a33830e060c93e8e1724560cfc0498069236248348e080571dde02843a788810ee21c5c519802900a2014c0268dcb245a1ba47bb8e491d7a0f5405e81c10031372e7218e0d1bb202f40a981329467061c0c1927d1c2e48ac19f809300d246c490691c100ae3bbc050874f110220143d287711466))))) (q (q (q (ReplayFast.packedGroup 6 0x49f4095873904b60a9413b91f11dd51d5e93e806904ee04ac6d88077012646c4906805701421d5c8f8818f04b6311c3ed8e7d0d9e44cc04980692362483402b80a10e9e2204402874d10fe1cd403b8e2f023a372c2378f2c9b97015c6dec00700c5311e0958f288fb701a48d88eea8eaf1d4c42e88330e9e220440287a50ee248343678757026e04d400a87db067e3d047a7913308de3d0a3edc75310ba20cc7768ef11cea3bdc77e86e90aea163c3ed47578d9e05343ab8761188e3d047409133029e05447a18dfd1b9e18cc024846d08f60222623c6cf0d9a1b4419f8b83187e30e489986e924751d8674b8f4f23760cfc1388139002609723abc6cf0d9a3bb473a8ef71dfa1ba42ba819b141104c63ab80a080ef04ac13b809300d246c490680570d9e01dc0c281870ec21ce43a48db101421d3c44087710f4a201493e81312266098419f8c471ee21ba4316911a988f0cfc3fdc6331db244821c3ce430a5638f2130cf850a5628ca098c2251e5101de09580690d9e0e1c0c9819100ee1ce409887fb025a44cc7898ca7067e2fb4512826097db39242558e3c944b015c8db412d8322064c095809300d246c490680571d1238e409680bd023a48a23fdd1b11de23c4c04647398e720a8c1528f411e263d3a39cd1b11dda3bc47898eee826301dc1c38191032604ac04980692362483402b86cf01421d3c44087710f4a04b48998f1308ba04c40998013017a098c9078e4882630e1c03b845d0ea221bc3af874d10fe1e140c9855d0d9e1b34098833f1bc63a0222ec75110de1d7c3a6887f0f0a064c03491b11dda476c73a412d9c723bc47a080bd258101de1c3819100ee49f40968261944a3a5a096c069236204ac046809f025e053413b8093241a015c0a78151025a12942558f631c7a381c6eb811d16b646e47588271005e070412e87a710de1ce4031412d82a2027c096812f0da228cc8dd8ddd093e119422e827105163dfc60d82611d7a47d43d3830590de1c6a046d26709563bf203bc3870322064c03491b10ff601dc7778e3480ef0e1c0c981910ff604bc0a6812b04ee024c03491b1241a015c36780a10e9a1d3c3a8887f110221bc39a87850ee21e94402875f17422e0c8998bed1d2e0c147458ed90c6611ac130847b00ee09c40468dba97db04b4097814d0322064c0958277012601a48d8920d00ae1b3c366814f02a22fb408e91c9257a13cc2c5858d0362311c316811d012601a48d8920d00ae098c0028062988f0bec7a78a330c621f8a5f6cde11b6a2d6c9084b83829a3a240a781511c0a37545ad91b917063aba5d0c09300d246c4906805701421d44437875f0e9a21fc3c2812b04ee3bb49338e751c4e3bf48f98b5b25cd1fee0a6812b04ee024c03491b1241a3c4c7448e391de23d040a882a31baa2d6c9008eae870f04ac04980692362483402b86cd0da21d246d88387032a2e8412d82a501421d343a8887f10de1e143af87fb17da390c7098e9097db1fec03491b102561d240498387032a2e8412d82a51b624834367852b188e44cc7458bed1c79311e095809300d246c49068e891c722fb608e91d28ff7024c03491b1241a04ac6d880570e920e1c0ca8ba104b60a94050874f11021e94367814d025e1fec5f68f648ff704bc0a6809300d246c49068277025636c402b8749070e06545d0825b054a02843a8886f0ebe1fec3a788810f4a1b3c2958c4722663a2c71e814f02a2381c6eb8b5b237209c47004c478a5604b409786d50d9a1b4c3688e891c723d7c8e481511ec6157c2b684b30b5e311a5d0c27700d2024c0ca91f102563c4c794438780d204ac6d891b10e92024c90680570d9e063c3b0833f054602845d0874f11021dc43d2927d0266004c12e826304e20e1c7b28f85226648ea1c3c09300d246c4906805701421d4c42e87dd025609dc2958a330dd20e1c1d182bc9b631b3c93e93031eca4ca48964ba1829a01a48d8812b0e92063c3b082a3067e024c90680570d9e02843a78753110221743d287dd24fa2e847b28f8517db3a44899814f02a23dc47068dd90c6646e4138826097431d84151833f0d9e14ac51986e9070e2e847449133036d2e8636686d103322742519c6cf23691d863678f411e9244cc2958f428e93499c2958ef68257024c03491b1241a015c93e91c1025639a47298ba1054a02823a1c6331e8504ae3678bed02561b4461d8bed0256372c3a180570e921d840c98305236e38c23b0cbed1b96470493e809300d246c49068057032a096c51980a1054a1d8405e8e2694671d245f68e0a8e932fb46e591c124fa04b43a481930ec228ca5f6cdcb0e8649f420e806923621b3c339867d032e06140c38bed1dda3d3c6de8e310a1e13ec7a186330a5633ca095c12b1b961d0c8e0927d012601a48d8920d00ae385c74e80a11c8e107436786730d9a19f428781951b62096a74ecdcb0e8609dc0498069236248343a788810ee204d405e8f0d1c61385e0958dcb0e86470493e809300d246c490680570262385c05087611c8f064c71aceed054a3d3a3b0c0692362024c02b86cf032a096c1528e751c4e3bdc27d852b23923bcc3b0847910ba0f3c3fe84229c2f1d0c36786cd0e9a1d4443f886f0f0a1d7c705855d03260c146f1cde3023a488c8e44e0b8ea221bc3af874d10fe1e146e5827700d2024c02b86cd0da2) (ReplayFast.packedGroup 6 0x2ffc3228c068ff73b9418086cf1efe1fec1308481176d2f360348daf0956361c02d8e3097731b3c5ef8bf908c62ee2230c4611c0a3062230c6730cf6182c36784611dca3b4c76e8ee10a5617a45ef44618cfa19cc28786cf1c162f7c5e68f5308c23db2705c52b1f0a3d4c7054cf38d9a1b4452e8a4b06f2293265fc6730cf6182c03486cf0d9a361c6d78d9b223233cc6d34c1985761c62182c3050e890e1e36a84990d9e1b3436883871c8236d42408c19197e0e045db4e3180d2361c6d18d831ade0a9c01a84810152385e92d807c874f38141d38719187e0ef479e4e058a560e1c1808edc98bf38146ca446f8da20c0471c8e491bba11ba519c0690da2361c6bb8a331b5d1ce639c8c5e9c271b3c3668ef70e9238363748be49baf3bf433d86731de2182c6eb8e0b8c562fe2702c23d1e4536c6226849698bf19fc339832700d21b3c3688d871aee365488c8db0986f3e1436a86d31c091ce619f86cd0da230dc3198c5f0dd21ce261bc6730cf6182c7b68f850a56090461b4e058b5e38147bf4e078c66316a702c6cf0da20cfc61f8c330b1e3a5a61bc6cf0da20cfc61f8c371dca17b47c44e01847a0c7a323cefd0cf619cc778860b1bae191a6eacdd505460a847654dd59baa3bb26fec2fb00d21c6488c823d1e5a378e2958f3484bb097400981c502723b542958edc9bbb37747244de19e1e3b9c3198f1e87b34c641ec8ee69bbb18cc7134dd79dfa17c475f4dd5854e3afa6e7d1dd0e691ca61d28c0c8e331ca438c4dc1874a1c626ded2331e3d36c619f8301172534ce36786cd19f31ba469b4cf38dd217c46974ca78d9e1b3469b8d310c8a34b261fc6cf0d9a1b4419f86e9187d321605088050e9d0e9e36786d11eca3bdc7c29133067e0e9c7b84c59a42e0282623c2a1237d2fb60a891d097571fe4402c88110092ea602b80a10e9a21fc39a8065000a0e225d0cebf25b237025c1c0a12432042a57cc6d118a928ce1808a258c662e6a3fdcefd25b237723edc7710f4a20143ed47f7874a30423abc06f0ead1f6e19f82a300de1fea3d3c30126091d8614e82a71d851d5e05e83010e391d0e2f48c528e733b747c2867b0ce61b447b2860b08df17c4629426d85561b44917827104da072c13e8eb484b7096c7a7446d9eee19ec33986cd0da2182c9358c5888bf48d43d3445d893e015c91c427780ae1092131c809096d04ae2568ba881274a141c4408d84ea2be203bc6cf08f101a6366809300ee028c05780691b6e39848e2865b245501a603b80af01461b3c368812b030a061c0468f6304c649f403482771e923dc47c2833f074d09de034826300ee028c057808d1ec604ac0c286cf0d9a1b4413b8c39187e1174374874288bb01dc057808d24fa3dfc21d8f6c84ef04ac0c28077015e0234034833f1e8e10ec7a0406980d201dc057808d23621fda131c08d00ee028c0578f6304c63dbc21d8f5e84c7023409581870a563d9403b80af030e10ec7bc408d8256061c0c2818300ee02bc051806923621b3c33986cd0da219f420e850f24fa02341318277067e30e46148c3f08c218cc374845d08be390a230cf8509f6392213bc67d0ce6107428786cf1e9238c47a78f471b9e13ec8e2874319e5098e33e8673083a143c36786cd1dda389c77b8efd09f61ba467c408da4fa19f409581870ce6060c20e850f030a01dc05780a3015a01a48d8812d04c609dc19f845f08ba14ac0468f1688bf117c2308dd9238a3de2230c6cd0da2321222fcddd238a3dfa22ecf771ee21ba4916408d80d246c403b80a3015e04ac0c3812d030a09dc19f818304c602f493e8095012648341ea852b1f0a18cc046821d1d6909de7a48f471b9e14ac5d54263870e36d48e28e40825b3bdc6e18ef50a564714779412b80ee02b405580691cf204ac8f88e7c825701dc05580a31b7602bc74791c51d1601a48d88e7524fa3a5c31986cf0da23a04095833f07a630e47428461092a306a095c0770156028c6dd80af1d1e47147458069236239d493e8e970c6602b473c80950126483474081b7067e3a440c88e1b017a023410e8e6c811b015c01781c12542098a03bc06901261b3c09580771cba44cc789922a80ef04ac04980692362483402b8077011a060c0c281870e7236c4050874f11021dc43d2880504ee3c4c3678277226611740968ba1017a04e419f8f430c6611bc23680170c82097a096ce49025a3d3a22ec6cf0d9a3bb49338ef71dfa1ba43158d3284ef38e47788f41025b02f419f8138811b01dc095809300d246c490680570d9e1b3436887570326064439c927d04ee04b4899808d08ba1dc4440874f01422fb4653833f187e30e4512864b1d2d117609a8137017a0cfc718408d80d204ac0c98739012646c49068057011a11740504277a4fa1d5c0c8819300ee04ac04980692362483402b86cf0d9a1b440a687db04ee1d848998bed194e02f419f8c3f187204e432587731d2e28cc4378151093e117c38d8ddd1efe30648fa92f68ec33db47448def094a05447b14277829a1f6c93e806902561d5c0c98739032201dc13b80932362483402b86cf01421d343a7887f11021cd43b887a5100a1d845c19133174202f409c833f1d023d0c08e8dbd08dd2e867188e3d1db211ba5c1cf41067e2e0a3edd27d00d204ac3ab81930e7206448d8808d17411d5e03491b10eae)) (q (ReplayFast.packedGroup 6 0xc040c18e48811b49f4130876100de1b5c33f86730d9a1b4c36883c9011a3b547878f771d16016c1d280b108de3dc40c883271c7a2c5c1808b8b176a0cfc3258ef3120646f2046c6d30dae09841e4927d0cfe19cc368808d03220c9c38c81b704d6115417e8e711d2e386c18083870fc6118c13642fd84e219fc33983270e321d8403782fd074a02c458b84650c563b9402d91bc85fb19fc33983270da23b0c78f92e5070e1f8c31c826d973a1c64366812f06f233cc0428bbe836f19fc33983270da61b5c1e487610da206dc1368e711cea3a5c70d8301144909b638c806f074a02c458b84651bba0164050875310ba1f743158ee51dfa0c0417e41b78da2378496692e0811b1b4c36b8261079249f4046826d1d8639e46de8f1f1e2e016c21f408d8da61b5c13083c924fa023419f86470c163a5c0db8e908c170e9430546478d9e1b446068c110a5618cc7c2460b8da237846de8f1f1e2e244421f446f80d2367c7458f7700de1b3c36686d126061ba40508c89182e1d34097887f0f0a06bc2c784531edd11862eb8d50870f18ac58b426d8da61b5c13083c924fa1b3c2308387074a09b4772920b1dba14ac490843e870f1b3c3668e971d2214ac67c426d8da61b5c1e483870162016c25586d30dae0f2421f84ab00b601bc13643878162016c3b0806f1f0a4c0c29580a1070e37043a882fb10de1e6c11b820b037e3af2230c0690d9e1b346d78d7f2232369c1d286e91911083602d820c88ab1b5c36891e104d510fe3b0806f0d9e1b3429586e9191228240d381a30aea028494d883285ff01a43688daf1b1235fc319833f0fed09761218f2c811b1b4c36b826107923afc04682fe847719ec33986cd087e1154230412d8ea60282046c05b0da61b5c13083c90ec201bc368846f011a04b419f860b047614ac74883a50162304423280a10e9e22043b887a504ba09cc75a82371e6908ee36986d7079219ac367867b0da20e1c60683a5089208dc12185e31d0a39b411d8e948c1719ac367867b0da23c5c2958387089208dc1218f090bc63a8478d823b8bae30d2096c0750da61b5c1e484b30ec201bc7738e751dee04b40588dc10952028417d875110de1e6c21f823a811b1b5c36a86d1052605ec305833f0c8e1ca42958e91011a3762394c6cf0da2303456b83a504ea36ea323c6cf0da239e46e38f1702a214ac533460b8d9e3b9c6e18e751dee05441d2852b14e911be03486cf0da236246c68d7f22320cfc39444618c0e19521c3c6d70cfe19cc369831f078a1c62182c6d51b62022a17fc6d30daa16bc3678ee71cea3bdc77a83a50a56163c640426180d21b441308e591cbe35ec728807300b60a9c93e92271cd24b1c96c826b0956393c6db8271006a0bfc70b80a908a6398217fc0691af6120c2408e5b08923982130c46104c201a46cf823d1e59098693e82ff060a1b5c36a867f0ce611bc1938261030e0e1c96392d902f6182c21f806f00d21b3c6c38d771b5e35fc6c18d6f00b60c04255803502a2029452c925d08c62942305c6d1070e09ac13892d9258e49f4182806f08862f321c3c2610cfe19cc237832724fa0bfc18287fb087e1fec3688241070e0cfc70386d51dca3924180846d087310e424b43879dfa3afc30585eb1df5098633f867308de0c9c93e8305083a1b440ca826104a24b1c96c826b04e20e1c21f83a780d21b3c3668d871aee36bc88c8da7060238321c3c41d00de19ec3398bcd0482180c1c342618c8e0cfc1d382608c8f3bf475f8e270602384a237d27d060a060c0c8846f087e191a130c6cf0da22e6c5c9863304c1191e03486d70daa36bc88c8da71afe30fc6c492d902f62fb46b7446f8322060c93e82ff060a107436b86d50da61ce43a1846f25b212640bd823d078e37f4323446f80de1b44237833f0e923e147488f79095618cc3ed80b311021d3c48880a08e9314ac61f8c368e8719fc3398e008e731b4c36a85af00d21b3c3668daf2232369c6d18d7f0dd2163c69146478e3211b40978cf28c17061c0378ef51cea3afc713849f0166016c1808c5888df1b4c36a85af0d9e1b343688ef51cea1d2477b858f17b6348c1c08c3288db1b3c3688b9b1726118c5c64305860a11860348c5e860b19cc93e867b0c1619fc1828ed51eee49ac5db927d1eee49ac339867b0c161b5c36a86cf0d9a060c0c88f710dd211b4697833f025e3bcc55a92d902f50c1693e82ff0ce619ec3058def248a01bc36b86d50cfe1b445dc832708c2061c323846f04a24b1c96c826b04de05ec13881bd0e721d0c7698e231ce22e8474d83d5017a054401a80a500320c1403c4743860238e470d8db50be202941c4473980d21d0c39c8ed31b0e17a41208ee08e731d0c39c82411ea51d0e36786d117322f7c0978a568e7301a46cd8d6f1afe17c40a88a5688df19cc33d860b0da21fec519824108de3b4c75f8ee1067e18cc3a146478ce619ec30580690dae1b5436786d11b5e3b947248f6d04820c047c485ed17322f7c96e812f25b205ec52b44618cfe19cc5dc832724fa1b4439c8cbf0c8e0904230826a977319cc93e86d70cfe1b4c0c18191197e08f418f83c71bc61c625dbc3271c7a0c045fd446f860211bc19f8e2694671b446eb8a25867e28923fdc0691b120cfc51946478c8e3bda1c3c6d509320e1c3fd8bb71c0a329a5dbc6cd1772) (q (ReplayFast.packedGroup 6 0x9b60348daa84c31e8c12f4061a58a018212ec06f0176053c09941778e221b920bac1770dc605d212dc36b0521094e14e80b1074a0aca11dc7ad0f4906c62b6856b19520e2a083c8350fbd028636d86e30789024e1e586dd0785023643f876e808f041c796808d0302011a046c1071e46011c0468107036e01cc094867f0ce6062419082530da61b5c1e2871908ca024c8d8822107b202841ec8f011cfa016405883a5240e46f2050c0730312386c715833d074a0c12049c047025219fc3398189020e0c8412986d3011a1b5c1e2871908ca06dc03986d1012608ec3b0825d04c206c4780825b1cfa477c36880b1074a46f40508b8b0ea2095c4378df10ebe0bfa12dc0470daa4a5c22984988363062470d8e2b01624a7a083c0470302011c046810700d2367c1158ed5046e3ac40df8f430ec2062471e80590602082c3cb887f0f5619fc33983271e1e04a412986d70da61b441e48e8b01620e945c582b304ae09c48f74107836208ac12182370302062404980730d9a09847658e811e0a3d34754829b016206fc0c68f49020e0e242f385eb0cbe096a130c6d30dae0f240c480930cfe19cc19381b100e604a412987610e3211942338463067a09b473c8e711cda0c041c293070f3e20d43aa87210142029c97480b904c109b63b08189012609b494b838701620e9405091bd0e9a09c443f91c724b21e140a683a684db09b422a83d7074a49248de43d79b8e3a847738279006a385a1d3c1ab02324a041398df0870f024c7618df51d424b940df91cd05fd0cf60c48e1b1c56387c05883a5237a09c413991c71c4d06c6039812904a6062403486d70cfe19cc3698d951b1a35dc0c0829d00b20f246648d7f03620e948e391b104e20c9c8de84651b810c168d8805d124e38e47898ddc836301cc0c480691b1a33246bb8d7f00b20e941828d73017204640c68da7095202843a6875110fe21bc3c2875f0362042408582fb0abe1c62182c0691b12363436b92971ade0a4c13a863115b10bfe05c811902110236034808d044a089c6c842fd8046106a130c039003102360238181011908ee11d8e2e836f01a46c8408d80d2317c0238129031219fc339832704a61b5c369808d047a0f1c0db92d908a61b5424c826084bb097438c41b7808e062433f8673064e023411e8233036e114c04641b78dae1b4c1e38047031219fc33983271baa3cb433d867f03ae1c640c480930252094c36a807308ca119c2318eeb1c5e08ec0db8499092e4a5c0208ec7038a46fc3cf88350eaa1c841ff8027016e006417e8de7007239b217ed2951e61098638c8f2d04bb118c71781b704770c0476341b784ba2e8a049c05900b6388a046c12904a6062403486cf0d9a361c6cf8d7f1aee016c1538073060249f46d784ab0c6636248e392c725b209c46c18d6f014a00d470b8463031a2f943748da6808f01a404680471af608ac72b4047811a01a40498047011a46c436b81b704760984115822105223cb40c3833f0d9e1b447808f350a562b5c1398ea484c3011c04691b124fa01a46d78187074d08ee04691b100d236241158eea836f02341138069044a3642023c047011a01a4049cd9504563c8a023c6d30dae024c1e4808d23621b440238f0f1d163bcc1d2833f1825011e04680930da61b5c1e481b708a649f404680930da61b5c1e481b723620f6417e833f008e08ac110829104c20c1417f823a860b127c2558f7e85ff1b5421c808a847702348d880930da61b5c1e4927d05fa0cfc36a86cf0da2126411d890d1222118c483423b8dae02348d880930da60f240db822124fa0bf41ec920d0475098636b8291008e48346f78261060a08ea17ecee71dfa39d41d2862b194908ee11d826d1cf2029c6dd426d816202946e3426180ba3ca211dc0a10e9a21fc3a0823b1cf23a846e38151006a09e403c423ba49248ba023c6d50d9e1b44021804124aa011c941849b14ce29ac2318a60836f46c40348d8d24fa0bfa049c08d00d206dc0468069012649f4046822700d236bc03491b11b120cfc319833c836f089c6ca4093844e367a046c1b7030e023472f807304c2396473180931cd21ba411d8e5700d235ec335867b0d9a08dc13684491c9e399c2ef8e5b0bae356a11dce690dd2397c0348d7b04a61b543668d3308c636c46684093812601a411d8d7a8127398c1eb8e591ca2016c3b08e5500d235ec3668e61016a395c11b8e4f037e024a136c069048635ea0dbc08d1ca2016c72f807304c239643b08e551c9a02c493e8e69095602843a6887f0f564c5a046c08d1e8649f40db8f2300d2090c6ca41b784b63b2c33d86730c063d343159276811b02340c381b684bb1b342368379177d06de93e8069036e367c7bb8f710dd209747bb8ed50cf619cc366826c836f06dc046927d00d20e1c17e8da7087e090c79a443f9dba19ec33986cd0c063e0c2f5921b15f20de46b042fd8cfe19cc17e43a780d2362488c8c3f1b4d0e1e33f86731f0a0bf6295871903060c9a0dbd27d04c201a436b867b0ce61b3436983c5036e367c76a8f771ee21ba4121826d8c063dd42f58d60836f1b4c13086d7078a023493e80690cf619cc0db82fd1b0e3b74121860304d90bf60db867b0ce61b3417e8243065a180c1368f830bd64b0c57c42fd865a060c1d3426d8a56329a0dbc6cf1dca3e14295832d17c6) (ReplayFast.packedGroup 6 0x39063df871b233138f626280e31c73138471ac2e91c631ce440d4e2f8e121122490c4a7124138ae34c8e2a8e571cac4454e239c460c2a715c30b0d86388e398887c9c3f158c2974d8986ce362270dc6e30799385e39384229c271ac42244e0da63628c40844e0b809a022a703d19d05020bb2702c1d303aa1a1a700c55f1bfb209c41d85929beb016c0df85449be302f45c14def88ea11e42a680fe9bcf01246f1c285011537861418c00986713546194883974643f2187c88308450c1e1838663061d3776015848100f5376629584689baf013c07e4dd58bfe086a6e3c70b0dc91d1e3ba874700f5370605e81329b7b146c19c4dbba57e01e26dbc0b9017a3eea6dac5470e6d2e0e02c8b829b631c1c22a4daf8d6e1a1a11dc299056608ec95a425f85320704139825e9b5712bc2f484249b4f0b441b682f49b471eec3f34d9f870246aa6cdc55b010a05fa6c6c4c31b1936562b382cf1b23164c392888c9b1b0b3c27088171115362615d83cc9b0f07bc1794d838e1a1b926bfc5510dc903fe26a843e81f703fc00d80fa9af710342ee4d778986057c8b584e09ae7021414b4d6f8ac6164a699c56d0a6934be261881509bd348e267838699f30de41a24cf383fa0bda664c415070d32fe35c850e99531ae41904ca78ace164a644c2c106fa0c2a640c415074d317e3e887bb0f9531662ae843e988f06e41e34c3f86e60d5261bc54f186530d641d85909867050c21f4c19857e0ba2606c5630a61300e037807314ae13145fcd18510512fb641d883d102a21d427086610d852f960d38598979b2f341744bdf81e20e1a5edc5c30b82009a5e6c6630d852efe26783d697731a2c3724bb786c21b925d1ca4307552e8607982f697371c645ccc0e502bd2e4e1b983aa971b478c3bc4b1785860d1a57cc2bb07892b66037806d15af06840ae4ab5a57229d64148a6190ea1b0a52bc4c50a65294602d87ff249a2bec928800f041928ce3718496944b15341ec45e38be61c4c2f14a09809a0222493c33f071524861ea8911884a24366e78064920f48143a049038062234e0568064910f00c421288839b9e018a440c041011121fe18081088b4b13542a4857907ad0a361dd920902da0124146828b037620dc34685a490ef05bc37245fb805e01921e0c0230192032c21985fb0bfa1a1a1ddc3bb077a48240b680490516022441b85570d1a0f02437c5590dc90f9e219845887cb0f9c1f28686900f01c4151880690db0db4179486b91a608321e0c3c107761b92434c4c50a59218e285811690c319d41c2481f903e083a42fc2d105e521761d882bc90af1ac4383857f08912146015848900c6213e95f807a909b0aec92c4847814600ac03148418aae1b9241fc33f026520de07c80ff01920bca41ac3d1084520ce0d6807b24d21e1a416c20d002e109240fd24b0851206691f81ac90231be432e4803969245c41a047fb891201ea147c28f0dc91fde27d810e84c71d3c13147f58042080a37dc10b25c604d2329c6fb0ca50f6e1ed84328fe30cec09941cf839e080a3f6c06511a6150a3f5d23500c91f8e347868906711f8640084248fbf17b43eec3d108491f6e35884548faf008406682f504051f1e20691510bb91f0691a92708f5b053492c426180e209cc0e0826088bf117c03243e187c20f7c34347a580c628c42a047a38e0e1ac42bf84548f3f1c942c84795814e00d413d8794864b04742a0431d863a19e4192479b84221e5e925842484c30a64130479580da48823c9c06d1c2d0e2602d83888f1f016c62c472380ba1c8a3c5c07125751e0e05784b48f03128c95642558aba09523bdc29d262d1d5e153875681cf02ec07347718ab644ea3b7c559227109de25082768edb1b4489e406580ae0192033c05700cd018e02b8062826701bc099420b80b6082a03ec06d00f901fe036807e84bf01c412f413580de04d209cc06f0271109e02e8426884b0174212407980da01e2235c07308d5108e02e842288570174215442980ba10a209bc06f026d083e02d820e8427016c109421180b60842087c059021d042e02c810a821b0164086446980e611a203dc06d00f51da643b881e8ec321dc3e3475f90ee1da23aac8830ef5177e43785de8ea721bc426475190de1e523a7c87f1805151643f85448e9b21fc40141c78fda071a3a4c7ed0fd51d0e3f687d68e731fb43e0472d8fda1e0a394c7ed0ed91c96420883e8e432104416471b9082206238cc8410f0100fe430803e8e2f218442b471390c2211a2f0c8870bc11c0e3f088508e031f8441b46ff8fc2204237ec7e10fe91bee41a885e8dab20d442746cb90ba20ca333c85d0f15151e44085468c8f22043f8462b91021e4a305c86d0ccd179643586668bc721a433345e190c6199a0e3c78f038d00fe396803e80331c9400c45df8e3600622a3c71700311516389801880c302ac02b80608a87016c6234541817a042602c810889e31a248a244ab809e44da237c68b0bbd0bde34782f688db1b3438144678d9a1c02232c6cd0df90d56368835488ab1b3437d44498d9a1bfa21fc6cf0a8510e6367854487b31b3c2a343d78d9e15021e5c68b0bc90f0e34585e0874f1a2c2f143878d1a13c217ac68f05e90be634782f885e71a3c17943858d121b2a1adc6d106b50d5e368835686a71b441a9433d8d1e448a182c0691b4d)))) (q (q (ReplayFast.packedGroup 6 0x4a458b52978046007c07e52958c6e34a2949c6371ab54a3e16082eaa51b10347a34dc78d12371a945d2cb0d854a160719272a5071a7c1be86eca50304ec0bd4f4f858629d62dc86951e9d0fae1f583dd0bb907560ea81cb08dd137e3498a7509bd49fe2068e62833f067c13152798d86464e439919d102a464a93bc66509c138c671884e0a2d343cc8b49198a4eb1d64362526b90ea1b12933c12924353dde30b8f76a4430aec91052658c6e2dda931c55f1ddd49861268283049541460829050a4bb19146a2525b8c8a33a292ac0e501c6263a929c64516f939f6304887289bf131473e44d7898a295c8b484de8227135c0898cbea49f0394071897aa49702d41315239898648e2924c63718dd491631b8c8aa487037493952418cd21b928d6c4c32359360e3448d82a28f451c3625171962e45c45a4523f8b72191431a523d85760a5a91dc10109fd48e607291aca46f186c23752338c6e35628d6c697235948c631b8d069ea73d4c87e522d83fe0e9a915c7bb22dd260e07180e5130548a61bc91f6a44f07cc1e5522583e611ba911c2bb012548860f98296a43f066c4ec521b8342056a90cc61f0c09485e0d38974a42347fc55b520f8c4a0f2a906d2011949482e3538448a40f068465552038c6e26a2900c637193547fe31b8aaaa3fb18dc69f51f58c6e33928c9d19309c147ce43a877ca3e32ddc31b8b7e9b3f1a7c6cf47d7818a1f5a419c0a51065372e0578dcaa3df02d415b49278546249a8b6c69722d93de601a8f78838b016c0e247fb81521fea699c4c71a65214605488508f170a8c3c551d781661e0212ac10104a91dee058877a81cf047c0735139893e44e27a3c55b1e8d397e1be91809867153c61942ff80b20bfa3b6c35d0ed9394e03780731cbe01c48eb8e52a3d71b3c368814b004611e40c58046a37f0b4c8df51e18096080a8efc5f10e45476e0a1843f0d0a0d628e9c06f00e22c5a8e8d15b05d1473e33c8352a39b0aec1e451cb8c4e3a128e1c1b91d11470616c831ea37f0d7c1a951bb8d06181a8dbc2e70cca137a3d3c11d0f4d46d65188062a3670b4c1af8354884f0f4421351b184e6094a391c9110e4546ae1ba81a1203146162c180fea1bb1c1c2244633a1ba43a431990b2999733146a9863d1995331631c8637198945b626185009ac71a8434b869d1ac5458e50c89e707e227ca8a2c4cf087d44f62e38026a2771a4c8d986eaa2730f4c23e8468a26f00f42eb83f8a2630a7405a928ca25b01bc05e871e9da717c476947518e8a1d440f051298aae0e1a891c66f0cd2143a890c1650111446e26284de8e671ccc3754833806620ca88cc0b11705436e3458e8aa053439c86d863321613e0e27d810a903b1a5c40e84fc9eff02ac7bf45a38b463e0a0e2c071038a151a419c15510653e4e2ee8f858d020e1a7c1c5a70dc93dfe08e881900c53de613d807c9eef16fc2ee47658ae61c043b24f75902a138a7b8c1bf04153dbe40d873905d93db60d085989ecb07141c44f63815600ac3d24f5f84f648ba7aec14305b20d527abd2a30f953d4e439919d22dd3d3e35f85e110e13d362df846e8f4f0a9c3d34609a33a0bb2302c6090cea1812664c4cd0aae33227a4c6930dd53d1e042849c9dd706fc7754f4386f2468a7a0c3d508d1396672c86c49e7f04642c94911802e001448844f18d4e13c2780c3631e013cf601880631e5b0fe432387369e531cd48ee84229ce31ab41978e70910f0f444434f23a63a0ad278fc373064d3c6e32383f69e2f04647c94f139e26047408f900e9e27405c08d902e9e1f084c8e5810e9e1b3ed4826811b20511e7e3cf888c9e130df48c083a91e0b1d244474d9b86de366a780c54f028605e277ed19d05d13bee1ae83c89deb153c3724ef18d4e189c2784839a2c220e2777c4c31dda458c8aa4eed81c646626e5c73b0ffa372c2114eeb85360e22391c72304193b9e8bd83aa9dcb1a0434281d69dbb09bc1348ed985b23b561b083549da70aa41064ecf89223b2e1ee84729d871acc2324ebf86c6443a75ec0bd021d3ad61f586869d6314f489a4eaf80a213bc20d4ea983a209a237dc0bd029e046437d4a41834e215e5d186c48aff1a6452088570afe3aa41cf8b9c9d5329041ce88569d4b2ffc5f1c639177515fe52088570d3215fc1cf8bfe8f9b332c3208b128aff15fc520885706e61a64331863b1d4a2f8c56886391776154c1cb818b030a2ec44e187cd14b602141b7817a8f9b04bc0cc87cd06853a96520839f10ad3a8631c8cb49d3b18e44f34e9b8c722a0a2bfca4110ae15fc2a4818b01fd3a5e00f84749d2b0fac23a4a418d2e1a645ea839f0d221c1c2c0c581089126a64d48a41130a038c5444a4181b603944f649a99352290406e8b58937f26fc30789bc9d2314bc412c82502b93a3e368835d0dc93a2e38791289c7319843318e389d1315542d74e2f8d660e547174e85866e39c2731c5bf1cc53a0616b80ed05ed39f62b1852c9cf30dbc04282928807100c209802685fb006c17e4e7586fa0eaa738c70d070939b60f782f890d721ac0324e69a166400413a90bc9ccf03748cc4e638c321772730c36505e539762f2871b09bd396e2ad84989cb321cc8ce87ca9caf038c72ad2a305d1394616080db05d1393e8ff82e89c9b0e048834e4990e646745a44e47898a1382721c6a522d9) (q (ReplayFast.packedGroup 6 0x4fde0c8831ca7eb1d8444553f38d5a4fb29f8c5551b8d4fbe06480cb0d0d1da60948768a30f038c8c353ed85ba0c7a9f5c18702f14fa62ad849aa2e745cc37553e789b610fa689c6951a25473e590838116650d36094834d0a6215748e753e589b211d29f1cbaf13b6041463d53e18d261a5c68c53df8d261a646034b7d8c1e2df29eec21506453c7e34e8f1ea2a715b48a953dba78e0bca9ecc37d0751454e2639152986715e461953d7963207745c253d58d3a208437553d39e0a1bb2402c80510154d0e2639342a6930d8c1ce9348a7a30d8c2aa86d11b8d4f3e2258248a70b1ad4343913d8b8a44f22e3c5c727093c7e8b09101098e15b427f86ef02023c7a61fc56d187d4f362028386a7971a740828e5f1043208427f4c3f90e621c44139101187e14ba956c2cf255a222a9e4c58518654f1e0f281f5004d4f1635b82190b8a10b430353c38c7632626aacb0f0c7635529e0c0d523314efe95384b4962718fc31b8b128e831d343a04b158c7e18dc58a53bd816a0a7c91753158d324c529ddd16110e14d0e35281052685179635282c10bc94d0e9a1852e960b2c1469e53b9825a1b2c2b9525da4ba352a9dbc2c101c60ba29dac12902f136466c886ee8feb013c3fa4dfd9bfa43ca9bbd37726834d0431d8637161933d62b1856719e94ece72f917325d14ec634e869f16494ebe8bf8da39b460ba29d6d19d0ecd3bc619a8ef0a757007401080fca6874d0c27f53a99d6a11e29d3c0d509cd4e962af85928ed3131c2af8769257138d60718e34a74705e40bd93a1809203f29cfc2c11c794bc60829199034e4bc2882d1050d852ad634b8ab488d73214235539d819e045a9cdd34321e54e660fb83c2a72f03bc10082f6a72b113412553938aba4e461b9920aa2ab131c2af9154a71f087c303538da4fe1f329c5c6231d094e2620983c2a5f3038c97c42af85620abc096535582524d529c3c0e31c8d4e1610b8606a70714bc9c0c55d08914dfe0d383aca5b31ac49b351498a5a4b642994ac3a2921b0a55fcabf15854df6045817c9b5f1a2c2df8daea6ef4ddc3e644df88c6137a70fc4c51c3d4dee0fc83caa6f333ac31d8af6a6ef0d8c09d93770c4a35ea9bbc6830b860d629bac2df06a53bbe2b38eeea6e7170c0f383a6a5b304a496c537186c60d549b7c18502f14db616f8354a5b3157496c42df85be0b84013536b8d321a5c5d352d9a5b24d9a9b4c4790935457e0fc83c287230e448af53678e120e4422453658c4a17729b1c3dd08e94d866b3863b163530d6330853295df157c61a90f28f9b1f3431c863b15dd2c0e698863b16054b9e6b2863b16312d4e9738b52a6bf18ec5685195898219948ca535d8ada3d229adc56722754d662078e62a32b46541c353578c762c1a9aac19702f14d4e16c839b06a94d4616c839b06a54d3635e934ca69f1f941d6534d956e4b946b2534ba4b211629a4c13b06a94d1e06d82eca68b159c8d4476990521da48aa53438ed220a2976c70525d94d066a9863f1625467e8cf82eca67f18342ee533d8336056a571c63f15c54cee8f9815aa563158c95853398d6e171c3434d018ada158c680435984d20d6299bc2c11ca94cd606a92bca667496424e53318ada33ea997d17d0d85474616080db23a2057a996c5c303ce11ba994c6b50d0d4c9e35b8219064d32e631c8cb8a64b152c26780532347013c1c34c3fa34604a461f5323a2922812990c2d906b54bd615692f4a63f0fc426b52c3a5861afa98cc0e309c13afe3688ebea62b0b04432919a99870864661531381c649e2988c0dd13614c3e334866d0c014c3627d8fd2a61338d427353078daa1ffa982c5670dd54c0e356832f063d49de31b9276a6030b0435185e095e72bcc980863f19c54c0631d8af395e618dc57a52ffa5d209f41d452fd8d6e0c8a718c4c31c6245ba970c6b725c128d631b8a348eb31d6487e4a358c7e28d293bc63b15c10bae3dd881724ee0baa97dc07502c14be671a8eeca5ef04a40ad4b058c762c1297ac19707594bce08292f190361ca409052ef834206644d34a8b86620e12540ca810c722a2a976c6a708a94bae025808ea5d30b0417351db8a9e0d8c8ed4eb587d23ad2973c6390c762bc2576c35d1b052afe31d8639157d2bae5758aec999b0d7416c838d06a9330e35b91c095db330c31f863d15d9330e585864119852d4e58a864119992bae31c86370c762baa561cac30c822d4a972c0e524f132ce31c863719654b8e1568290a5c3086430352799c7249e296fc6371655319e31c863718cd4b7633a85dc97db2fb42cc52db89b6052421f52d98cf21db296bc39b25ab1acc22451878ace461a5bac6b50c012d465a88b750c7a2d4a968c3e308e92d4631c863716a14b3e0f98290a39f473c224475985821d62966cb99171b2e348e952cb81ca300a964c3e908f14b1e4b4863712bd35de0728d76976f1b445db52c58d9a1ac434352c390e6209c87952c18f960ba41608b96a57f06840cc8a0aa47b0d9c91e52bd9cfa1b0a95dc0eb004d467e8cf86c4a43f487c53b52b583422622958c56719e12f7e0cc929e882f155c20b8bdea55f1f44956c69314c14aae196831ca5530d9c6c152a5818e03da919d2331ac94a861ba8882a4171c14905529f86fa220a94dc55708164a6a94ec287050a091294dc0f7070d30d64138c34962f) (ReplayFast.packedGroup 6 0x6341eb414986c2052413293748b4f10142d394128293009c0a4936ca45b106491655198b8607ac64047db8b061f6a9e9c37927a65052a8bc28524b153ee344868d0d1e2e14a7d8cec936f267c4db80e512ed54565be8b76aa2702bc0568f10aa2302d4159550f85360832a86c2391b1d542e6e78066aa13124420d4495892a2822a83c21b04895416057931a97471a645d155038d121a346764a8f951e038c523550185224d02a7fc68b0d1a53f6672860f19d153ee0718a26a9f31adc19343eb87d611d2971c37521ee0ea412892e290df1a341b7886e90070b0c40154f78e120d9c1ca8af8a9eb1b742244b75885e187c5ba408f8092009c075808e95171ab454554f38d6216242245427831a509a162c2c505d153c614c812c8f2b0e9414e8794a9df009400e836326e94c7698e8deaa8c31a343679460a297158c7a448218d2e157c8a546ef8d3a208437754ed89861a741678567104153ae020808a8957013c25580f702920d52a74c0c7019610faa73c559070d217e195885ea9cb1b8436f817887db11c41f654018cee5002a71c29b0bda00423cdc5ed054e1e6a833c07100de419a8efc4af23bd3cb601883d309063cb4a70c0a300c92cb687b83751659537e1968219048d53763848f05872e1122280c6650a0139d67828e748ea300d413d87511ef11ec60d786670f61536e01080f6a9b302f408554d7a7de03daa6ac0bd0269534e1b4817aa9a3381413354cf8a7a3b2aa66c5271d95018608e8060a99709d414c82b2a63b4c7415954c987aa129c21254c7858e0d0aa62c07100de3f7211dc1c104e608eaa61c6fd0e9553062df861708dd52fe0c18178a25f010c8974a51808603f21c4c3e30865004652884250022005c1c44c958ace25fe64a81a7034225fa64ac9d5033629ca4c7c98f192a27840cd8a7e931f263c55281991425263e0d381a1131d20c641883d926c60f0aa5ec4b1094a164291bc5bf246d52ee02c805b061952e62a4857b087d52de0628116a96b038c77e54b38a964612a58c0ad1e460192a57c4c3262a173c3ac54ad893e12daa55c0530405218619a81f729560bcc36e886108dd52ae341846ea9530d7c17b54a781ba139a218c5c50862181aa52c0f31b4d20c63408e9507b115ce2b9813523ce20c2a51c557093952862b8812ca93f0e4c049519786ca527a194c329232d527e194885ea37b02d425191bca93b123c25f53918aba4e441d5549b8a564172a4cc5f10bd64352395c69f0e564602a4bc36306aa19c475f487782e221da3aec0570eb91ed605a82b5096e1bfc3da5495805a02ec0a780ab026a50cc031549388fa44daa48c4a707aa108a8a2c54b22894e069c08592a91f0da4346886ea91b102c705548b86e64e028bed17d21fd522634b8f56a90f1a7439582cea90b1a141aa54839e0a5052a40c4f30a4917ce1ba9472841308242f9547f86c60d523cbc4af037e1e5aa3ec373110951ee35e8524a8f304bc95c547781ca45baa3ac2c1289151ce16183428fc31f8400c547182524a42a37c54f1b0551b63e78340a8d70394273546982320eaa7d0c11b02323e82a33c6830cea0c8aa32c2c30bc1518e2258386a8c3152c3724db59b6a0192a2fc089052d5176346868709d20bda910c3672441372e2508dcaa3df0a7c8f753e982322e029f3c08527d14f1630f93c4a72f0db49cb51c38e1e470a7bcc0a71ef13c5e2a48f16a69f153c9f3521580b248523cbc5f10f2e3b4a187c11d1b9644948e4801500060c3a703c27f1c0e4d3a71aceed058638d26c3c36b1b0d516e32c8466a8b317749968402a8af03943e5545586d61b928cdc6972335514e8f38dc0a8a3469ca27d15b0f952e8e5d186c0a89b1c1c36686e4a8970b0ca24c0db1ca935fe38386cd1afd511e26280dd09c245ac8d34da39b4650528afc2dd05b616fc9e2840322be315aa22cd650c72333aa21c26f05295106190821f064d50fe20a85dca87b170420485dca87708941935439863a087423794378d0619d41905435842a075aa19d1e70e6d26ce1bc89b2a8631adc3034ca38832328aa17c185031605eaa16c5c303d611baa0bc0cb02f907560ea826e9f1f05fc0bd80c71bad340602880fc99ef340467b8d209ac7505c657413f804e04fc9b64d139ac6344a6b4c2011ad13c5e2bc80fe9e273c4c7ce8f171f1d50ae13983a8a85310242688386a84f064c1aa542586fa0de4564542386f20d0aa10c37516614f9e0a093e6a83f03548cf47fb806e1feaa0ec3dd004d2e0605c810a958f2e04563541b804a062c03bc077008d5066191818f063d44563e788650a520d0a6b4c36d22292c766b48b1c99131a7c6444df189f637c2a0bcc6506ea3022a0ac3790755504e2388496a823153c26d814108ea0f62a07c13d087d388e3498e232321445688a9105281d4fee35b8c570d0d30569fd8c14a81f03a417a540d805a018aa05c323019e1a1a5c0cb3d04ae2e026b4cd6904ae3192a04c46f0d0617042e182f7280f03a4013510585aa0b5c0134ca386da1024a034c5785b60b7401346f18d264412375c6eb0de21a6c62b837919451cce3498732a80f03cca024c15982a0e045d94cf78ace33daa02ce8105ee0b540135403a1c61ba485f4e5b810a396aa00c685063d4ffe1bc837d172127461ba89d0a7fb157c50153fb86fa0de45cf53f98326))) (q (ReplayFast.packedGroup 6 0x3ef425080b3061e1e6a3d2c1d11fa21d5c7de84a101660c3c7c5810b0f4a3f023d3c1d11fa21d5c7de84a101660c3c7c5810b1f820a9c78787a58bda4c323abc1d11fa212840858fc1002606040c381851f163eec7e98fc9015e13ec3ab479b98a23e2a0e8c1d108a63e2a0e8c1d108a23f520e8c10b1f8207443d280ab1f7a060c7dc81871fa606147e49317060217b427d879b002e207a3d2c1d102163f0421d8fcd0bda00441538fc90f1e2c0451892708f1f06140c78fbd023a3ee22b5c2a910d50ace702826e83a3025c09581d11fa504ae0858fc10322064c0c38fb91f921e9c7de410b82163ef457d8181030e06147c58fbb1fa63f240378fc7044a087c7e28fbf015a0a74017878f0255074625693168217042ca8f412b9fa210ec7e684ad0eb9042e085811d1f723f1c18b821f1f7e00bc0c48fbb00de08947e2818f1f920a740c88fd303a23f5c05582a523623f0c87a91090bce04ac7e642a58fd61eba085d53f021602c405682119f7a2bec7c5410b9f8e08ac10f8f8b1f7e2b4c39e87b302163f241088fb903063ef48d882531f8609c475442119f8e08ac0858fc9053a3e2c569873d0f6608447e9923500ae1e9410f8fbf15e2023490282a5263a3f5c7de81810ad636dc1598f8304e63f348848fc282172bc490287a5031e062c5808fb91b6e3f34152810b1fae3d946ea456b830606040c287ff1f723eec6db8fc906f60dd4085806f027215ac9284b01831e062c0c98fb91b6e3e0c7e94af18e6a547c569d53f015a49c23d2cad31f7e1e94a9f47ff830606047dc85411f751e963ff8f8b005e0bec05680630e6a48145808fc7062e3ee43d2931d15e23eea580c185031e062c7de95491f711e76057878f89461d72108c193030e4c747de41d1960207447ea82111f7a060c0c08187030a3ee47dd8fd31f920a947e38fc1047e55143c74211960207447ea8fc7042208b47e04211960207447ea811d1f7211047e680ab00ae063c7e482ab03123eec0379251249a08442258c9d084908462f882108f1f1d5c27d821188823f320e8c1d11f820aa42f58df11f7204747de8181030e06147dd8db71fa63f24037830104221e3c3ce80af224a3f443fb931788763f326f8c2a903063ef4055886a83a3015c02f82a503a237c47dc8fc90312060c7dd8fbd00de02ac3a78fc70f564c5a580c4af094a55047e642a5960206147de82a5023a547e3ff8f8a96031ffc7c58b0100de3eec0c08fbd023a4c72580cf8b1f920aac580811d1f8e3ef4112821f030e3f147df8fd3015a00bc258875c96033e2c7e482ab263a3ef40c081871f763f4c2588b01005e3efc10e951f2a8b02b47e24b01830e3f4c25882ab00b22c04056953faa7e3f12152c7ff03263f4c258818b1f7601bc7c580ab054a0a7c0e89544a63b54fc98e5549864a3eea98ecfc51f163f241d2829d01562b4c7df931d04e209cc7548fc2aa7f08947e35317844a4c5c7e2551f80de54fc9954df1830a063c0c581931f7a3ee47dd8fd30156047403782a59be255247e641d19f16025415282ab053e3f0c7e48fc503a206140c7818b03263ef47dc8fbb1b6e3f4c08e821d1f7e00bc03187a50e6a1cf417d92050daa086c7c185e71f9a10dca8f8610aa9301bc9958031086e3f2aaa3c0af0eb93d96aa385ff1ec9551e279802508663d967b28fccaa7f00bca9f55459faa08a47e24afb80261ffe1158fc68027004c121c4431f99004e00981831f71083e05a94ac80273f041218fd50bda11347e583d1030e3f4c25684250ffe2bec3fe912500260c040c28fc88027083c00987f6a9270f4ca494f0f80b20c0478792510e3a495c00982129e1f00340078f0eaa87179c21451a189464682aa0c43b1fa154fe7e3821f1f7d54ce14e874ea84b01c41519250a61b090c7ea5307805e31d27b2c1932619358e009820a993b0f447e54c75815e01925d6cbad0849314611e8fc6981f02d425c4bf78bda08325d6d3070c212bc60c08fbc95d301c47b24adb8552477a56ac53d226521ae2f595330002003c4354ad3843e3f1a121c2431f8d2b0662f94728f63094c1d287b094fb2fdc64e837518a127864f08bad0702303a4f0c37d06f22e5a4e8c9d115962b541c08ae893a35094569837515b527164d989d113c126ce4d989c4945f30546b14a2ba1fa2fda4fbcc7514fa03945a649978c7a2bc24c8cc7f13ed25ce4b98991145e038c515499181b603745604973932e25cc0728990a81f153ca07553d8ab6125aa9dc9890c6e2612086c11d021954e61e88daaaa6f3e1c7b385f11dbd54d6029841aaa130134345868d07ba5422a56c47d295954ce1548ba89da33b442f585ed1ed53b4677185e91da14a9e95384b6a6230a8c1315255828e46ca4dac015084526ce4d989b498ff49549888a4897f313145fc852c972b0de41be8b9497972f2c613837518ed30c66188bd906ea31fa8b9d17305d93d8e08e8f62aa6306848d35329899a4ca2a97c219049954b60fb9236a2cb43f48b290f6aa57076491b55298aaa513273ace751cbd549e205849aaa4b00ac6e794e08c0319e43418600aa47046c8124da38586368aa90c22b0c0d46ee33c91baaa3f3efc2eb8fcaaa3b1adca8e4af986ce2be2a8ec2190c0e1a0c18f435786ba0d5aa8dc62715154dd6012802305c53e162ab84151f0a3202512c4d9144a) (q (ReplayFast.packedGroup 6 0xb0c07293af143131660948c58a96713542c194b30d622efc0c492d10a1d55ae1bc9472856719e433882b2aad319e4159c67f0d0a0aca0a5ce55167d0346068814a89fb131c2b684fc97b31a643498bd8a52b4a546984d3999ee34e2a81c1a72ac50d6e153835aa60b1a7498253298d1a4ca2512c4711449532e05394ca9e83129c7a054ff894220d2416c36b10594f362ab93cca98b0cb4a7b5413a9fe540aa04c02b29c110c635a84309a271af46894bbf8a962efa7e5c16d1f95218603694c4869b188c430434b86960d327a4c36d28111bae7a486ea827f0d8c09f540b85ba502a9dec4a5277944b602c912ca2a71a748a94921815a24823ebc01b0fad4ce62a694129a271a4c689439186ba0e42964c2db267114fe29f92c88ecb1d945c0518f86ba4db289cc04f231d2016254847d0b1e44e440287829ac7487492b8d6310fd3d7e1b1836f04cd0ee60538f5e875f0ebc1dc86e4aacf03c4075913caacb154c25e840d092d3e7e08d907b047a3e7a95ad2b50336069c53c52b5a56a276a8a3d1472351558ea0a956194864642a9ec5910a5a12cc22d953caabf0dd4aab52bb882a50f42ee86810b86539c20b92ba8edb1a1433b93670a761db2aaec32d2121556e0828f64a1231c248485559820a556291dc4c1247630faaacc381058e521aaabc2c71c853f0e3128fc2aaab154ca2655538d664d4c16c839b0eb54ed62628e470a5e03549da55518c4a489aaa7c1f32a9b189485652ab84324aaaaa5cf8f052d5526345910aaa8b154c5db51ad81ba46b2aa0c19921fe290ca0a52cf86ce0aec96746178c2e39c2a9fc0e502b5547e6af86451ac92b8e31b8ae294ff31dc0728a7ea9871acc1cf831ea9530334171526f80e249baa4ac32b01f53bd63678ef4a8db08141568246a8b3066c0828fc8a8ab188c7385423a0e640ec08e8fa4a1234244224517ba2f60c22a0ec2c710c94eb625084b6a71300dc1fb94c300f54dee02c805702494c763958889111e46743e787490f96505437d9422a62f39248c8530d8c5a51b2393c05d0e4d4c0e40f8602a4330de4167430f89420c3a37cc6f90cb5485608f9494a36b036c0718a708b93388c2e49159003a03da8cdc5b30d42182a884c625222d42b620683caa1231c240c383c6a11b007401080f89ff303bc074913c9feb0bc46eb4feb8e1e3a3a215c4ad09f610aa7ebc6af089108ee05883a5067e08ea6ecc4a91bb13ca663a84a11e513f560bd804902f13f4e027804b02f93f462ee85c126d13f3e5ed81fd074d3f361b581fd28093f2e02480889f93036c09093ad22dd2e9e9ff8ba6981330546044d4d99ee35322bec57d281d1c9ea9c84af0e4d1d1e01b80a502a21d1c09a4fc797b60f0a787c0ef1e1d3f1607787a097470dd40cc8ba29f8751649968bdb08064dea7e0c5bf0c324e227dfc6db09393ef60cc88569f770dbc0bc4fb9843248627b2c6c502421dac43d4ecb9d963d927c5d0c321660cfc8374f658d2634da679c36b19e5217e1b581ef10bd3c3e0fd87a09d9715fc68f4e238046007c07b4dfd81ba038c51f4df19be203740718a449be32a3406d8b5c9bd7157c6fe47a78f4e3fe47f582731fe9375655c80db170936de25e911c993b412c813811b1f6531462af8d18988f347c67a8d36987f19dc3428320981f08a40494ba98e1e0da46234ae98e1a39c4981822907890a861508ae897431a3ca2a4b0185b2271257dc4c7187d2bc61b68ba0938b0d8c4e24ad387020b1c0828e22938b509c61b49b38b6a4c52435c2c1296a466a416c1fb01ea0bda40fc6830cea0c7a3ffc1f3246d1fae251874e8eaf02c43ab47df936627141be8381138d1e560aa87948fbb0da41e447a78f4e42b413c90908f4f09ec13a908c8f4b123c74b808a86530d94194404d809a50723d0c2d329511e6e0848a311bd51e3e0188c748eaf0a7c9284723853612842f68c0f101a493492b882c8ad712843ee44298e7649c2105c8d3000a082a1adc3010415090e09c852708f1084623c84750a9a10fa0e8c26f1daa09a2095ced51d520d6a085c4a505564942009c7a123d2200439a8425000e019a000c1d11fa2084400084a31fa6004c0958f8a800300047c580138852090a000c0131f7a07447e8821102163f042b5806f000200347dd818903163ee47e4811d236a21fa2b5c0131f7a07447e882110ad6042c7e0812b17523f4c1538fc90f1e49c439f86ff23ad004e0e88fd1042215ac0858fc1002606040c28f8b1f763f2403782a71751084605780b3042115ae2148fcd0ad6110c7c5456b8bce10a47e6810b1f8211047ea856b0cb23f5a214c10b1f8210a47dc818f1f920a9c0e88fd103063ef405987571f16128439185f11fae07447e884291f72060c7de80b3094206247dd806f02163f0402d818f1f920a9c3a7880903223f4c2c787571f1612d423d812d0d96179c32e86e70aea149c2958fcf0eba3b2c0188fca8eaf07447e884a108523ee40c48fbb00de042c7e0805b03063ef4059818f1f920a9c928924d0f3510a60e88fd10942042c7e0805b0eae3ef4059842909f63f4c0c9818d1f923eec6db82a7060201bc9289215249a04747c5879b88ae11347ea87df1f9510a60e88fd10eae3ef405984a102163f0402d87a71f92062c7dd806f0f4a1e6c928924d08511e6e0858fc105363f140e88fd10eae) (ReplayFast.packedGroup 6 0x446c2d885b307de4d944c2434182960dbc4c041c381c60dbc3ff953a83532b9c161851702960dbc13881a90ad222f455283790d26558cab991910de215bc98b887310fa1f3c88a87490682070c31492b3053202c4937456986de2b9c0a5851703522d0455d41a9858622e445d8a9b153a0de4ab19573232215a441981a910e621f405d81350f9e1d243ba834129e24aca3c8c5450f2207825a0c5632ae52cf6362887b0e4a1b7442b8b31a916164a58fc72527012b9e289836b06c20dbcabf4a8f8b620e9a542ca5f1666036c4e3488394f62d2c06d89dc8df70dd416390fd110638ac439887d023202e49f487cf0e92487487b94c707521e240388299029e1bec05891190ac206b2521c3ab1486281253fc63916a929760ec8f4c9493313c31b8c5c948f078c0f880269393291c4e489a0948f036c06e8b3494770eac3f287e7233a21d45e649f7a34a391a4d7c55d1c2526364c68a8f01ba036c5af498d93ea263407289ae93bf0df41bc8b1e9377508459f499198ae034a4bacdd5144d241e483807c9157413c81b85d7208d1d961ba94c68b4b0684a0a4579a03a3e8481945098332368a0a5c51b0296144c95a836f06d61d920a5c14b0af20d841b785090a260dac1b3954f23e21694ab6472b950a4b9465b414b8e561354371814b01fe062465f844109aa1b8c07f8189197e10dc913472b89aa1b8c0a5836f01fe062465f851306d61cac0c0844301f63c4cabd4833a55e55aa395c14b06de144c1b583310e551d964f38b551be232d493c8cce8e5747c4ab785a58c6e4d346b245098dc61b74ab8414b8dc61b74ab8851306de0dac1b0836704e2052c39588ab0a120dd41bc8a5d1796039493c851b18111426138836706c20dac1b792b50a26052c45582c30e560e8437185090a4e13cc36e8975032e26ec2c68f170b4a15e428c85af02520ce407d94732966411486090250fa226443b2883310ea025c7fd919113be123c5de49bb92ea0d9c1b7898f12ea22ac395827106ce0d841b5836f0a26052c26a852709e61b8c4dd81a1034e06a44fb9473025210fc2ae931d12ed27de138836706c20dac1b78513029622ac161872b09e625dc4efc7cf0fca1d0c44787d10ec21eec644914325060ba41d48b810552491a4ddc2c30a4e13cc4dd931d0aba03fc09485f30fa21d0c3dd8761111e0ba46449283023212c43b249bb94a606644dd497584e20d9c1b0836b06de144c0a588ab05861cac26a852709e61b8c1d587e50fd246743e7872505d251cc0948f17087e15742c9897501ca2a9498e8a5292eb337c98e8bc291571cac138836706c20dac1b7851302960e844558b3114720de44ba8b29034228e459180fb133e06ec59e497594722c8c28c80fb0672277c4cf48ab8e5609c41b3836106d60dbc289814b06ea22ac4418a3b149206644d848ab8e5609c41b3836106d60dbc289814b074222ac5b08a491712146407d8c7f037646ac5b848ab8e5609c41b3836106d60dbc289814b06ea0e8407d88ab0a3226bc52389f716bd22ae1b5836f0a2603ec395827106ce0d840a58375074206ec45589a716ae28fc0cc8dfd203122ae1b5836f0a2603ec395827106ce0d840a583a10dc6142453f88ab12ea146c4d7497581ba146c5af48ab94fe1a7c1ba88ad115625d40d3941527a640c47cf87e920f21c949de859894ff0dd480c91ab242d1cae138836706c20dac1b7851302960e843958b4f164228f45a0838114fe2d3428c80fb134606ec5a280dd0336406253fc36b06ce1cac5908b4f04e20d841b78513029628ee34f83810dc62214361855d10e603fc3e7947093ef0ce44efc0dd20491cae138836706c20dac1b78513029613543718a3b06ce1cac28d8bb28e5709c41b3836106d60dbc289814b0e56277c28c8caf182a27da4efc6e306d60dbc28980fb06ce0d8428481bb0a36277a395c36b06de144c138836706c2052c29385790e55275e072897a8e571574279836f06ce32b41618381230222243e79291230222343928889233a1cac17491b50df6164c4eb49df87420ce44ef8caf182a52ca531d245191d27de1b3851306de0dac4fb8bb305861b8c07f8129235e531a51dca3b149a4b945d24a3b8d321b0c7ab887310e229fc3e7910107024a4462c918082971b8c284814b182e2e2c34f8b3314be0b044e394490a362b9a0a5c3a10296298c59f8a3b16722cd458f837d034203ec0dd89a1167b037480c4a6381f627246de8a6294d3069c0cc8a6894c706ec1d09017204a263c3ef81a71729052e1d085190672052c58f8b8f173e272493c414b82962cfc51d8b3d17be26820a5c0fb05822724807902506060df40a58c649393272453180e312f1272607280db139155fe6118a6d01ca2cea98ec375058e4c7472f522ba4561df2949d2931acd55f65f9863717fd491e9238762aaf72864abcc637144555d61158326a967409483d811920890a8e15382a321314ad6aba836106d60dbc28a847b296618e45bf8d65156e316c5118d670d26512a550d2b5191e2a840cc8a0caaef283c4ee81a11315481e6a49207157155d628d95752aee18e41b7934da69a33aaabbc6391ac955d631c836b16fd55ce1bc8884aae3160c8c286b103161122ab7caab16ee33949728d588a13142453ec18901fd27864f08a7caadb2aac6268c9b16ee356c6728d3f06f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa424d434f86c604fc013834f282d1e6e8ed8c3704ca292a3c5c18102fd09e6056879a806b00d413c81c100f21ea43c549a181de501a154c2a913412dc61e883f68f2f0f443cb4b618e1e0da492f4b5f81c63d5a58fcb1f05ed2bc60798af10d0a539a5abd1251b952d3608e81191ae12d163468d7e968303cca734b3f8a96348a59ec3631eb92ce68f4873511a52cde2508422966b149c2394b31a45e19041314b1f8d0a0e1a58ac08b02e92c3e0d3917c95cf069c2cb4abb85824be2552c375285643da54ec36f1ae52a6e05580ad25152a1e20a85571f252a1636e8178879b1b6437083cc950302d4059907694e301b40398fe094df0e9485e4a698d2e2f62493d0fb070d1f66493833f0fb2479c09b4a67a3f20a4a525c4db09b2009a524ce9b156d12e625284b892eb188c5454509944e25d46308cab170a14246b54a43989a326c7a18d5a942334fc68385671ab52646124824f04360c5c4c849f7aa463eaa4fac36b1cd9275e92e8d46938f01bc3a749b180de47624d7c1bf17ed269e22b902a934b02b479189029343028c8ef4997a662350a4c3ce490d7d21063468840930343f488192828b0b161407f431b8636086a4bdd0e9293242a24bccdf1131603944d64915894a492a483c4a721b11ee60c384488ebf0e8485f40d181a2153451291048ea3449ca6c472b805a02ac08f80628d73547c6b546639e822eaca4846618656369a2d8c68509a2134c9e38af08adf19e4341860289cb02149b443b98772331c3208b0e877318fc4cb4343962a35520d4c5b11cb9052e359857b21b9002628d836f00122ae428b80090296146c1dc834306c206a462284e501b62842272cd210f961efc38c91a7033228420d4c1a90012146c0a58d34835306a4097851b00120d842728c1d0c723172272c51b00120d84aa78a4883530d0c0d480e507720684004814b0a360d84a9f877d0f76205c7239457187906a61dc80090296146c1a183610a26336461281a90012146c4fa4485a2f60eaa0d4c0db03510ee6004851706ce0ee428d8c928773052c1b380090772146c64343b980120d9c65583670772145463943b984e20d9c1b0836b06de0d0c1dc924f13ed0ee62798a851c8e206c40a87291076271c9cf848510361cb439c924f0f960bb41dc8a5e890b4e1c4eb8e46868f066ca2343438a360dac0048b848353513ca9840098a260d1c0d48009090a1f2c3df87190686052c2b7953109c915be0d4834706de49e454644e5a4f2335a242c14b06ce0dbc1a18347001206a436e851324f21f2c3db91e322ce0b0c6368a71090a04bc35c856e890b1f2c3df871b0586391c7278ba486870d0c28b836719210d0e1a38009058606a40a58343090a04bc3314485868e06a400487cb0f7e1c6c330851702960dbc54d8513150e131427283ef2aa10d0e1a381a900121f2c3db91e322ce0b0c28b836f0dba0d0c3b2956b06e61cac2428a53154a144c35c8449150e15748c1472b868e06a400482c30296198e7658e54890b0d1c0d480090f961edc8f182c306860dccab587bf0e32459c33085170dba057c03a85130cc6121452b8531135e337a331c347035200243e587b723c60b0c1a183732ad6459c28b814b06de1b74289866319621cac26286b12705198e371840d1fa2126c306845b186a1ee2330c34700120b0c0d4851702960dbc1b386dd0cc2322c54f8d1d025e1f2c3db916723c60d0c3b2956b06e62f9c6a186b90892157429784c50a26336a330c6370a2e351a004c3610a2e002462143b9938e066c093812102b605842cc80af005e3af4245890680130d9c1b08c1302960d841b78517068e06a436e800914ce0ee45348978877328ec1b983b91caa0ba434886930f7e2c7c53743b98cc60b043618a4b10f61ae439285931ade15742248a6e80130d1c0d481a10012029e1d6928b0fca198c77e4009834228ec1b983610dba029c00492bd05da1a4434987bf0e4a46342ae844918c500260d08a3b053a175433086c30cc60ba43df87190e4a058456c918d0b32128c24583b900121d42330c87310f61d548ce872502c20b14314c59909161d42053c1a114760a741b082710d8a467c439887b0eaa1c940b0918d0b3200d405384a3091624543c945a588921c942b043478c52145c0a5836b06ce06a41b086dd068e26844d289a7134604bc0d0921b0e5a1c6442187e90b4a0eac4d883730d6211242b0c55d23190d1e314836b06ce145c0a5836f06c21b741a38b3916662cdc53485610fce20f41d591a91ade0dcc2ae8e13167d15861b0836b068e052c59b81a9102e391c2898b34868f145c1b58b6d0c5206a41a3836b02962da21a3c19b025e469c3be87790e5a21d43af916723c6210c361937b024e46a42cc86610cc602bc2b0853306860d1c039847f262122e61e88f28835306a445c836b135922e61b5836f0a2637c2314c36f06d629120d4c513035115bea39834706e622e4314853083530d9c0d4856f06de22f68da89d2917318c463846298aba158c2248c768adf0d9c1b781a901ca46d44bd41a98352144c07280db13e515a61bc8a4283873a8467541a983521ac428b836f0a262b9c0e186dd150e25f40d38341167a46743068b4903b2175454490ad15010d0641d87e5034e2cc48bf41c381c62b9c161836f068213140e189870d2a1b0c439881510ca) (ReplayFast.packedGroup 6 0x504a3d80a7110632bc34b93c511d223ac4d68b4b033643fc8be883d251621ec43e855d0aca2da43928749177e16641d58475016a0a7423d826291071a5c0a682e51602220c587c5d525792c0634b81a121fe4a2c8be887b10fa159439287490b3245dc14e863f0c7a1ed2399cb5d235a26b2301c5d322810506306821902821ccc196860315462c3454c481f89862e92301c369065a1adc10c93c506520b143068b010d1a1564301864324fa1bc41b992ab2802207c0c493fb03663f52580c69314862c345b68cdd141e2d7c6214a4399aa2d9c5008b5f185d1cce0a0873315462a644c58a7b0ace2c3a399c99104321adc8c888712202290c30186430e6632449828c7c8c07086435b860d1f72180c3409567086e539a521d19110f61c945218b4b16da2d9c4d685672315290e8c88873102a290c4ee8c7d1dda31ca521c6b70c1a1ccc32186030d02290c27e8cdc89c7175c2714a439486330c580837319ea2212521ca4313e6540c61147338de21ccc1b983791986310c2b38c2e828305049084c3783b24cd20a0c0a71322050460a82c527c22e1c63186c310e646743ebc5d51691050661b82190d6e3364643920d132247c405387d719fe351c621869721fe16d4161948910e603544328141098e347a3ebc0a72af61f5c61dc6371a291f5e0d3869721fe21cc43d887d233a1c943a493a522fe0dcc3eb81d9257a2d2406a81411875336634693c50d6e352c68c8a29195a43fc0d3887b10fa1c943a493a522fe34dc1b986cf099e05043eb80eb227130de4c882190d6e290c4f98cdd19de33545ae8c7321fe321c439887d184646743a48b4922fe07641b987d6948747c427ed3132af5029e27e8517014d13f668384fd014e286455591ad148503b607680269067196c302432384321adc168832b0646063c39444fd814e13f42bf88331a5230dc5bb86610656529406a927319c930de05388331a5228642bf92851487147467248338d66331a27eca43014e344c6838d51197e356c05388331a5215b487f873310e217a48b084fc9067286487f8873102a20cc5bb86610656529406a919919c920ce87f88712202356c2aa931319ca133c4194a4394862862419c833186e2cf42ae947c948726445bb80a70a3a4c4c67248339936356c6268a4318b220ca663c57b073e4372661c2d9171651fa65fc32d19630e4c5d44c8785b20d8c9a9839b1717062419340a7814e34fa508c39b1679029e65780a693231adc168832b0a070864a0c41418d1a1b3c26792c929ce104420584012822009a053cb77190e286465f8d510d2a2864361887122c221cc40a80a71a0e330c7768c4d19ca3d5c06a814119360da41968b8b1ab628449568cb106e617a491d850329ce046c21b844d1f5d05066a886950d8621cc8ce8cc3189a2d240ec8f5701aa20547768ce510f61c9430681a725164e941568d29099e539c2088401089a092410a802702822642661c2d906c6330c9a9947f1ab60dcc9564cc38252050c55a8d28990f08645bb80a70c1a321c1b4832d17160b146ad8c4d0d2628645af8b0d19ca144c6834c87993628646438cbfa626144c6724c87814e28640d38d0721fe21cc43d887d233a1c943a493a522fe34a41b98b3d189a2d240ec87d6961b1adc2b38733110a190c1b9930295c31a343679325039d28ee07589268faf43fc43d876b0d2e4f1410c860d034e4a2c156824900be01ac0928c57020253e2394c2190d6e0c7c9f6860d278a315c035952f0496291c15e462986f21bc21f2d3c315c1029e0538d3e858b0e341968cc2814f32bc6438aab014e354434a82d916ee0b141968c9b1432068406d928b0d8628ec95e827d10e60dcc586875525ee3b52162caab16ee321c162835d199a2e2c0948d5b1432036c0cd933b23210b166438aab014e2ddc63f8d510d2a326c0d08a190376036c94586c3202e28ec95e887b09de0a7413e876b20fa269409340a7814e2ddc19583e4814f086416c87d7065a326c50c81a101b6029c51d837329f2040409087670e521d548ce884302c20b1431482ec8faf330c1b9838d0736326c6ad956122ed0f9619e81f510be0d7c34782d90da2183435b821906461f5c9ed913d07ca50c2643cc8723fe2aa2643ccaf189a31fc5bb82c30a26341c34b8c86995f217c9a0432985a20ca465780c5064532de1ca8e2f03224aaa65ac2bb268132c62b38732995f4f1c8cb4c93948e537a643d449143131fe5558ce525ca2dda63bc2d30666361a5d5c55b175531b654e82ad27b131960a7919898bb0dbc042855b02f5313e0829486988b0ccc4fa4c3d8aa62e8261ac2d9032206340958326984b06647e44825904a14ca60ec1a72541119632c846483f713349c241e986d60e1c58f84d309a207ec0f480268cc714ac33143b78e120edc3dc4c17853242623c5c78b02f930561b48b8a98130dd40d38ee72aad2fde6cd92f515392f6610b8ee497130dbc5c44bcd831252fa5e5c18b26dd2f0e84682f694c33dbc776429581060a5241ed3a5107a1a5c53044398af652e49f28438977b04a48c24bb386d21b34a374bab810a366c0c0817c974b17342e98e5c97171acc5c54b9f8d5e53725cac1d924792e3e15d8a9c97170e54aae4b89810a0a523d4c0d50f411e6e61b814327d50fa62bd8db087bf3c3c3cd434f84ca156c042834f07be)) (q (ReplayFast.packedGroup 6 0x31fe0cd859897db12cc63f8e1316da2d745f68a449323384c5b68b6713222e1a709c0a71c252fb64bc89ad03362fb22e6ce570a3a3974aa78e571cba12cc05385131d36102c2ab91f1241a029c361887310f6467439291951cda18dc2e6931517fd39b669f8f6d1555397672e8e579cda395a3d1c6590f453a8634b8699179d3a6e34b869917a939b6aa78e409cbb332c20795509caf332c2229550997732ec31c8d149c9f0b045ce4bd984ca2f62724c4bd1995390605386bd23e255bc709c5d50c6e1d645ff4dfd8ffe332a6eac55901e607a4208840103de50126e5c29b296136f6205849c9b6303dc0138401124d220e95888829b4f00740f1945e828b0d84011801b028a4db26d1c6d50c2135fe21b850e92bb1a544ae486d8c1a07dc7a442f587124d2a0fac411080244120f2c0ef03ea079417a40ef86da21b417c80ef22090bd61b689a1220a0bd25e1c2d517852f467a4846f0d064e5a4aec6970d322f42191c41506452216072930883db07b487d45f397e643f443987cf233a25744af8271110a356c366870717422edc5bb8c4d25824a840a785f284af2dfc5628b4b04ae2cea6b9c641133935562bf93de9a6f16fca1f4d2f97ee332a0fdc68d03f534b63618873102a46742df85dd1e9a0fbc0ec91b69a474d7c5ff4d21a2362da2662c7a923312e960728e40910b0df44c08ba5110926ce26189b284af095c8b24c3785821a6487e92e50eb2395443e8aab03b203543a48bf719892e9632690fd10fa1d244c084b1253e49b49ec4b318d320b0472b40a7986e0e7c0538c37166207e43598ba50d062f6c0889440974b029c5d2840f267d2cc60538ba5081e2cc22c0c7070b01347e3598709072a119268ec7ff2719337e9f780f899b3033c1904cb78096013c0bf4313849e0c4c1244c37814e2e942078cd1186e103c65b462996762e1c3148b4a99a307dc5984c37814e2e94668840f2aa218349f087cd215a30dc54343238ab2183454383cb01d60c8a668c5131749331eaa887cc998703ac7e14cbfa15a1f3265bcb7f2aa232be31d8ac4992742b46684c878aaa1c3c8a74c6385762d8261dca230c7242b44f34ba5814e2e9487c80a7174a07cc617d37926262efe511863b13392e96053860d215a2e9442f87cc974b029c30690ad174a2c365868b54974b029c30690ad038649e40718b7d93ce18e4511446396aa2dfc2318b6896bf07e40f38026967b032c6804b318c1a0f2a2e1c5c10b8603b2588cd5d0c762c42587c0ed1f990c8e306943d0d161774340867b0cea0c8a586c63916fd2c264b9863b13552c0620385dc95c745649f745818d660e7c2c04ae189865192521c63b1611265e361887d0e9221ec39281a72352166494583ab094602d414e8b309323159c5614883932e347240fc183063917262e494d68faf11cc0128266878f06cc1e34661888a0e1a301c68d0d9e133c3434055882201522e7cd2f111115c61f7914089fb3abc22c40ed81ea03b21f2c18d07b10cae825811d1f650ca616c91c10eb604aa191d139070d0b1663c863718f5076e57183e48283133c57040a783b6029c0a0860f058a144c67442c58c1e287c989888283b726448f880a70282144c27e863719d50506053860f03b6220c05381db0c1e05046878a1f09c6147467441db814e0b1458081410a3a0b140ed8caf0e650b160a085df05ca0c8c16283290a3a290a194c1db014e05042ef832b014e0c8c16289cf058605042ef881f0a3a27ca191c1db0282029c1918a010bbe0caa191c0a70282076c28e85df0ae248e487f89f310f621f406d81990ed61d2495e928b0756049c0ef81dd053a52c20edc2190d6e05040ed832d0b9e0c8c65f8a45278a0ca22e7ccbf15310c8e0ed80a7028232fc2e741db8282029c0ed8a0113222d9c2ef83230a3a3352191c0e30645177e2bf93e086471b0c95e8e5510e6175c3328f7483b7050405381db0b9e0c8c52245cf9316138c28e8a8c83b7076c4c891f083b705040538991043214740ed857193ba31cc271c4c301c61a5c87f8873102a138a0edc6970d6e43fc439887110fa46743a4860303b60eac1b98cc31846558c3308cee83b71adc301893d127627cc87f8873233a21c42aa8697032e198467781db18460b641b18cc31e3e0dcc66b8885028615749a793a283b743fc43e874910e24404439919d0d2e3d5c5a48f4306f24acc2e780df01ae076c2b886ed0eae13242ef46618d6e321c6638c2319ae131c2e744e389c64af2301d0ff10e6205430145cf9692173ca324141814e183c0a08d0f0d2e287c330832b11051986053860f02822acc053860f0282343c6a28a1f0cc2328460a8d610ace0cb4956837322fa18fc0cb922316211986053860f21fe21cc40a87d716fa198406a80f3233233a23ebc0a70c1e069c87f887b0e4a4e94696887d0e9221cc8ce917f06e62cf43eb8c5491072df442f87298c7e2c42195c0db161d050605381410d6e08649e2888319fe283c34b832b065a0b141948c4328962db2195c697141e324487f819910f621f4945876b0e920eac1b9829d0e520cac5b680db257a049c0ef81dd2961220e053888318752c065b3885f0c7e2bf2441c141278a086405386b70c1a1a5c441832d058a32dc194957b03362c045c385671b2218fc1b98ac527da0aec6494b018d2e512c5868c629107) (q (ReplayFast.packedGroup 6 0x5024a1981348b4f2a946254431a96e2f321a7cbf10c7e2b3a106c20d26b255f2106c0d1069e0a5410685cc869f47c45bf8a7f0c3634da106c61b14ba1d6201cc0390f860b04a5d820c852b034414a86bd067203ec0f4861f205626ac68e86bd067203ec901902a852b034435e833903d2187c28e81bb210a4d6412dcaa10c6e07ee0fd92bf243e298a0fdca77130a069c54f40f594a6069c4bb40eda42e28fa074c9bd01b62952068cd5303de1a3c35e80d10da20b4c63b87a11bfa03b47e28b891d7e02140748ff9069e099401386870d5e1c441ff8db681db354c0f780ed01a231dc42f87ff06d63b9a076cd531bfa07bc06887a105a61b441b587ff0d1e3a0407a81fb17b244f43438c370d221abc07681ef03d20dac36888410d82217c3d0855701aa31dc169868f0d7a1c442d3957b052a10c412d91fe8863355c6828afb1a4d0a560f4863724222ffc6788ca481a3187c068426d84de2e2212dc5f3193503466a98f0f01a2354c42f81ef06d61ffc6fe829504b616f4218826d0d6a10bc17b85c713423b9a14ac1ef06d61a3c14a45bd9aa637f4068836b0d1e1af42de95550a4916f66a9885f03de0dac6fe825b04da0bdc06887ff0d7a149425e85bd17123b9a2dec26f211a3d1c21b883284db16f4136441b80a2106a14ac9f51b0e55a41368b89003e20da136c36b0d1e55a414a910484b707bc8fc822504b503466a98f0f1aa6217c0f486bd01a20e846fe851d0e220dac0f78e810816155c58f80f5227a2e84a3086730cfe011c1368d872266114c66840d19aa60dac0f78e8110be1b3428981171bfa155c5d0840b163e1c1c57880f50376392488280d1085a180437a86f7032939261b581ef1d021b342ab840b163e03d489e86af28b937f66fe8d53aa5a4d026a8c37d1f7933c67de819906fa556c68c4cd3991e33f4aaf8c408a0304142808e42873b0e74a138fd699a3187ca90845898d307cc15d824e987739245bb4c37842e3b925c7cd531936339461b8b768b7b10b48dd44c99432326c67284c91c8e4f2469444c9834e164c090855d020a0f7c6698e4719e1083606b87c3020a390c18681bf054e08343cc85470b7a13242f043ed8b8a10b41ff84d907d917369a08ccb010a1a643618759266e21f40ec80d50e9248f45fb920c89c707bc9a044038dba0a421e1c63918d107a605383c32afa0f0c2e684030ab207a48f88ccb26823d4c1b7808501aa1e2a0f4c3c30b9a100c2ac80f319964d0420581e88787173420180a706463a942e68403081e07b4191860d161a08067a9875901aa0764a738681078507b60798af129ce08040f644038806384c20180a709c655f461d957a89c7100c053957d080655ec34c85cd0806138c87e887310fa20543a48cd119964d040f78b8e99a3332c9a0920d03de2fdc54e80d5055a139c94585d3034e34fa271c4031c26145c2714c6d9aa635446ad886d8c8a2602271c403014e21b427189c31446286450089b31359138e436840309c630ee59891f089c7029c5978bf309c62f525d4ccd1169521b620180a72afa17342018ba9097a43f4436887d0e920db4347855526824834a2681ef18da4a4a5d4c403199521b61998ba90326470a201cc3b0b9a029c306840310da42b40ec8f1713861d644d64f17a62643e261dc0a70c1a2f2478b8b5d0eb2076461d4f178c1a3b2e0fb8c3ba15a070a436c86d187521de2aa86e510ee05a40b985af0322034a668c86b18f921b62e684038c1a0b5c9cb886c85af1a0c16a82d708064e62663c10519113116145808a9877029c5868ecb0c1a1d6459881d91875173662285cd0c1a07dc8568cd1198e2922668c0a71d49331e62285cd03ee33446638f1699a3103c6684cc7988a183485690fd10e6205466381c307de529a78bc5cd188a18340fb8c3a988b4844622851d014e55f434c8f172af63ca47a0d1fd1a8d3ca6361887b0ed621cc3aa819b26f64834791cad9132d3c7e683860f1a1d3c5e2e693411e1f0ccc1b2868f03de0aec63b8d872ad20a4277ec8411995311677e85cd06660d949a081ef188a48f402488369dfb1734053934106d607bc773d57b241a48440cc957d0d321ccc06e8e13a3ea33aa399c6c3251621cc156875525f60a5a2e6ce130b9a147452287330a2e2d9a709c5cd0a3a384a772c26503ad2f665ec90fa9c27384c7728ce90c1e33949bc954f03853b9677289791ea53b960538ecba626270a65eccbd0c7234c2709cd1d1c253a6e0fc8fc09c27173405385171c2639265f98ce5143221ac68341498a9a1274041838f0291390666587ff0f9917362e68e411c923a6c207860d0a26155c93f914d093a0e2422c954f24b13a6e7208e491cdb103c6634e499c8218347248e6d21f242b2736cb0d1c933904736954f1c9139b60538ea51ea6070c0728a489c8347c47208513014e384c72b4e5d9566183c5554e49814e3922660d27f2681006600c86fd07f526460538bf30c1e2fea2e6c9911982183485685cd014e397454380d51a463d4c87c4e5d9322330430690ad0b9a029c87c8e49a69a392431d8a369c934de431d80e51ea62b42660c5cd0f9926469a085cd932233042e649919c9217344c88cc1aaa212549104bed998218e46a3499197da144c5f6868d0b9a12cc0538e9b1cae332c2ab912b1321395e69f8d0716ee2aac5f994591431) (ReplayFast.packedGroup 6 0x46b40928ab3024a03b40ef91ad21fa21c43e1955f019e03d4070412581da43f443881df0f86557c06780d110e620541b680e1024a07dc6628c54824b03448f640e183be130c06790fd10e620540f48a7501c20afc0fb93c105ed03d61af8a6c81c31a6408280ed21fa21c48b084c309fe45b4256805d01a221e43898873102a07a40fa8a75083e4b1c16582c90c6e31b437380f50346069c38f813101c21c04723857481eb041487e887b0ed61a64aad812501c203d2100c571222d077e067803923ea189476540f595360d42067c0f50986033c0ef861f0d3226b498a85b51a5a28620efc1e9143e26b41608a74819f03d435e833901da00e40f48105019e0a5430f904f0a4a155408140cf820a07a40ef80cf209d077e87e8873233a4edc8d68625089611445228c3b0c7a2c4c7a38b5481eb1af419c80ed007207a407a82950c3e14942aa8103209e04144f941038312063ca5b8183218642147dd82bd14dd03d6076803903d227cc87e88710f8621cc8ce955f16ba33a461182c122de29d406a8df10982131c1b18cd70a9e1e6a076cbb1007203d406881df007203d414a861f03d21af4068833926d603b493f8e9b0ffe040c827810513a634b44d14103831252dc0c18b1481db03b44e989a31366276207ac0f5240218940fb90ad078503d60f480390d7a0ce407a80cf209e040c0efcc6b13aa2cc45a14103820a2772067c1170312063c0c880cd0042008c06781d10422196431940f58c4a31f44ee863718de21ac5a340ed975231ca01cc039041a2574076840f0a3a03d447f88fd13822ebc5e98be9034e20f45f08997167e330c52c40f581da103caa886bd03d2189428e803903be040c0dd837b01ea066431d8992820708344ae81e90d7e21cc01c80ed081e1894aa8919d0ab207b49bb8103232a18ec5668f4f1591077e31d8aca81db55f401cc0ed0072189420781ed2aa2080495d8abe807303b410681e90072108493b895d03be13e42058c6689f3156435f8637168e253c64b4421994a00e6076820d12ba07a435f8421007213e457486490b7215642d344f98c9216c201cc42101da1564106895d0d7a0dbc21881df06721ea44c281e90d7e18dc43880390b7247c4980844b086e413c27c90d4930b1ea42ac81e90d7e21c431b91f10072253e2dc8a768f531ea4205863719711ea60f486bf0ab22aa42dc85a794ee47c2210c0ed041a25740f486bf10fa1d2443987cf233a10849bb86490b622dfc58992e90b4e2c2a2d8c5b1168119262058aea8c030dd4520442181da08344ae81e90d7e21f43a48873233a077c5bf8209a5d245bc0ec80d51a5d077e1b78dd481db07a40ef840f2aa2147410480ed15ba18ec8848adf145a2654a2c8abc81db1af4312851d0376103c88483cb06720764842875925de03b21bdd085222e0ce2104c1e903be189435e851d0376103caa88aa1210a29c419c41dfa6820dec0f4820d03be082428e8e5686f718dc0ef4209a40207bc1b5895d246218dc10489850c7227942ab840b163e035428e81fb0e65082635f88710f86557c28e81fb2ab603543d08c4c83eb16e4324820883bf07d45bf81df14f218044ed41df83ea2dfc7a989bf01aa08344ae81e90d7e21cc8ce89f50eb2077c52185b30d7a0ce443e874910e214740dd8aa1210a0eac980844b0882114422b837b098e2cfc83f90811f3a253c210954683eb08344ae81e90d7e21c48b0836b03de3a044d0811713fe07d44ed93e3135606ec5508c8f2066556c8aa844b01aa2cfc64141f5841a07bc4ff89a106d625740f486bf10fa1d2443891610f8621cc3aa89ab15424a843d481f501aa0eac1b9898883eb1e8417b89cd19a645540fa8b3f187126260f4955b139a283493391b28f5307a44c487a914d526ae1b5868d0aa226aa4ffc95d03d21afc4398755152e27fc63d8fbd17460dcc61691b30f4204a406a921b0a3a33f2521c20d12ba07a435f88710f8621cc8ce8a5d152a294c5214a9592ba1afc4388acf152a2d9430089fc94a708344ae81e90d7e21cc8ce88710f86297452981e9041a257435f8873233a21c43e18a5d155207bc31b8aa7142a2a8c0cc87a894bb2ac46a78a1d1ca22dfc52e81ef0e512b7631d8adc95d307a435f887115522b3e31b803992ca285401c8b72948718dc52141ed83ee07b2554c6371a052a8e50a8d032abe312253bc873233a21c48ca930080731d6401c8f5294e307dc531c7cd0b8732042e18f8494bb07a46868a1d193e557c0cc87a918a5293606a955a81eb03d45264a538c6e325a51fca7b034e2a8a416c36b1d023f3c1d3868310592896a1e942d0796106458749f59552285c7288b7e937f2a5c06d89fe935718dcabd944d194a2adc5ef9292934307a45548a17193234145d1819918961ea63d4955a922b029c4df42d78c4a0b5a419c399186912e605a84b8861f02ac18741ed994607b2275c4eb16791ec62a68a248def008ca0845c18b822c0237ac06f14e1134626893cc8d6b0cbc574435180ae36d21a5c35106951abe14f89148c031a64a3a420b8536082a2f9c0b12a65173605887b08b8f187c8af40ef9ad203ba2decc71296a276a081c6bd067207a428e86c510f61c945bf8b21164a267c59481a7274a2c9c267810329ce103c96f4103a10a1b1443d876b029a03540b681631eca049c800906f0206)))) (q (q (ReplayFast.packedGroup 6 0x355406d81de81a30344066935e81a3033407a80390012080406881ef03ea2ec41048a5b13862fac5fd8bc9034e1a54076420983de0b22100c0cd04021ffcabe420183d203d401c8009019a1b14439919d04022ec459789c314b62fac5fd80db034e1a54399420183b207cc31b8a5516564d1c4de40f5819a080407a957c840303349af86bd067204940fac0cd2af9033e14e91bc819b00e40f48699019e1afc439919d05520804066820916fe034412b87a3055a07a434c86bf10e6205467581f50982138451180dd156d0ab6266851103e9095e0f48a23156e35446b341f583d21a6435f887d0e922a8494f83ab06e61a3c1568d6705a646fc8ab92c4819b080415480cf0d3200e4004825703de03346758a2303ea2ada164c6251449095e01c8201019e07a434c86bf10e646745bf916f0a2627c2104ca231ca22ada100c2a9019e07a434c86bf10e6211401c82090402034412b934103ee0bdc3d18ceb0b1a05340f486990d7e21c43e1910110e620543e784f31aba0b246b382c706ea1d9472f898106161bec32780bd1c8e15ca17bd377055b288c62d8c1d1a8d080610482a9019e07a434c86bf10fa1d2443987cf233a00e45bf92e90a260804552937718424c4c4e64209841203d410481ef019a00e400482a9019e07a434c86bf10fa1d2443988150f9e0ab467592e30593316c3d08c3301aa391c69842ad83de00240f486990d7e21f43a488730f9e1af46658a9d25c60ab416489cd26fe3102164c68f05a63afc9a4871084131af419c812503d21a6406786bf10e646741548b7f10fa1d2410442a9819e329212bc1e9099a07b4288937704ae285c69e86011895095e2d883ef01e607b41b68aeb082e1014a0281d90bb216cc394420193364edc57a40ed81ba1cca067c699007207a410080ed01a21afc439887d0eaa1d2415480cf05921a6431d9379177e1f3451b82572486066406e93611606056c2a68bbc85930aa414a40cf819e03b40fb8a63055300e406780ed03d21a6435f8873102a0aa40048201059218940fb9225222e1a0c1f78cf301aa139c4f981df15190b2615480cf03d21a6407682010d7e21cc40a8625222e0fbc53d89dd294e31ca154c0cf01da00e400481f7105a106420484ef280903b610080cf007203b40f486990d7e21cc8ce82c903d21a6435f8873233a18ec31c82a915890b2e4bc8df113e50aa68b780d519922a0c06d89e68403033c07a820084af2604436929f27b2192c326896512c649b2100c2a9007203b410081e90d321afc439919d04ae0b2631d9379177e4edc56242578a2207a434c86bf10fa1d249bb863b177e4d5c4e8917e840303b40f486990d7e21cc8ce820126f24ddc5df93b704ad080607680cf00724ddc10087cc8553033c07a80ed052b18ec5724201899a1a2c6648417082a03ac9b98bdb05c64b12076c6bd06720494067d3410c6e480401c80cf2af6145c87e887b0ed621cc3aa869903f64dec5558f231a7d033e07681ef0c6e480487e887d0e9221ec392876b10e620543e780390012033c28b92e309ba34fc62687a101aa1322076c637019e13745c740cf819a2bcc06680cf03d203b4100863703de0dac34c89ed15122e8c0cc8c1f0f4203543994201819a4922076c0cf03de0dac06680d10d1e492487e887d0e9218dc4f68ce101da336ca94886d19cd03b60d383ad055a03b2067c0cf019a2bca067c1e90d321afc43e874910e6467406692490c6e2d64974916f03b203544d48bf7196503362898039819e2ffc01c8201019a083608187cc8073033c68a8039019e080406881e912ba1afc0668ceb10e620542b89550819b4d040678d150072033c10080d103de07a44ae86bf19d621cc40a84c3019a287450b85b3283a33144e640cd8072033c10080d103de07a44ae86bf041a33ac43891610f8621cc40a955f1cce04148b686bd0a4a2adc1b5868f03d20a540428b892aaa36dc87a80cd0caa112c226903d1fb641541548f98852b20548cc80d50f42312c31e8c1a841b21c48b08873102a257463893e3193e276c63d8c990b66399c2618a79283a13fc608855d0f420f7c06a8e4719050806067803916fe08340678b7f052a07a434c86bf10e6467497481d90402189465f429584021af419c81248403033c01c8201069e2dfc0f486990d7e21cc8ce8b1319c64edc50b4201819e2dfc01c8201041b2f1c98989c0840307a406786c510fa1d24439919d16fe00e416085bd24ea45bc0ec80d51a5e27c2066c1170312063c066802103a103b654e8cb2819f03b40678be32afa040e31281f7215903b6067803901da26e45929313178103b6067820101da040c4cf923912ed040e8d68a5a81db1af419c80ed007207a4106868b0c4a049479c85250aaa040c82787cd24fe42b4ab2840d0b8212f46db83890bba2d7c86a86810d0613ec43b859d21c90836067957c8403033c01c8bc8824b18943ff81f32aa250b4070c21b2729033e06780e10c7218dc31d89e313f6553c4cc40e1819e03b401c80e119aa0494100862503ee42b43e690fd10e62054aa882d707de4e9c67942018d324d041b581ef153207d606e81df83321cca092c0cf01c248c407ac1f70c4a2f42070c0cf21fa21cc8ce80e1276e2d9a070c0cf00723352067d0fd10e6205401c80cf01c227ccabd86250401038606780d103be) (q (ReplayFast.packedGroup 6 0xd9c15d92cf15f2369c4364a1799b21a1a506c6cd0e0a444a505c70b12e90bd693f82f48a071c3c28183c70b8f18942de82f516a50f16666838d06ba06241e242f5897a559420682f52239140e35b85c70a0527fe8d48ab893fb0da441c49cd9c5e0e544e68187032250e4a4f4295852a32923adc2d90eb60d524fbc2032956468a4fac0e319c927c635b941893db0d849a949e5a2b605824f1ce01257126fe2058f4727ce12cc4df49db98fa363465645918b32164464a898e9383086408189c11bae294412546b585b20e341ae86b4939b38bc1ca81871399276671184d093ab11341c3482d830e20b24e8c2bb0685273660793f8878f0da41c983c693931a14a0c485f8312217a4e0c2dd018a26f22e7c5cf260926fe22d8aee85170a2c1254145873205124dec21925f926e602782029367494c5bf49ab84ca53ba4d1c02b2961268616d82152831267e4799270933702141b7855b1b36266c0bd49938e22444a0f8c6090071078e0f181f11476291a304c1030c0307a430081b31326180458986c510e6366c06a8637010a2dfc5ca8608933b02d40568fb29337031c68049998ce64902302c0c527450816102841d0c09264e2e58cca931351fc17093a28c03180401c48ffa48626b2300c1e9020618dc47f89930c0226242ab868d2256172c949498996fe172c34cd21125ca33aa300c99b133223fc300863f13261c2434685571d1e28d44c48ad10d3251244ce499b933218fc57b87b1146d266631f8ac491ff18dc08188fe932f0e3c92a48ff96fe2814439919d11fd26565228b6916ba2db47238e1f029e35ba4c9c5cb02062d4431e896303b21d645dd49898586393a4c2c527226926063e2919d0baa4ba24bbc97716d525e60538bf292ef282c54f8e5117cd258e0e18cca929f0aec57548ff94462adc7288bfe91fb038c53041ef8a9e07ba45ec36f175520ce18088328f430b743d0400b8d9a1b441d082190cba002c11391e5036d14063528500839f040c0e748798166468243bc14d139120ce1538d62905b06048a246f79c5e1acc4194573a6ea3ad2237c3691de9070e2b981c288270b645c5835483871f34aa881c303d21b14439881507de104c312846f17b61bdc41641c39cda040c0f481c3161a1ec452440d18d020344a73444f874e113c237486d871a09ba435c5831c5d217e0c89144908b06cca4f4839872a1acc848483785761c52416c1c3223632f23edcd2116b91ec60728e3923261afa3d4c58325b11e8e57b9477146d1d8e53e850e8ca7194c3b147a18d660e7c08883268f373f4c9be404b80963112272c6590fb5106606a8256869f0d3c5eb86a117f90d3e35186a51a21095e12b834e841b391c9bc41778ab61392081c10302ee217c20c417782063bc40bb410382060834919449ba2d6399a16bceb50935021e00e80868207040c16b473384420c722b9c40f241d0d362b98cce85af332c106834d2889083616b820d10be00e237dc587281d083610693408c9346e49b443359ae6279a0edc1fb066a076a1b5c19902b50cd651a81a106d507de20594a282ef0b5c01c8177066a19240fb8625215a5112324c2d7007205dc19a92328c0318fc58d44f9807248ca266c4f9099a3e422bccb0506d718fc58342f39e261bea0bbc177069a15e20bbc2d702ee0dac179457982ee0dac9a041ef949610fa0f2c3a10c9105de0f282d302ee361c9bb41e582ee07942bc8177004a07bc081934084db33bc92d8cea83df07bc13645798af20b5c01c94448af30d34665440998622e9c1c093ff18150ccea7e8cec85f3086c12542d58af226720bbc33302ee0be45e1840900920b5403586010e651d962eb81fa8e6701ac12782d70579180616b861f0c0105de16b852102ee07bc179c03925cd05de34782f30cfe0be427685210a3a0b5c0bb4729820a345a37dc9e70c7a2862324ca2f0d72431216acd8705a60b540f794428c030af4a8345eb8d72439a2ecd2b71a550f161e2821d0639170e40f80928b7b189c73845b5889a112c126459d999e18f46ac457387e233b2271ca2113fa36344f74365871e46ca19ec63f1ab10b5e16b833383ee138a16bc57306660d9419e82d70b3a47ec12345b199ee353469c855f1a35167622b859c85af0ccc16b8e608b4f18dc6b242d785ae4d022cec3331cc2465c16b83650ae6093c122861f21ea54022bcc63f143115ce1998e6105ae32d2287c4410a1d15c64fb904489f315e408f811d2021139e5188b80899b3e847cc44c9872e516a21ccc4d1ab628645f98ad31a0d1086666838d03120c7220fc41f0bd617b486b441fa14217a48554419869a4d0220bc023003e03e2204c83705f10a0e141913e87bf00b4015800087870f0c1ef44078a9210e2202ce6722f24d121efccff1a9615b462343c399ea3144623437b907245521b6c8410f990d7e367854f17710d3e7c284150aae50a49b4804b124e546404342f78f62315a164c12f07150ab67c284152a3207fc49342a9a31a316490d4257882a2cfa104c55f2a790806203933883eb16fc99441df92ae2b6446140f5833228fa076d24f1179034607880eb17b503360db84571e7100e60668bff019a4d7c06880f5019a00e400480ed03de07d45d886391386296c6aa8bbb0332170c39980dd179103b60688039001207d40f980f5019a2ec459789c314b6) (ReplayFast.packedGroup 6 0x314055818f031252dc431905d09e64284512815105dd295608180fc85df417484e8683213e014427780fd05de0b4c845803505664262341c3d12a4a108a0e9c73f281106c6341867900be065c41b811f203e508c06280ab00ae3b147638049031e062482e81b1296e218c0e9851319bd074e51290a109e601bc84e8049029a07bc0e98027079e108c9269251053a426c529c28504d107be8509099100e509400a924d084506c60c4905d00de063c84e8049214e031417d82d905b60b4462b811501ee0f3c0a681ef14964264151833f026e30a429590a307c642845128e16826f0cfc03781b1067e01bc09b87d90eea5282525d29d04cd292691a9286948712249df87fa94831e340d64a3f8886428251dc44d1f4928d690a905c93fb127c85149eb894a12da4bed2d12145206640c8846906f0644a1147c793d606844be47159c22383c37246218e1a18843e346d782fa094458b467f83e6070a07ac0f52aed002e366867b0d9e1b5c3ff81f3244a19541d3800b008e3b3c14b8241047e06da005c67f0ce61b3436888370e2a0e84005823f251127de94689f7091a55424fbc40d27cd279606d8e51033627924d4c9a903e226324f0ca2f03e227823cfc5670f3e4c123a0c10316fd14f629e847289070f4c2418dd90e8201ea069c6810d06034a4eac4ef1a0117c66578b7e803b0074a6d40178d7a029c3048338802712bc2f880131da6005c002950b08491806602860117e51e1e3c391e70f12487405e94d9026a13cc4e6c5270b1527260138c5727b909e605c8278936b03c487d49a786d21a2c3668709221d25ce0ec946c911b1a7c18493f52301220e160837d275d21b60d39186908b038c1a081ffa33a20540ff4839a9064862418c0db033651420ffc2e90cca4c620f5c1ff03d6009a416c0b902110f7e1ef8062903f19d4341943b286d1e6e34381cd839a52a23ccc05d00e6129c928478385363dc20bfc17f02f6031c52840f5947e066c07a8c908edf4ddc13546619f623ed42958f9a878f0f1c4418d0a8bd7072c08182028bb304a43cd45c78ace130c98293d51112223440a87251e7e46622e1c3a1008d150e38795488a07127c23e8782884302d4917826304e211eca754411a40a477427d84ad136a3e0a1e3c8830bb10f160c2818724150ee64bf89f8876f060c0c28c3e875f12c425790d284533e8c2eb8fac811f0b748ae404b865a08a404784210c4a0ebc387851d07720edc053804b078608cc5b080fb1612269a1e1d54d0385012e19690a90d160bec126824b1f6e3784859854323d21cd4a04900116b6444402543b9865a318caa7886c876f0cb428143af875e189419682f50842172c1d182fb09ba103c9ac95510caa09ac1dc80a706da42a486690e92166150c3cc925723d2191c3d78735076e08cc85e91ef08a643821dbc24d1f6e00c4a0483fd200211ec02542f5872a4fdc717408f84520cb410a8219011e089c117822100d655340e182f5075e2d8443685c685eb55340e19455065a147420790fb076e249c7e389cd0802031c418408f8452515419682f5011e03ec6588524811f0cb43128c69042a172c1d184dd081e09a41dc80a706da3edc85990cd043a00c485e80ad00ca1cdc39e86470f660ff41fd94cb08f60f3c047900087735154973436d838610541e542f584525154196862518d20db41dc80a72056149438783c7065a515431280a70a4a1c3c4b982f5038608741e28c0125d639a21dcc32d0a060ebea2a852486db08a4196862518d2085420783af072607e449386db0dc60db21d7c40f0a3a2cfc10c9455065a273420043939f0a070a114c22907261c3c1968af9268108a62de8525045201ac19683af0d6620e41ca89fd13421b8c6d8841105ba031419043af845201ac19683af278a086462b89f0875f1a3411485bd065a0ee420885c30576089c1e183af06390f0e1198189030644bc42f819129a653ac32e840b08860f0c853909521ce434c3cb90ca8b8717ac19683930b8517ae1148393065a024c035821521f608bc2de83b9030e060421f8661014e0f0c87243b9865a155c1db82bb04660ee2208c06b04c2085431989d4876f1dbc2f54261889a249a114c5bd04c2149419686b3072a38bc9fb88390dc626844fe94c50b7a0bec40f83b7045206340c88c3f06420b746d88411070e46e441680a7209e42147db906f1ec64002416d4c50685207e19683951c5e061c0494261865a098435b82190c3e50642b7c65b0add098665a82608cc30cb420046338cee2722130c39304c117ae36d8e1a880319542c585ea84c30cb4049881f0b7a14941968a3b187e028404985bd0746098413888450302061c416865d199a100471184330cc2093c4fb8287042218cc05385eb878617aa319d0d521ca413c7c5863309f630b24fbc32d01260604666836714cd1986196809303020d9c10a82231dba0a42200c661070e518c200840b146909861968a3b187e085405080930b7a0e8c4fb824f28c648244228181030e20b432e8e23199a443410882610b62549c4b14a3b865a060c0494a358b162824239865d0dea28d4053859c946b42f47db90e121ca43a414f805723790ee64b183b8945b008400d8202944b428425690a684c33ed485d80ad205242ec8588261212928861b7954a943b1a0491690fa941b1a24506486d8e1e))) (q (ReplayFast.packedGroup 6 0x428439b864716e1028623d84dd008a102c84f81832076114c21d8fa5214200c45b887ef012710440a84045819e3fb40508fa5008a42940499073030e060c853903b087611148508a25213e13ec341413f88a63e92067c09320e6033c0b6901f014206c2067c0a11f4a015c02290a5092a427c04990731d8e06040c3818503064174853909d207601bc08d901f051a3f2c84d847b091e02b414e90a307a612a46428dd8814304fc022c09320e601140b780cf01423e9444092590aa61dc415d81ba8143033c0b78045012641cc7638185030605c481d81bb023602841dd901e819f033c0b8c16f008a024c839818503060c740b8888124b2148c28e954f020626a407d901e82e3024c8398183207605bc0228ec71f4a046c2d5901f1f96482461e851d01f5033e0b781cb21420174022809320e606ec0c08187030a0e8c82e90a7213a01bc0b89259109a09c4067909a82e3072c850809320e605bc0c1903b030e429c27d818120ba01bc0c2909d0376128402e80451d8a3b1c7d280af0236407c7e59209077611ec895909b0d5e0a7485592510cba4934aa1416f808a024c839816d203e06c40e590a100ba0114049907302da407c140903b089a427c1e8804102ca417403784a108ae02ec00c803b215205bc0b8814d27d60614853909d09f653fc3fc87fd23ce191c2a391251b8204d441f913707f216dc16687f70a52071c181860a863307a430a41cb8886011404990730396407c90482711f4a10dc84f8031015e015c0c390a7094606040c2905d213a01bc18c909b053a48ba18cc28505a30a8c3ce41cb812641cc0d8cfa502360702022c045213e10dc022909f08963fb40499073030241740c390a721420c64140903b09f60b448518045213e3e9408d901f09de014405e8185213a072c0d8805901520c7c0a681b3100e0af49309098863f03e420b80cb04210c6602282ef889a427a168c4810cc50a06049818320e5091e08181ef818a27520e9c0a9254e01ea0e5c0450b6a427a022cfed008a3e9424480a9012641cc0d8878f0e7e1bfc25b41378dfa074a022cfed026e011484584572152175c51f8489006e024c83983d107f21fbc0c391dd214e53fc27d81c1830640ea09bc457215204dc7f68233211612240e087f3226e0f4451f41c1891200dc0548745050201f209bc1031fda024c839909b048e04dc0c0905c826f1224054809320e604dc25b81b1894605460c390a6826f122401b80a9101a202c3f992690ff601f40a6815304e209d480f909901f617ac26e85cb07f9024e0498fa5026e40ec08c901f0886113402184532142427c85283d10942040c05981d120ba02f40e58fed02a2122452187fb03621d1c0e0858f0e962fe484d86ff041d072e09b903b0232407c0498fa50086113484f8453214a110c85083d1020602cc0e8905d017a01bc22b84a100b200640e081cb03de1eb20e0c0931f4a113484f8453214a110c85083d10166115c85484a10466422c89b87f3101a12da00cd0a908f6022c13881ef0466378c00c908b21320fc41f981c10f2107be84d824708420a1c60b40198466378c8459099007a175c0e08018839701bc84d8247084212dc14c880b2132479c0e582870fe2099a0e8c0c701ee03f40a6816709ba3fb40d8c489271104de0c48136827f114c852413781263e9409b8191003706c400d84432142017422990a5094202cc0118021089a427c82e901f0176053c853858f14863fb409f818f213904fe03783732262201c84d9099050a545c09f82668363113484f905d203e02ec0a7806f1d8e06448538453088642948508a250166163c02e8a431fda040c0d881170096063c84e9131100e426c84c8285057906c605984f329fe49344068780826f06440498fa50206031452890a7228a03140498fa50206294406a81010a26045c29084570a3a42a422980a7024642942d887670b1e530c8ce8c1916dd024e0cb805f023e508c80f80c5106e429c0d880930a16218c0c489f120ba0f6c1c4909f214610ec29588052149024e0d8805f032e20dc853811f203e508c06280ab21420b4482e8093018613742779145213e00c41e8810301ee388c0248fed02a2120c9c490a308f611ca061c10301f5024e081818f28fe053482e90a7018a02ac4ea909f0062074408b94c305f6500418f940f0d221ab40499297274214947f68db7090611cc8514093a1420f44018814d031e427482e8a25214e02ac02b819709ba13b40498fed02f61a0c241938906de04dc851847b0fad024e26e814d031e427485080ab00ae017c0f784f5026e292c1e88031031e427403780ab00ae0bbc21280930e6e0192049c1cb211606f401283d1213a01bc0cb86470a8e2dc41fd80c308f617442eb84731bce178c851909b01262bfa177c7f9249a191c9288b71053a11ec6f3909a83df428401880ab05dd074684e905d144a015c7628ec709e6141428681ef1c0a0742177c90d10690b6e23d896285a3017c0cb8189284506c602f8197106e429c08f901f2846031405586850cf206c47f6802b14b20bec18c82d905b60b4484e89d5213e29748508a2505de29860c4905c85df02ac0a88129213a429c02b82ef04de04de84c82a3026d29760628ec51d8e062482e81510906428c1f19139211609bc01a909894b306c47f6805f032e20dc08f901f2846) (q (ReplayFast.packedGroup 6 0x1061f2858a803301047f6801920e6014480f81550066024c84f803b008a022423d828c8083010424790a5003241cc07390a70b1e128c04390a1016611ec25a844301963e92073c087214200648398051203e2b54221905d1f4a48542939132810f00648398041091e429423d815120ba01bc0a981c101ce064c84e82a3053a426c142808704d10706028801920e6054482e806f01ce010424790a5092611ec0498f4702f20d8c0a98193213a09ac151415389420174059826282a30634073c041091e4294049909f0942006483980b308f6014480f8045214e05442c781ad096a053c406905d249a074ca7f404182a600648398051203e010485091351d62149c221905d242a3e92020c0411f4a53ac4408153003201440c68fbb0a9e11da020c041214a1284049909f07a201740a9855d003241cc0598051203e00ec22d80452a0a221c39a91dd011a53fc350818d20ba01bc05d814f01ce04d412e854521e2131c16185bb10cd054e00c9073008242940598045214e163c0a881ad029a22047d280cb0f010546049909f008a1e2491a95051f4a28fc3c280450126427c3c492352a0a3e9492690a7003241cc02894ff03a6104400dc01b2075010600c808920e500660a98fed0032123c12340198126427c02290a500323e9402b80af2a0a1cd4046804102a242841f181832076061c0c08185214e4174706909d0946271c1bf824282a3070402080450126427c00c8fa52a0a1cd49028f8302a10106028901f0172070200cc093213e110c22b90a1215200641818041240a01140c1818720763e0c853404187a21fbc40481c68033054c7f68041088642842508093213e0f4402e845700a2407c23d912120ba01bc05d801882a70144049901f030241740a9803308a63e9484f803b008a0a0423d82cc8127014480f8045061e3fb421b90a1088a429401980a902aa41cc2268fa507be1cd40c1809320750c3e248936285df014480f8183031228d48394033861e3e948528051203e00cc02282ee861f1134852909f008a21447d28051203e00cc0b78a3e8607014480f80b90176298481d416f894205ba177c48b05010b36028901f20ba054c7d28045213e214485282478b5212fa044c13f00a2407c05582470e76199c166814d02aa3fb474b8088859b12fc022858d0359091e028872b203d074e27d8189207503e6a8288f30a05033e039849f08fa16b2028c0510a3a030c028858d008a053407c8fed009205b40b3907320ba01bc0e9909f059a429405981ad0f1248d4a828fa50886033c8508457207601741e884a1017a091a166c0f91fda05cc16641d381f23fb40b9805103a628ec07c8fed02da41cc028858d008a053485280b3035a29243c441ab88f612444fe84b481f301440a6858d01f23e940d590730146011440c42cd80a2074e7628ec70b4506ae0da805081f30bbc07c80a9014604fc85240f9829a01442c680f908a6110c85290a10942290a07cc14d0b1a01147d28851214a16a440c9072819f14740644051808a014407c909f0356033c0a681d308f6123c7f68037051b04fc140c8470146213a0e9c4bf00a106ae02884510356428a0e8c18720e5072e0188059008a02ac030931b0e6a02343a78193213a0ddc0c68dc120b906ae028843b214203e484f84531f4a00c485481ab0e6a4774a6485e70cb2107a0d5cfa5008a019a07cc44500a1032e0598045133d0326062804314a902867d280450f81014685280a1008a014483980b301f2427c0e58fa50886010c22b90a102060f4407d8a5103a2053406480cb018a417481d81d3214e0a040d583a3051a13cc29284f10b16064c4e2909d27e61f7a146c75129fd0a063c48787249a13c4a4094fe848f02cc02281ad14861e347f686ff003212d20e9c0b30b1e10448ea41cb819e011407c909f2a0a1cfc37f873b0cce1cd4046920520e602cc05080d5029a21447f6816720ba06b42c790a7032240eca6c94d513e652b48b440f9a0e6033c07c8247207503e621b90a1089a3e9422580b30142011418784f309f6149485384f10852162c293814d0eea5354077c18d20b9033e05080c280a342940508045019e427c028844d086e3e9485080ef030e03e488f90a7016e40ec27d8b571f0503be8528fa5015e01140a6816d02c63fb482e802b108e1cd439b808d24d201ec6ee847b21460f7475780ef13aa02dca668134819f02840678fa50886428408184a101f605340b68fed036300dc0b7c48903a5033e050804500ae02bca828735240a0234067818701f606ec853818303020614251903b20ba0d9484e94d9017a15044e3837f1396157c09c40cf808a05340b688511fd9028605090a509ba011427784e909da427c2898521019e11ec0b78fa50886115c85090a90362072c0b8856a83970f443fc924d0c8e20340e3d137211608cc84d80b5275905c60b88a1883630c8caa8933282e3183c513416f808a3b1476380af0062541439b873f0c8e1bfc5b883f707fa42841e783d30882428c854838913d6175c855908b078217f489c40cf89de427c05090a509ba01140b790a107a205c40d88fa50062033ca8241b1808a14844f4845703d242a20b8c4ef090e427a0b7c4ef213e05bc23e897c82df01144f340cf9e361cda050c4bf08f6028483984dd08a613bc7d2909f015600c4022843b00c6) (ReplayFast.packedGroup 6 0x2cbc5b68b6716960024023845b226603bc52b81130aaa06e409493a2827f2e1c8f88e631365011e8f88b8701122cec07c868b0de20dcc1bc8047169604fc643846301dd04b607c8095025a464209fc08923e21a2c885870f0c5104b639787da81ff27dc33f40ef970e1a4c0448b3b01f22da404a8b5d148a04bc52b8829105e21d43a186c1252203ba044cb7f23e20224aa78cae8113025407f81e90d8a21cc413808916da2d7407c8b69098a2d5423184df22922e1a044c0ff012a07a4362887b0e4a21cc413881500722d2c5b680f914fe039c5228995170e1acc03e808881ff02545ae80f916d232bc1b080ff170e1a4c53f80e711fe291207fd1f10d16555453f40f9a3e2028407c81c2814307a42a691f108f61a2c47488eb0142032c52280ff1fd63a3c5b6807d170e041c597812d16ce051c2c2412d940a21ec392887122020b3c2b3935b194e0e0c99194bd033d041e0a38ccc81ff02845bf8039195e051c1cc8ed8819727dc9bb40a19676028459782c7007207a45bf80cb170e28141c08873261a441a065cb7f0a9a47c4345912b195d02860f48b7f0a9a47c434580e7148a32bc0508b6d01962e1c03e86b3225602245a540cb81422db404a81e90d8a21cc0738a4510f61c943aa854d0d26032c9978ca70aba2d9c07f81290596056a050cb7f012a2cec0f486c510e6039c5228caf10fa1d2440a87cf0a9a47c436785270d162d7447488eb0b1a3a2c5a580a1170e18a4ab9856906f2192c326862d033a0d1463293b88143052c0508b9281f307cc55f4095961a47c4073810701f22dfc0f485570d1a1b3c6578e8b0129041e07c85110bbe07a44d6810723e61afa083cb6901f2095c06a8415148a155c34689d926d201d40b0815f033204bc5a58feb167503e612b80d5082a07a4522855716da26b44ec819b0d8a451c439855d0eaa4cf40b0812900ea45149b440d98d2e07a441092c30966116c8a640cb833626b204acb4b012a2e1c28885df148a1b04439875516fe00e4657851116ce155c15680d5135a55041b58fbd167604a41b98ed8817712cc10040a18142291204aca45012a02860cc89ac812b02545b680a10a222d9c33b86750d662cbc0f88b77082a50fc894860d149a26b2050c09516da14445b3857f148a01f423d88e911d61b34361928b10e621f4413874907560dcc14e84490aba15ec5b484c721e214bc40e84a707aa04bc4208b3b06c22b1465782b108d5025652281a101420e8c03e90ff22fa21f42ae874907560dcc96a803880fb11ec47488eb0dce1b6c383870916da2d2c06580bb05f6029c362887310f621f43aa87250e92025452281a1231a215c2cc83ad053a128c05a8929025a4b4c08386cb24d20e2c03e855f16d2133c154841923e101f60d08577234e04bc4d680d915ae09fc03e4095812a032a077c0a7165d032e06580e796fe47c44fb8cae81971c1c3848b4b16da11ec47488eb148a06840658b670d2e43fc8be928b10f621f42b287250e923db41d580b5053a098a065c6e70db61c243838b6d019629145a584d503d21b14439887b0eaa1c9416582a881972d2c52281a111d223ac5b4803905f6029c362885710e621ec43e8755102a1c943a487db1eda46341d683ef0966128c05a829d093a24a403a81070592057205dc709007102862898b66812b2dfc9328093882a03449b240898342215c36283730b4a21ea031c049018e059c07b40618ab60dbc04286d717110146a8a8b84808b02b412f802f08bd00ee1cd8412806706240c8939d087d006e517907a8033014480f803b1f4a00b4019801b20e600648518073008a10ec2208437214a42a484f80af2a0a11f41e98f3d0e7e175c37f908b041e426c1418187030a429c168909c8077110c019c01b20e6060c81d90a10032428c028901f008a00ec0199490807740ec85084fb214e006c0e840338ffa44945c0401b80c200ec852858f0032428c022801b214200cc84f80f908863e9200dc01b0066427a00dc01921460f54030803b214a163c05984a9008a11f407c84b51f4a203400d924d166d00ce01d80331fda0184852858f0166011422680a10f12203404481ac807700648518051203e0114222909f0076024c229843b1f4a42840558063246a1e62049c093027d006e030855d00a2074c27d801a81270254028901f088a427c01d8061008a018c39a843b2142104481d801921460624a4d82ee811305340d58a0880c3018485340878ef617cc3d5403380a2407c0aa803280c3022400c90a3010e4284253805d00e6014480f8045088a11348528fa5016600b403180a10e6a1dcc9028193213a17cca12818d0322417481d80bb029e09740308b2d0211022600c90a3010e4284253807300a2407c84f808908a63e940c6819120ba40ec0a781ca8113427c00c90a3010e428402290a5016611f404484571f4a541439f86ff2759022684f90a1215211640778019214642940598051203e00ec1ea84a700ba01cc05d814f00663fb4049820f0112426c8458193292642743f788070a8a42640de8a52812711f401d83d5101a1fcc2e983f881130064851820f0466426a043c019214601cc028901f008a10dc84f803b07a610ec85280b3093e11f422184411f4a42a4a828f3d0e6a1cfc2eb808d0dfe422c0c6820f20ba426c14180bb04ba4cac1a882592131))))) (q (q (q (ReplayFast.packedGroup 6 0x146ca2a88e3027e236a197c07300de295c4148817270e2292175c2eb0a36250a17acc5f23a50bae44f88e505d6148449b42eb9dda38d440d890f0e721ad49db88f8858f01bc0398a5721e624d20d5c15912b2253428d8945098e01bc03981030a662db4417874323a6310c35a82c711f61a9c9b3855d03550b1e4ad86b5020623ec5b682c7128a145466e88a1059f038c60142c780de15b40d5d343114105660d5896f02b20b1c081870d0d120b3c2378890859f0d743869461135a24f4037806d01ca2e643be88172332146c44e4159858e040c35a870d0d120b3c23782eb0a36056446388ad116e3bbc457415980de01b40cd80dd02b21df440b919911c6279447b42eb80de01b45b688fb23a222fa167c2c706ba1c34167946119b90b3e16381030d6a0d74386868928c201b447088f513ca11bc45a42c78e1a1a24367897112ae245c163890102060b3c49e851500950b3e037806d11d6474c23787d51736230a163c06f00e20b1c1c083490e86223c167851b128d06ae037806d02060bac0d588ed05ea24648e987d50e320cbc4628b9902be24fc06a8b3f069e1a342a5912b11b10d3e31f89610c821054498432f865e258431b896a865f0da4384835e85eb1c24081835d0eda1ea44a482f50df6231217ac8ed00de01b4a308d77127d06ae08181ab11d5090e08188ea83571a9c081806f00e606ac1388bb3069e0d441b2836b01f60bd435a93670486011c29c853720290bd6081807111e221dc19782f5221a40821b5c6890e12040c36785150a963a3c02588f086cb06ac5d9834f06a201bc8e987d50e3218fc0e988a3112a185c68f4351869e1a9c03689e50c7e4e2c451434f8d4e18fc9c588c083571a24384846f11861b3c03781ab0a964aa41218893119a2e340e941ab80de01b41a7815f03561df21a7c0e5127906ae40b87bb22de0ba433284e111ea06ac46742eb820601bc036895916da2ecc45f82eb11aa06ac47d91d111410bae0818b6d176622fc353834f06a201bc0368cdd01ca2e64175877c86a3040c5b6806f00e2152c121917118850d3e0ee938b12a90d1e491892d02a2249219cc10316650cce811904102363ea2191c9ad0f96273a0bac17516d90c7e36885c2861f21cc8ce830e80370e8400d430f85da0802186d07d210a175c8384303846e1cca177c6db0dba3f4a168c9ab26ed0b36919944513ee4b9a164c1b30fb90b0e54e9340855b26a4154cdf71bf21b92151d45915763372023c9b7008e293c0718a38851b06143dc41bd8d6643720bac7cb1885037e4ec8648802305c406a810300a2036c071801103d20ccc55c85131a2e0a346a480df167e34d46f5845b0b3a4f9c1a140df8816167206bc991020a3c7a008c17102060144071833301be035c06d80d50232047c28e82a31cba065c05381750a262574081805102e2004459f81bd0c1e25e469f8f1f1a521b0c9dd9154837b2cfc05381750ab2144c0b8896505523c4c823806b0886114c1309049209606f402e83d109421f82154c0a7020605c412e801706d225e469d8d031a4a1da40bc4011832e10dc222844d1f2a3e5c78984a10166005c4bc86c3058221c471587c3061a17b4153801082eb1564289817485470a8c55c417583124e740ba8fbb291a539a151c1970686366c2ce428d8a3a0cca0b8c171143d0a0e6048c2283f70a041f881fa85031f1c4e942659692310a12fc10302fd0976081833884b31c6c2f24247834e20e2121c6d115d9083e4ae834e840300245c241ed8a122ae20b7c03702dd074e06d933c83a3313c33293ca839700bc59c8782838f029c36241c183e6553c0e141b9814e28120d6c6a7239506ae19794f6833f155c156419d91fa33720aacd6b06f232aa0a8c15102aa160401c415582aa148c0ce927f246506760aa857b0e0e3f5c0c5840682b715246e341558cb215ec383846707d219dc0c594b8815302a45214153814e01440a98d5f01c605c20a9c0a719d905462bd8707173e13220a7c37b2749051e7038160827f4e6c8aa412d825a1484513412d8a2604fc5008697025a55e450c840f03d21afc439887b0eaa1c940a389c3029e262c0a88a07099e152c59f80d502a60aa4081836d038627742288dbd00c633320a9c98b01aa13a427682a913ba0d741c681030955054634b86bf10e6209c06c882121e611fc4f3414f825a144c500813f2af228640f4840f06c607b406889ad02960764a0f80d10296156459f94e72852281c26980d9156a07ac2ec41478a26280434b9579143207a435f8873233a040c0a389ac829732040e14147a2de051c3ac412daaf604b44e7851314021a5c0f481ed135a261ca44814783b203541c9412daaf6273c4c5813f0a26280434b840f03d21afc439882728f2281c59f80d51cb204b209fc51d141d04b608189ac8227133c21f8b3f264a4a9207cc38f1df503be20f897a812b0e64990408986c20a5c201808304ca009a03ed4b7273a44a2023c0dd01b62c8a004c1e916fe00240448b3b012a2d7407c8b69098a29fc073807d148a04bc02386c110e61f3c4138a570a5e18c4317855d068a50741b992d5165d011e0048089167603e45b4809516ba15fc5b68347135900262f88b87001204fc1f7812c80132e1c0f48a0510e24404439882701122cec07c8b69012a2d74378913b1c9a452c9ae83790aba) (ReplayFast.packedGroup 6 0x2e6448e415982060034037806d03d605740ac8199113507ae08188ad03a722d4167889082b7026c006813f00de01cc036815b12a6231c49681eb128213140e941eb92de056c00688c7027e24b404d895300de01cc03685151296131c0e9c8250332229a0adc15b013625bc037807302d2074c4a6821119ba07ac3bc91671a6614544a241eb82b6074c0b4813f124a01bc03681eb02b908464a6813f124a01bc039806d098a07f641281eb833222820e9c09b12a225bc38581d310b21c8442d87430d1204fc037807314ae24f42a88bb702d5074e963896900e601c491f87ff12c9056e0ad8169801a230a0adc13f013625bc037807300da056c4a9892d0342209426284c7128214544a5415b8206026c037807302b62b643bc916702bf30344a8415b813604fc037807311ba248c606882f0e5a05a204dc09b02b608440ad896f001a04fc0818151115a23740f58b6c82b7074c4b7813f00de01b40fe825502b61c140af890506c2518448e8b9901ca48aa0afc1fd02be25bc0ad81eb95b20684396871910861fa41d5837303d5057e0ad825503fa01bc03682e10f7e1c64135815e85c309ac8b7415b84aa07f404d82e102b6256a170c06d13ca229a12ac09b04aa25c20adc1d30136246c1b0896f001a0b1c0ad425583a625bc34481510e0a0b8462188fb06c209545db42e192de1c1435381fd03a61a2409f82e10a962edc4828ad90eaa0d044e742e192de1c1435381d3027e0b844828909108a225a170c96f0e0a1a241b08bb704aa24020fec1d3013625bc00688c711621c141b0946103f909569a9853925ad07f609f800d1166026c4638151117e25bc38286a7116a211444841d3801a026c0e981fd118e040c45691d30f9e054445f896f0e0a1a9c1a0889083fb026c4b781fd04aa0b8428f895a85c3040c0a88b6d05ea09ae0a8810316da036c450425583fa01bc0368255020605445b692cd19b9095604d806f00da250412a87d50e322e6410842558136474c10841fd8136074c4b7806f00e22b643bc91e323a60d141b981fc8427040c47041fd83fa084608188ee83fb2b64396884303d7158490541d38a4e003409f806f068e22cc08188dd23a61f5438c816983a6226204dc969013604fc0b4816b80de01c448b8cf9125505a604d807300e21f4c38b8637247e25940b488eb02d6245a0b4c96f02d2257a0b5c95f12de01bc03894c103b245c204dc09b05d505a60fe94c0817718e4497409b827e24ac4b7854d001a0b1c1b08dc70176136c26c809a817705a405d836105c2509a05dc1690aba25bc2a6800d058e0d846e3800d1186255c4b481df0136068439686371086257c05d859482d325bc2a6800d058e0d846e392db07ae11c404dc96f001a01cc038896903be1dfc31b871712be48fc0f58348801b25bc09f825500190266422889e8123038c441400f81c63372006c00f001a4dda007c92b12ae003c48b837900de01c41a287cf0fca50540d388a4801f25c40068689029a024404d806f00e21b9c36681030d4e003c04c8169241609ac4309065073e15cc0c2905704221e946f7847920c6149c267858f0aea33745b688fb128a1c0455d8a4082d30264007800d0d4e1a24037807104d605a436681030b0e4ea49ba847882d30cc482f410f91ae18ec4b44099831a0dfa007c00d00de01cc038800f04d64182007c00d001e1c14366868902d205ac372400f80e601b4038826b1fe50036197836d06be1bd41bf832f06be1bd40368073001a062c801400d80e60d7c036832f001e40341bd836506d61bd40c48fd906da4024006809b01320ddc37484f3125a246c4998375021e18e4329400f8a360cbc036807306be0dac37a818b20060d940c48fd906da40241a884fb200e10dc802865f001e3ddc1e3400f80da01cc0388ff3001e02642f385ff0bee3fbc80583010bae084c7f491e91bc21cd47fb890308863e321bdc35f065e156c24c844527cd0d7e1b6832f06f621841af865b06ff062c905435f865e21840c5806d065e01c41b692ed06d60d7c7f8437b86d60d9493d43778dd20d444ad855f12a50db61b58365065e01bc0368071031a1bd493d8fdc86d70d94197836d06de0dac2ad813b18ba05f40c284792366148494b436d86ca11dc197836b82761bd21b2c32f06ca153c1b7814302f6061c2a7836f028605ec21f8685030a3b521b2c36f05d62834197813d0a9e01bc036942f1fbe0d7e495897106f2245a1a8c91f12960de4485434f8a9e05ec0c39144869353044b2432f810a0bae497863912d10956175836f27e2394ca0d86d1030209bc729818900e2389c12a818d1ded0bae385807300da01c41758e53238e370c7798181238a063474442eb827e040c385851f0a324fc41b1832f05d62382197c8eb114a038c17a891685d701bc038891d113624d4467890923a645c43e881dd0ec224e4aaf897511e904fe09f852312dd06ae037806d1152224c0d588d0858f47ac72941ab89362e620acc06f00da2e640af80dd135904fe0d5815912de040c175832f027e148444d413f865e0d2409f85210a360b1a09fc82f0e86474c03985210a36242449a86b5027e23d21a4c52111c10cbe037807300e2295c26b8c0310560fbc38b832f135a037445683690692237c2ad8d8316fe1b3431b88ef11ce48fc7bb8964869301cc037931f11ce)) (q (ReplayFast.packedGroup 6 0x56c06f81d9055d037e08180df0419056e04c815b1a3d08360f4810304d654ac15740df8aae0e4c20a80de8297052c16b93668297040c0e186b303d21a4435f8873102a19d404c81cd160609940ec80d502960832132c873102a1acc33a8099020607343e681d9134e3e141d383ef04c9026638482d106d20b242ad899905a206cc164855b06d253740c6817901aa040c17086090e1202641cb94f3058d0b2638482d1072e253c16442e1982a0b461688d1f05c20e54168c609020607a438486cd26820d9c77e82d085c34d043848fd7030e0d9c8e642d7831a0e42168caab00121ec467242cf87c20b5a163cea100124a8c96041c38b0e0b1c16781c319950b3e384854d225619a478242c783864d02157c103039909ae35e895d0d7e21cc438919d04d60fbc0e6937904022c4416381d9151e0aba163c63b0f464d7a157cc5b04c63452135c6bf10e62054132c6bd26f20804132946b0c762ada132c6bd26f20804a358a36839b1af410087591a45070e0e1826502a21af4292886b0f52160c26a81cd0e1216fc27241cd84d61ac434581030d9a177434381cd1afd09ae358868b02061b342ed879b0a1d070e0e1840d0386153413286bd07960e9c340867502a214942c1876284cb1af4081840f078607a459f81d90d8a035418742638d422b82130c26516d904be0cd812f13c506e69418e5f09620df416087490e721cc41d483ab25d2450c05881b8810f1a9408287c322c2390c9c984fe8017154c00590da801b00340434255801a1082121c00d0e4d084e0068756842300343f541ff801a4caa0fec00d2771042e006810a83eb003443c41eb801a1aba0f3c00d0e3d077e006875c83a700349de41bd801a0aba0dcc00d1dd506ae0068df4834300345c1419f801a098a098c00d026105ae006874e82d30034928415f801a1c720aec00d245d056e30c85bf25c210dc7314159974a51da0abc02b1b9504fe5818cbd2a9e4a5209dc0e303fd04ae09584b1094643b2095d0eb094a43ba087c6d90dc20f243f14107a74603ea07ccff505e21fd2072c1e92465032e3948600817701ac13040a1931a029c4d4409b81361c340c28af881371c346c4409986d20e3c09d80f902f205eca4b8de706ad01ce1b9875a80e30d741ac406f908203ec0428f8e80db10541e592bb0b82044c324400d801a18dc4b4400d92d200340f4806d24d62152036c0bb001a03941d1803900da01c44b286b700de01cc4af89710b7e06e443987cf104e05ac36882d91b5e02644a88a571a6624f40fa89468133003426a80cb0c06251c461893d020648e4050407180e601c491f897080db003407283a3007201bc038810710e61f3c036837307360d1448b406d92be043c4b2810710e6214c3e787550206003407283a3007201b404c809b0c8618ec31c8ec311ae24bc383812a80db257c0838873104e1f3c3aa810301ca25a431d806d11ae0d8431c8b45125e04ae4fb81de813701cc038809a821f041c439895f001a03941d18039021e04fc0ab82d90d664d4c09586dd064e06447eb4157801a03941d180390d9a0b646d784c1104e01bc03981570aba14ec29a895082af1b3400680e5074600e416c8daf104e1f3c3aa8103037a055c9bb82d1143a01b20abc1df01c904fe366800d03d203941d1803900e601c409f8daf246e186c0f3826f216a14fc833413f8566003407283a300720b740f4807300e204fc18892370c362d7c8dd83e3216904fe00681e900e2186c859410f801a03941d18039073616fc00681e900e601c430c8d7b03aa0fac85a406d801a03941d1803900de01cc036893d12d223ac31d8a571732474c46b89511186245c0a18ed881cb0394083c00d0d8a07a400640e592564b1c08180e510e6209c8ce8755020e23ac480810f001a01bc03692e922de076406a81c313ee3e144618b991279041e66688eb12d218ec46b810703b204fc09d88c2827f01bc0368b9905da24f406a819f0175041e1ae86d1001a01bc03981c30a861bdc4ab8971020e057a072c917020621cc3e791d30012003204dc5b90c6902665bf91d31225003609f892b0132026c00681031191003604d8169013225bc006813f00da0b9407288d50342224c0dd80db13ca232c198806f00da3f8c82c8063202d039604d809912de003428f85190356233a04dc8a5020623ac0b48199013601bc03680db02ae1df438c87bb0fd20bb44ab827d26fd026e452824302d225bc037806d0332036c31f81570efa1eec72889011416257a04cc00d1186026c4a8813f01ca25bc04c851500de01b40ac8925123e157c2638e91033622620acc15b01ca25bc04c851500de01cc0368159128a131c0fe415980de01cc56c81a10ef21c648b387e9272214c204cc0e50206026c006813f00de01cc036809911ca23744568b6d042613140d08824813303944b7815b0e0a1a9c081809b0d120034163813f00de01cc0ac81bb01f6026449b8cdd123a226c56c81a101b620c43bc9013203624248b3834b27510266965894d0132248a0acc09b001a074c45d40e592de147c4b7806f00e605643be87790f76459c8f180e514ae14cc2638519126903964b7815b0206026c00688bb11ca24dc8e980e5121e45bc1b088f90662554a0acc10301360034037806d02ba056445d88e5173224da0aec00d027e01bc03688b311ba) (q (ReplayFast.packedGroup 6 0x1e676895368027004c30680a90cda19a421d938f0152004c21d81150d121a3410f80b9014e357c0998ff5018a01e205cc0a90d12004c345821f017210ec08a808b0d1a1f8c0a583a31abe04cc7fa80f9018a09c46ba8e29019e38ca05cc0a9002610ec306866d0cd21a2405c8d99043e181c0838d84822b18343458689022a004205cc0b91ea2183433686690d12087c3038ecd020f052c2f68d5e8173183434586890d1a02e43f18115043e00440a58d5f026603e413881068267380c2f68dec820f0e8c04586891abe033c78585ed1d81033e05689030e7a1ecc15c40b9820201e6053860d0cda19a43388689043e181c1938d5f1da20e7c32e4013887602a436f86e10db2033c0838f591ece00c41e880790e2a004c72286890d1a060c0048e93023e289a03cc08b1e3202b4345868d0d1e087c07c80fb1dbe3fd4138814d11a602dc39b81c524d23be403c82871bb5004e7b381150026087c76f40138236022c78c80ad281a1cd42088f81240a02e4009887f1f0e20447a541158cda19a49c74107847202a2067c0a9047236a2054c0a9088a3c92054c0a901163bfc6c78f3b019e3cdc481873523ba54e421d8f26819f363c0548223003210f40458eff015a3cec56d8f268153022c0548451049902a621d80cf020e02a432c4107a93a16a413582c8819f072404580cf227e3bfc6c78dc91dd209d414c89a4819f022c33886e10db20a4c32d8659073a09ba054c5e701163bfc6c78f271e5600c449040a1806200bc755408b836a022c344823f0482052c1358a268117045436f868b0db21a24346868f036a08341128231047a0a34083808b01f602846f48ded1bca35c401780ab023a01940e18735031e14948f48dfb054e26bc0c88e03087616ba045c1b5041a08f41468107044a045436f86d90d121a34347814d026635f404581891aea2d3406381670a4a27546b68db70b1a05e46cb84591b4216bc0548eb1093e3672045c20d047a08940998d8500b606d46be82311b020a3408381150dbe1a2c33686690ce21b8436c86890d1a1a3c33794e502f63f5406a9297046a35d4292858d011605e46d085af0aba06bc30384370326365c1938d930bae15f418082a7178a2f740678bf8835f1a2c344868f086636642f68d5f1a1e029c00b810517dd05e66c2868b0cda19a4344843b04ce3662045cd850d1619b433481a30166368421d84bd088a022c6cc86071b2e0aec2f685d7192d04ce0a681b5041a08f414681070462089408a86df0d1619b433486e10d121a3434781af1cd639bc0bc82351c320a1472593a302f6008409980af1d1a10ec74382678c0e17b406b8d5e826702f401781bf0d1217ec39a808d23d204cc1ad833b1cfe0ec412e82fb0fda099c7394285846a386401781bf029a059c6dc940901461cd439b91e924d20d6c03c8e7f04e221720bcc6df0dc237940bc811b031238620d7c1b5041a0a3436f86e1023a047c0d781790312377a0d7c1b5041a0a3408e80ab047a041c1188225022a1a24346868f252e08d470e8525005e17ec2c687350e76023433381af018e059c4ea8db31b6e38cc2eb8f2d08ea38ea0d7ce210156053436f86e10d121a3434793a302f6385401080b7026606bc19d83a304ba0bec3f68e2504cf0a1413342358dbe1b84346868f03121812083c6df0dc21b64346868f1d2636a411a811f1c8a1c540c48106851b08f41188689022a289c1468e931b520b4405592870b1a1cfc37f82db12c612f425d8f7a851b1a24513868b014e1f8c15d82d4841b06d4344868d041a0a34135cd8f1cf61b7c37086d90d1a1a3c135811f03120aa4083c0c5020d0b26344868d051b0024513420d8d121a3c79b81150d1619b4334868d044e08cc00c8ea308863c9c2f686071abe343c1068915135a2854a5789ee841b1b7c34586e10d12357c68780a7041a10c42268e2d1e4a04142eb8bee836b0b5c08a86df0cd219c436c866f030a061c0c18181051a0c84799843f041a06d416442d7844a1a241de825d0cd219c40c18185064d0b46344868d0a490b3e36f86e10db21a3c6d48e93023e047438a81ef1c890b263458689055f16c40f883c6855b2004098426b84d638b211ac11d047a36a2106c6df0d161b8436c86890d1a1a3c07d82ac822b0454106818f032610bc891420d822a1b6410685891fad083608a866d0cb62dd20e1c68b0d121a343478e450142377a08ac115048208fc11a84f31d46363c0178451089611047938f2f11723c9208ac68b0d12052c4e8814b038604543448655041904560e1814b022a1f8c132c68903db197435c8f3a822b1a240a58671144e099408a81ed1c5a32a4113818504d7363c08e8e7a84cb08940f6c68902961a2c13281c30d1e357c3348671022a19741938ed1073210ec21b859d1e8e07b2132c68b0d12052c1a1420d8d723e1a0e1c5170d121a340a586690db21a3c67682011a9232ac4228a2682971a3400440ff859e05da004c10301fe00242e5814a80130024672800901fe070c5554009801233ac31d81c115ed002607f810303860024989898a838707a408187b10011052e35e86370d32080207fc103029603fc08186bd040255ec9898e1282b7026401c40df8c4a4892000d1e11372000204cc0990382037a0a5c6bd185e080206fc0df0e120e5ca7940df829602643e689a70386) (ReplayFast.packedGroup 6 0x5c6c2805b008a0a6c0568d97019e35c4346868f01f603946d2814d1b1e022c34586890882141c124852501f216342cf82711afa173437c8d928237363c0678d71008a005c6c2829b0026368405a868b0d1a1ed425b8271101a203c07c92570f66360415b87830746045617d87e281cb053425181f51afa05b40d88d6c819f1a3400494fa815b02b4a86868b0d1203946d440ad802e022c9e740a982da03ea022c08b00263c446c580171d82544c022409f810a0d0a022c2c9008a1cdc934873500ae022c04f8df3023638a40c78f03054e08440c88f14813f022c345868d0d1e4a5c07d814d013e371401587fb00f63c1c23d841a813f1a3434780fb01164e840b680c51cee0474714404581161a2c346868f0f1e3c1c2fd940900ca3a7c6e2802d1be63bfc07c929701f6021420d4017802e004c34586890d1e027c0548f7b00a207a40bd804503ba3562022c08b00260114a8980170d161a2404f80a91ef602b40bd85fb0e7a1ecc10f8f110dc21a343478115052e0a4487a831302a63d14704825301f605b474640ad8026027c79740a9845a3cba04fc08b008a005c36f86710dc21b6434780a9013e08b40568271019e43d488682fb065a0c4c18b835502aa3c6475b8e4504f6376c03181810e2a133413c415581161a2c344868d0d1e07a40a9817102aa38a46f9811d01f6058c73b41558d161a24346868f1ab232ac9eb8ea71bd20e9407d81631cd5033e138822d0d161a2406781e90685033e0458f191d6e09cc77c40ad813e08b4054808b00260114a8980170dc202b41d1832d21ea0a4408a8f191d6e3be40178299054a5442056c09f045a02a40458045002e1a2c37086890d1a1a3c06790f506260c5c05681e9022a054c0b8829702be05546558de91d4e0e94a4a816d1cd5057e045868d1be638a4a4a816d023a39da0aac68b0d1217546ac40ad8116015c78c81d30159033e04f822d0116005c37080a9052204540678044822b1a240f48b18819f022c78c8eb7038602b632c8f86813f022c05480450026544c0a58ea301163bfc2fd873f0dfe00bc34586890d1e08046ac81dd2962027c31e84b68153011400b80130116087c0548eff043e088c79b81e90392022ca89811504e20994a6280ad019e0a1c7908dc9053a268a08ac6890d16356436f868d0d1e52ac8f08f25093a0d32067c2510d1e1a24345805103b20dcc132839b10063182056c21f04463cdc34481e91abe504c347868b00a207240ec8ee9053202b41b9831b1c5a07b4344868b1ab216cc17d86df0dc24d446308b4923ee1edc09480bd22ce098c68b815f230a127c2518869027d02b633486710dc21b6434483531e42318423281548153072400b821a808b011410f8d8e808b005c0568da903d21a24345808b1b16004c6d08d5912da1a3c02880b50dc2360405493d703ba0a5c148950921ea3674189849f1b260a740ae4017802e033c30f808b0026011408a80170bce1b847bd81c51f0e17fc7b384591e6e087c0bc4045822a005c0d780450bf217fc7c381c583863adc10f8f36838700bc14f827d296101160458013035e544c10b8115002e179c345868f0c3e3dec7b38459094252ac4888eb7005e234c39a873723ba18aca648f732a123aa477c87a7008a18dc0f041af802e033a0bcc2971d6e542401788d31ee6373c22e4115802e022c30f8f18802f005c0458115043e3bfa00bc08b022a362c0098f110c1a179c74f93070e7a093c36a8016822b04542f3801302f20a7c0d7821f002e022ca8985e710921c0c8ee873f00ca17ec003817b1d7609dc2ff8eac835f05e414f85e7022a004c79781b51e76212438185ff23ba1cfc7938c75000e09da0bcc5e7022a004c344821704321a3c100808b2a261834345817902f606bc12781b50ea61c0c3d7873f056a31d4a048271005a00020dac5e7063106be04595130d1206bc00bc6150c221a3c00b41af8ea61ebc15b83a304b905ee759821f1e5d05e601788d329621cf40ee8da2822b179c346800901161a2c37086890d1e18546ac884923ba363c10f8d8101524f5c21b82971b325424a648d9c8173175c73540a99b02175c6cb401380261a2434580e48027004c04580a90876111422880b91eb236a478c8f6711a61cd48ee811509e6109c41a85e7095a12bc7c088111f0d04562288da90026111405c808b1e32234c39a91dd01521a2434681150b36149208ac43b08a23d9c2228f5907a23e04256842309f6063c72240a9815211446d440cf9b5202b61168d8e815302a42f3808b0cda19a408a843b088a11443038f671eb23c641e880ad0bf61cd439e91dd0f6610942568f81030e033c74941158026114475b40a98db219a405484490caa004c228808b1b523c6475b8f4b1f023e1c056802f053a12c40ef410781163c1c7858e9f0f2e3b02054c013011602a405c84511b523c6475b8f4b015a0a7408385a1097e11ec0328737246a49a47bc8ddb293a3dcc21d87991ecd041e04584511e3236a40098eb7015a02a405c8e9300ca1cf43d98249019f022c78c8f4b0ce21b848d882531df209c4886818d06a902e60508d97007a3602054c435088e004c75b8f4b1ece061c6d4802f01163c6414e86df0d161b8436c868d1d2602a42538f732a120f742468ddb08361e5438a40a99b52022c78c80ad059e07fa009c4450025)))) (q (q (ReplayFast.packedGroup 6 0x3ae477087971f1102a6196805f038e21ec3b5851d0116114c22b812d14660f2c0508b3f09a211e2050c0d502e6096c093408b88a607da03cc1d903e60732037c04900c6463a028d1911455013e3568384808b130c12c8eec805f069c6c8401786c606cc9404013800a5512008c2fb00710036058815c800b005c0068005002208dc017401180260014221930f0dbe1a2c37086d90d121a3479b801101920aa2017c005088611340098045005e3e1a022c013000a110c987844d0d161a2434680110456032403c8de908c237fa017c0051ece3d6475b822b0f2e3b7a006c00d002600143458689005e005c9878453089a01142c685170b3e01bc0b880a10116013c0288e828117022c34586891c523c2c06b85e91abd013e0508005009e38b471b8e3f04561c8c710404f8d121a2c0b8801101ae013c6af85e91ea101be009808b1f0e391478c8f7b1ece016414f84b9016a128437f8130808b005c0178005001a114c22686890d1a1494279818700264c3c04580050dbe1a2c37086890d1a1a3c0228011014201bc7aa8dff1e0e38cc7a884a101f60a7c02c825502fd0286009800501163c747be8f3b1ed602d4250822b29c63b8a037c005011601bc77f822b046e041a037c6890d16004414f80510162013c1218e3680a300147468e871cf612841e885e9046e02e45d6404f80b20a7c00286df0dc21a3434780b104863d8470184a504aa097c07d40458026022c7c38e451e323dec7b38f59053e129402c80b5055a53fa017c44300090036006802f0026022c002844d08863d447858f6b1c6e3d84095829f00b202d40cf848904aa374a017c41d22461a243468525000a113400b86d90dbe16bc017841d00264c3c89186690db211540028689045601e46af8d0f1a261b0c43d876b008a391427d8f80805f004c0458f3b1e5e3cdc7928eff053e02d41214013800a004c11b80cf002e004c027868f000a1a3452880c7019208ac0458453088611340178f591e323adc7bd8edf1c8a39947b3803d016a0a6c0df83d1094244b2017c66d0296004c334800508a611342218cd1002e013c347868d01921a24513868b28260144037852522460284017406f8cda052c0098669000a114c226844319a2005c027868f0d161a2402894130d1a032407d8a2700de0286022813b0ecd01be36c802f1d11013e00280130456052c36f866d0cd21b8436c86890e2a114c221844d19a204cc6af4045800a1134002819700be1a2c33686690d12114c2218cd10022049c0b8402f8026001404586690ce21be4aba810e8027001404586890d1a3bfc0098453088611347978f271e4a02d429284f329fe493440684872759005e22b80048027001400984571e6d004e0458eff001a3cbc2c680050d161a24221844d1e4e3c94391801904423a8c2eb81e91ab1003622980058116004c0068045002e013c0028245049a076430f801901160f347978057053639ec0fa8f33005e0e940c98f20805f1a3c34482010d1a32ac63989dd1942038c34a92bc800b013c344868f0402022c009800d2a26011400b868b0dc21b64346802f053601bc1d1832d07920adc30083730f5e0b0491a92570bf60194002802d0062543c94786a30f6e1f0c18592991cd63794741929701f603e44cd953480df01140098017001a013c017829b0d121a3c100868d0fc60bec0e580a100de02a46558c7313ba071c0718e7c80df1b7c34586e10cd61b64346868f1cd608e474980a729f6379494b80f904e201bc4d295351d0502a617d81cb0536015c34681f524260e9400486890d1e080436f86e10d1a33b451394fb0332069c1768ab91a921edc3df91670e36145c9da8d171a6a130c0a886ef1ad5028617d86891d1a3acc90982391c7e3dec18a80a71e8a0e94655402f8116544c76b8e6f014200bc03287350e7a48143d9877b1d921a2434782010fc60bec18a8e21023a0bfc0868a2702121a5c05f8e54814339bc04586e10db20f2401780650e7e1bfc8eb81931db500be345868d0d1e00a40168031005600bc6f68ecd1b7e3a6407e80fb00c603e462e82fc809f022c009800d2a26011400b868b0d121a3c02780a107460cb41d98601015a3b2414e82b70f5e48d4a048065005a02a2056c29b056e1ebc91a925728120194002802d015a37ec18081831bbd02b6346868f01f6060c0b68db306b63732054c68d0d1e36fc0548dec8143022c0068045002e0394124861f015a02846e594b1053e196477140a188960282072c04f002e1a2c346823901ca3b7c08a82710fc603e405394fb1bd904560278239002e039476f801301160034a89868d0d1e1f8c05394fb1bda03ec0a6816d1b7e00ac6dd940881cb013c0458013001a544c022829b015a0ad43d7923524ae045410540ad8d121a2c0a5833c809f022c0068045002e091400c86890d1e080436f868b0dc21b64346804f055200b46e5863f13ea2862027c68b0d1a1a3c02780fd01f628b40b6827102ae3722006c0cf1ae202b46cb8045002e361414d805b0026368405a868d0d1e4a5c07d814d01ca36940068dad094a046c23d847d091236746b684730a7a4e842938d79016e26c2006c1530026368400b8d8500b6011414d80ad1b2e033c6b8868d0d1e03ec0728da5029a363c33686691b323344250816f102235b46c9816d001a35f20a9c0131b42) (q (ReplayFast.packedGroup 6 0x2104366858b03290076079801701d602144da817300760b8c00d85570a2600742c583a10066523c01c85b103e2024c1e34039860a3cd411e91888067001401d85130da61a1c66086ba803b001436680430dc9005e00e8033003a155c205801b007607dc2288fd1002e13e2019c08526ed007628e801b0a2600cc2c5803b003a16c401c825d240e06ec8414039820600142898039003a006c01985b10aae0d7451389d91d1e102c09f8049076a012c894806f26d1012e260868506aa04a429788271076012a024ca270076102c289807d003616c42c580cb209900e600d85130066162c08180390816554201cc5570c4a01b4543401d800a155c01d801d1d1e00e200ec6dd0076144c0198a6903e2155c205801b027e1c440f486bf10e64674413801d078e018443d872505a6341c57d8d43155e46a450d401d8036040c12b8557081600744ec93690092018c16f955100e101864bb8ac30966125c22d852d21e219945b18a93289227ea019c03b0a3a056c01940438de61a1a019c5a7020600ec2058513144e010caa892e6803700ec019927f0106006a021cb7917ea350468494591559006e03c806100660fb428e840b167e00ec2ab801b06ce010c4cb814901020e3c255923c808700ec019927f0816144c02181f1167e035408182c68087155c01d851d00c2006c019927f025a144c081804318c1006e002803904ba1c4490381bb176e006a030c0050a3a1b3c0308079998200ca02ac1f10871010e6b586011a92556468b4033800a102c59f80d5025a00ec2ab85130066133c367810301121aec021809300aa018c042816d02e645149bb81410aba064c32b94d11dea083c04580950d7201e468b8c05077e414204ac6c303e221cc8ce92c1189a2dec6cf8b2a80f31ae468b8c05020a40d4829903f205a40e411d904280ab010c01d808900f24ddc045836900a9022e32a803904ba079203cc0050086022428e86cf00c301844c94043800a144c01d80890d76040c2058b3f0d9e276400e80a10086554457181f70116291c228923d04ba0be2021d3410112144c205803b0d7602840818b3f13b204b410780d50aae00cc312954d00da07640fc808b030e15740c6819300f202548c781d5008502860028103167e1b3c02485c92aa246e2044c40b0112554459f86250206155c2c3806c812b147401d825d240e03e2044c03b0107056c9194081899e102c59f8557091e0f64081806280c302141b38055827a0d3a025c9ff1a91010e32a86b900862b1c8b98b1c80873e9c83a811d207d00ee28e80050086035403085130aae102c05480a70096071c439919d0eaa148408180552aa200ec03a8063010204fc0418bb713da1c42041c1750402096c3e5883d02c22992040c005020601842058557008600ec096806300aa55440548513014e012c0dd80d5038e21f43a4887b0e4a1dac438910110e6467429082fb08f6149c06491450e221574a308bb70cb60284144817501ae015c8d486b70102020c0d38857075a07ac82d90750dd61f62041ca7314be522451e408181ea165a01dc00500aa010c06a810300c227642898557081602a4053804b038e21ec3928873233a14840fb93690966020452380830d660e7c0678bb701120ca41b082250075020e00281030e222edc2c88174810307dc2058557025a12cc081806113b24da402a80a90086035428980a70096071c43d872510e646740a294e902ea157463f8ae714f5015602a804300c246e4289840b0152029c02580610376010c06a81c710f61dac08184dd08f607dc096843b01023f0c07b81db0052049c8438fe501ca4222040c40b020601844ec855726d2010c00e85130152029c0258521018e53a42c3871128c20dc4134809480ab01840218451237207da021c10300c227642ab840b167e010c2288dd0808700142ab840b070e134c34286810cfa19dc081806113b22cfc9b4813f0a2602a4053804b0a3a06ec12b812d038e21ec3928873233a148402184b308a610ec26681070322063c32c846d0e221b94087857906c2015452382892869010e2ab840b070e19dc59f84972266116402189a101750186049851d0a26102c05480a70096071c43987cf233a1484041855702062db405680cd02ea098462180d503b22cfc1c384d100c21a0434293690102249c10a876f03ad033600282d926ee2edc04287110d66284407f40ad8cfa1b4489480d502e9012e081832d019a012a041c51d0a42020c09f86cf015a1c444379340810702a428981c710f61c9420593411e8e26fc259812d17ca0b1202ac1030816155c0ba826101aa076449380bb01060152087c82112fe1662083c61f25c103e6205907d09ba11ec0fb8fe308a610ec01b8f9d20fe039609b8b7081af001408186cf10be018c024914505ee17240c99326819f040c2058b3f003a1acc2ab80c90b0e044ca21839f29e903262058b3f0206018c2c39144817321bc042808b060902b626786fa8153102c05495510a4248ca054c52125cd010e19882372a9a102c2ab92330152010c59f84d108a63742021c103045608f402180ad011605cc27487a1253502b6002804301aa040caa686b30d9a017c0e3887b0ed621cc8ce803b0646048c08080ad05861722056d3c518ae0e7ca7c40a98cb602a435e832d014e110c22b851d0e2208ac4208f691eb6) (ReplayFast.packedGroup 6 0x24424870323ba1cfc01a8425000e53840328fff0156382c8408fc301be060c7e5816501a500d6024862721c2148c00085210036005c2e580090e061cfc42591e708b210340a690d109e2146c7d98097095a129c03290df21b2000c4e694cf026a41aa00dc00b020600047d981bb01f6420408f9026802f0124000862708b2040c7d98017209607bc813811f0306420200bc049029a0004313852102063ecc080811d193a42040b6929709fa3ffc23d80a30056213ca7040018092040c79880d92102036c8258095204e02a43138523089a148422184f121c2030c8648a51252e4eac868814d07a202dc063906b00e200d47ff803d217202c40528221003217b403a85cb0002317400b82870d8e42bc00d82a11d2a241a052c04920d60f440a6862721c213c429190930bae01d42f385e90cba438a03ac009109621248f391dd29aa10ac04f403d80920f4431390e10466089c84980190bae00f42f681ab1092002201ac0490016040c05486270a46036406d8095204e1484061929714a2031c038906b029a4eac278908100ea02940bf80dd0dba0d8c7af82332a360e848579093006a42fa038c04909e201f42ad89cd166a01c206ec04901b2040c06d8095204e1484061844d093a28843e640db8092146c024800b0206036c813810101b2420406486270a46113422184f121c2003c86490d1034e06946398c7d01c62d3ca76879f0556090a06dc049018a148452840d98092036435683c50206060c0c08187030a0edc86f831d0642086411782bf0cba2a2c29094030db633bc0448e3d170d036602485230092002c1e281bb030605340c08187030a412c83590df217e146c2268443219243441e884fb095a108c20487f90676514a02fc04900be047c19590270a3652da067c51f009103362918048819702a466a40bb8a32012204dc3310091014600582cb0175002e02483370092146c06c800b01960144064809b19ba27cc66a8bc928b22a3204dc0490136146c06c80cb00a2040c06482cb140238c44e1409b8092146c06c800b019e036c04d8beb180e10145ea409b8092036c04d80c900a2146c00582c10546221457e83ef0c7e033206dc04901960144071851b01b2296c7188a98819b032c06c8051019a2aac5f981591a0d03662de804881af189c02440cb8092189c06540d18c460122065c04901960da404d8d830ab61f32028c103161a0124081805116fe188493240cd80924e2c31192dc80a3012406681030192148c5b689ad16ce2d74522819b00a216f459740cf835a0122066c04902061aac9c591f0801f003c5b640cb809219cc74240558b660152064c521009102ee08181bb01ea03ec80b407380921ab403940b996ce2d2c5c3808f165d01ce05c8c7301c638d44ed8073182502e60d388fd19de091c6ca8073184502b66728d0719362ddc4368d5a805f01242788d611942343c2b38247011e1a7462a8bfb0d5a013c36e875b06e600ba053c0a727fa284a053c56d014d02a628d8048814f158c4fc40a18c3a012204fc9cd21bd0266160869f0909024e0c38185290a0222038c09321b1002e29180710a46002a04ad04b02324202049d0df0a5641aa047c56706fa0742045c52708ed022621f813e810704f409f4081828604fa03ec54f027d01e60738b0c80df1b3418f4037806e120a01dc2dd00750026004861280170024037800b246501c600492e68093002402492e72a9e5112037c00928890126004923280234d3c09f40098092002400881c10f990126024800880db0f5c09f4063a28a04fa030c19901b6051a02ac4c722ea1a84433405181ba4bcc733404b9e0204fa024c0111995010e86590c70a5641a2002c00515c500ee0028a16807300140474033800a073a012c00522250076002940a803700149f74017800a0a3a008c5210076144c00d813f002e007428e80330206004493f81e9041e1afc439919d04ae03540ba80d904023d4c7ab8b908023040c01d803303e2007400b851300720264012801101d22caa01cc03b0a26147401981f11d42007400d8103027e102c2ab82af0d8621cc8ce882700c100ce289851d144e007400b801b027e318455c8d49025e345a012c1f100223a845cb8f571655007628e80930aae102c00e8387098204b400b801b027e00ec2898025006602640f88ea10d8621cc438887b104e1f0c3928039041231e46158c1d179d00e66218c8b19f6557c5f340338aae0074019836f068500ce04f878a804b155c205801d070e1304096803b0a26005c00d813f0b160abc01c83690f1602141a181f100a221cc438887b104e4584392802519f62f9c8a98d42804b14bc9aa8592803b005c00d803b0a2600cc2c58093055e00e407980d5002e00ec289801d03e20b1a00ec40b003a0d0c0128557010a078c91e4039874200e2019c0930076056c00d840b003a00940bb8342803b102c00d803b0aae00740fb84511fa2020c205801b003a155c0fb84511fa200ec2899341055e006c289858b002e02e438882bb04de39e200ec01701e203ac01380f3136a00ec171840b0036144c0248033003a0e8406885c522a20ed402a84008067001400d8513010a05cc024816d02ce00ec205807d00661b4c021868701a24d02024c03b02b60b32021c0850076144c00b86bb24fe015493f8342807309744f090c08067))) (q (ReplayFast.packedGroup 6 0x33fc0648a010036335404181a700220344071813b0ece1f9409083ab197604041b994371af5008e0648103004634fa01aceed01d5008e0278a1880430a2c12640118046008400880a9030652dc01a8d9b1995008e092802181ae4d043e680110152045c0118021017a49fc10d84330cba01c2008c011008a07cc5df80110192010402281f3020607642f888fd26f101c60778b10808b004491b80d1265a03841e540418082004406880bd008a02a468c404581520112031c6451a2901160668cff0192335400880d1017a040c07d8a008037040c5b340118152033406480930dce00440818063015a03b4041807d020a0114aac8eef0ace1014a7680df209a01d41b989cd003501165b6808d00e216cc02240ed815a040c06680c901da2db466e80f1957633fa076c093015a03240478cd502061b9c07c40ad819a2fac04980c900322f5408186e7001621b45e44063819a024c4e180d7020626b40318a01141e159c0794093819a040c05480d7017a024c5b6800b1359024e06b80bd1452035c05e80a91a32035c05e8c070192035c05e80ac808302a4041401781ae02f2008c103014202f405480c901e203d400b8041010601f455d8010802f03d407880a901da025c05080170dba1b6c05e8d19180e069c06680c9017a04148178067030e061482690450abe024c056cabb19dd024e08180ad0102024a07ac0f10206032405480ed014202f407a80f719aa03ee5ea80f98122002a07bc1a70206028405e808f0ace164c41d881500163bb45e440f581e2032405480ed014202f4081807d01060064777800a81e302a407680a101e2018c08189ad1402159c4e180f385820df49d98f0912e62232078c0a1017a28a2076c0cd1e8103ae0d3807c81d348d40b440e7805e351205cc185063900be0178a1e800f001c056c9bb0081002e00580b880e7002c039404f801602b2017c00b005d01260278048810f021c02440e5a7a2012206fc00b067101be005806e81bb283402440db878a012206cc00b0529034e005920c818f546c02440c5a7e20122061d20b009102f6278804881631c1402440a58e16012204fc6ad0091025e3548048812b1a9c024408d80163232041c00b18f901f60058c7280eb002c51e40718016322a036c00b0579019e00581ba80c7002c4ee405f80162d2a020c00b169d00f60058ca4805b002c590401980162ec200bc385009100560058c908023002c5da40098d920122003c00b13be473a000c0490016040c28d86270a4613c4003800900d600040c181bb0302061c0c2801100fa018c07e80890d0a30fc9b8802c8003012400485230a36189c2788007020600044d690e1002a437c00c8129007a273c290844d0886005c86490d100223f0c020818909f6412a020c00b13f631f450185d7245100f60248019002a437c291851b0c4e13c400380810a42005a016c0490016189c27880010fbe1d7a00cc049002a437c291851b0c4e13c4003810300c6005c008807d2746022436e867707090056024800b21020024291851b0c4e13c40038001032642fc0c6819120d6412c05e80150fbe0cec09c87730eee20cc3d98019044e1dec85c40158092002c2918627210206440c681930012438479881030d5a1484a8d8303286e113436d86dd2126113c01d90c927461d92004c0490a46146c31384f1000e040c29080092a361b6c36e801521be005c008802d01064e8a016c049002a148c28d862709e2001c29090df002e004400482fb1f6600040c1904b006e409c016882d1462019a01bc0490a42189c28d810313824a5c4ea83e6802b00540c39080802b012401a862709e2146c00482fb0a423ecc8708001020602ac938873523ba481401b89c1252e064432e84332096438c8688109002a36aa01bc0492a361b7436d82fb204e2f3417f904a806b012429185210057040c02840098092002c291851b0c4e13c40038521020600044d68009032642fc3ef801b037603ec8409027131e011c1be80ec803701f41b18081030e2622004c0490c4e002422c90d10a46146c27880070a423ecc000810321be005c00889d5022e409c825802d09f6139c03340178092002c0818001135a189c27885230a3606ec07d9081204e0ee4140898f0ace260a004c0490016148c28d862709e2001c2908fb3000210dc864803100ce1cd43a68009070a19dc33c86750d520e2486c83d3002e437c03684a900fa11a49b281bb03f6420200bc0490016189c27885230a3600040c990bf00821f7c37194268013012400580011f66148c28d862709e2001c21b90c90062019c39a808d001206440c9904b217e1f7c0c6833b20d602f409c40098092146c31380011f6610dc864803100ce1cf436a90e1001206d41c4400980921b6c00085230a36189c2788007086e4324290849700da1a049b29162800f0004053809e8003002c024810300023ecc28d86270a46001c00b81bb030e053400490df0306412c64e816302da41ac7ff8521086e02f401592972192538421980370e6a1aa486c808d070a04d47df8984802f012408180011f66420408f832b00be409c0c485212a36031407d86db0dba4e8a003c04921a2189c87080070bd2438c2f384f10cb900260008fb3014602ac7ff9081030605b464e40078092148c00086270a42006c868845921c23ecc00b85cb081a) (q (ReplayFast.packedGroup 6 0x3c40488d18800b032404a80b1019a000c05480170022005400d801d22de46741a0800519b9007606482c1010601f477684c3003d006e0018019019a000c00d8bea802b0324008801701520334001810316da00540168b251646069c00e9198802b040c0668b6d0022005c0548014803b206c40a87491076462c2ae8b93018500560648b5d16ce4bc402f40118192005c00a80a9019a040c06a800f0042008c1658b6700be0074008402381920084081800300f2011a010c0c9002e000c0718bc90192005c071807d019a040c00780d5002a02a41658cd5003a0a0a00bc0c9020626b400180a9140227cc4e184c30d4a38c416082cb0042279c31e80171431007606d804a802b032405480030206007400a89ad140227cc4e18e310596008606e8bbe802b02a400a401f810e204a00ac0c9000603340818014803b032400180a9019a040c5be8015803a020c03e805f0032498c00a401d819203340018103003a33740028b6c803b032408180b1012a069c00d814f19aa21145b3401b8192000c08180b1012a2cbc4228bc8802f0cd4aa8922507de06a2008cc091675003600680030c8a2ffa006c00d0c8a1d02006c01f0022016c010801d0b660b0432786510d360df400d8c89001a005c3f2886509ee02a4031401180420074160864f0ca2007c8a189810021008631f801d803a007e322803c803b19142f386e7003a007c511808f276e275c067826c803b0b043db87bb0f8600748a1401f944634549db851304d9007634d86510c9e007402d85ef040e007c644837d05821f9c44583ab0752397c15881bd042644943f9864104fa09fc17387bd0f6e178427b80c103424fa48e4917f03fa131426583f5007e079a00fc37d0f8a1d848ce87e725fd0076322803d0c8a00740548d14803b0b04322864f0ca20072006ce75001a3c2200ec37d1446259c721801b8ec21f9c00bc3ab001a0ea2008c5b305820df434d809906121f243b087130fce17d41d4805d0019002616088891116223c8ce87610e920ba4a348c888003028400080cd00cd00160788bea8003004472080010012001401240119a3a4d02002c0010136025c366867b00de061403b83e32615000e04d8001802e0334000801104320284001856f1379000e008800104320284001824b2a5e0284008818f022201b4a8e842d148d000e000802f00220324050844300921b6c36e89c10432041c5e69466800302a401c80270036035c00288ab00b2006c013801f01ae00141868011007222ac01080c70dba027c17d81030002008c08e92710e6a481408682ff021202dc00180c1017e00741b9875b06461ce48cd80e6803b006c013801f01ae00141868011007222ac17d8021023a49c439a9205064a0bfc0868103135a031c36e86db019200ac560814d2746273c7bf80810abe015427140018022031c36e86db0da6007c01c80c9013e040c000822728ce0c7400e818b274600ba000c4530002006c01380d7000a013432a804f0c7e074a002c0d7000a110c110865d01de039a010c0d7003e009c00d8029004200142298a810001001600880c70dba1b6c369809f1342007c01c80c90036172c081802b196e3e3c101808505e600149d040218022031c36e86db0da6035c00f80c90036172c10e82330c6600bc008809f020632dc7c78021006500a618680b301560004229802384523eda00fc039004e004404f80c900360bec0818067030e197405c814d01ae031c369801f044e01b40c2881f043a0604138803b1156013c02c8023087612fc1d7847b117a021407e8029006201fc01b8745014648747d78fb51f3613ec75e403180623ff201bc07b0f261d14155923500ca3eaa018d0010bae3f9a011c011004e006c01c80d7013e02e400f821d1156016406386db0302061c1db80890cba013c0c286d3103e00ec190806d1db2089c0008459006e0e243308043056600c40578065004648d40858570803f019c0088039013e007c02082dd030a0c8200fc011018e1b7436d80d7007219740c38067004e032400d85cb0206007c94b8181030a01142298443060600044558059009a02d402783af053e074c0b5827110124df423d84b6809f43a486785d7212d013685e90b70bae423a022c011018e1b6c0c380670dba0edc044809f030a1d6c0be86d301ae093c0198287117a008c25f808b0ae20ccc78680010cc2010c4ce829d0946015c01880e900c9010600880c701ae027c4e4806b049e060417740398306062401780110192040c06386db0dba181436d8a84804f004406481030896012436d86dd004e07bc5e68050804f004422580490dba1b6c0648103004e13ac61f8bcb005500be064802a804f004422681b7013e006c2e580390022027c225844d1342006c2e5802f049e014c01383ff199500be0648011013e112c22689a1088a00dc02486dd0db6040c017804d0f160142017c06d088a032400d85cb0056396c6654023814e273c83690c1067e42c200dc0410036008c08180c901a201440178045013a27cc5148a230b9e1e7c1f784b3177e3d1c74e40458022034402486dd0192040c0228b871ace01cc0ec863919250116022807d007a19142e340458ace004404f8103048e069c6ca859306e620ec194881518463bb459d40418036008c507810316da0324068819d03b242b45f6401b8046) (ReplayFast.packedGroup 4 0xd7000600045df40038002000c511954f1d39000eabd80018206000c06480070016038c0028cef0192002c00380e300fa00445e48001198e032a000c0c9000e002c071807d00124a0c0068ce9000206e4411918109620b0449d82cb01aa1f143b0919d0f9e1f9c173917f07560ea400781a3053e02ec0ae8cd5154a454c0258c2280230324005800701c601f41be8bc8801702a40088005019a2db417d800a8023000c59740078022000c0818b2f0192040c0088b5d002e02ec08180030022001400a8b7f000e2e1c9d88013020a466440991010f86458437683070a02190c10292528027005c05d810300222d9a003c0a5000e004c5864017800a000c008810316da02a40054015820617c4008c0150022000c00c40158022005400b800317d5005e00b80a90022000c5ea801b2afa553c752401b95a2006c52d80e51c6a2e7200dce6722d6018200bc011002d0056008801701520054008886d00062f5200bc0c900062f2200ac011000a000c60340118192004403e82c126120fbc06c955101a5004606480050022005400b888319ba02ec66a4017819200140088cee802b03248b787bf0e361dac3db87c3020a557c6448c250242048c6138a91006a01a41b180c519b900468b787bf0e363bb40548005019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40067 : (runProg 6 (evenMask 217) (s40067,get4 s40067 0) p40067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h79 h84 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40067 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z6999 u28 28),(R u1 Z4 1)⟩,⟨Z910,(R (R (R Z4873 u56 56) u76 76) u120 120),Z910,Z910⟩,⟨(R u100 Z1740 100),(R Z5504 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2660,Z6140,Z2660,Z2660⟩⟩,⟨⟨Z291,Z3868,(R Z7448 u28 28),Z291⟩,⟨(R u54 Z1095 54),Z5002,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1928,Z5625,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z6316,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R (R Z4359 u56 56) u120 120),Z493,Z493⟩,⟨Z1358,(R Z5288 u117 117),Z1358,Z1358⟩,⟨(R Z2213 u44 44),Z5800,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3261,(R Z6496 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4743 u76 76),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1566,(R Z5413 u117 117),Z1566,Z1566⟩,⟨(R u79 Z2437 79),Z5974,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3456,Z6702,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7108 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R Z4897 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1782,(R Z5547 u117 117),Z1782,Z1782⟩,⟨(R u100 Z2706 100),Z6182,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4023 u76 76),(R Z7590 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1141 7),(R Z5038 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6360,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4437,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1390,Z5314,Z1390,Z1390⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5821,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3325,(R Z6534 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z774,(R Z4785 u76 76),Z774,Z774⟩,⟨(R Z1601 u87 87),Z5430,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2489,Z6010,Z2489,Z2489⟩,⟨Z3506,Z6791,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7238 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1015 84),Z4946,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5568 u117 117),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6216,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4099,(R Z7738 u28 28),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),Z5198,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R (R Z5735 u56 56) u120 120),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6406,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z632,Z4587,Z632,Z632⟩,⟨(R (R Z1469 u30 30) u61 61),Z5342,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2342,Z5841,Z2342,Z2342⟩,⟨Z3372,Z6576,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4809 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1652,Z5464,Z1652,Z1652⟩,⟨(R u121 Z2541 121),Z6052,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z6888,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,Z7337,(R Z162 u20 20)⟩,⟨Z1047,Z4968,Z1047,Z1047⟩,⟨Z1876,(R (R Z5584 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u57 Z2940 57),Z6276,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z455,Z4275,(R Z7761 u28 28),Z455⟩,⟨(R u121 Z1280 121),Z5241,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5774,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6444,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4687,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5381,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2403,(R (R Z5867 u56 56) u120 120),Z2403,Z2403⟩,⟨Z3427,Z6634,Z3427,Z3427⟩⟩,⟨⟨(R Z887 u20 20),(R Z4837 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5484 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z6104,Z2610,Z2610⟩,⟨Z3613,Z6926,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,Z7024,(R u1 Z10 1)⟩,⟨Z935,(R Z4882 u76 76),Z935,Z935⟩,⟨Z1746,Z5508,Z1746,Z1746⟩,⟨Z2664,Z6150,Z2664,Z2664⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3882,Z7472,(R (R Z295 u69 69) u72 72)⟩,⟨Z1110,Z5015,Z1110,Z1110⟩,⟨Z1937,Z5631,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6324,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4383,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1363 u28 28),Z5298,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2222 108),Z5805,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3294 126),Z6504,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4747 u76 76) u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1578 u15 15),Z5417,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u79 Z2446 79),Z5984,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3471,Z6712,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z35,Z3737,(R Z7134 u28 28),Z35⟩,⟨(R u84 Z1003 84),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1790 u36 36),Z5551,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u54 Z2720 54),Z6190,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u7 Z338 7),Z4055,(R Z7595 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5043 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R Z5649 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6368,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R Z4455 u117 117),Z599,Z599⟩,⟨Z1421,Z5320,Z1421,Z1421⟩,⟨Z2308,(R (R Z5825 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3331,(R Z6544 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z778,(R Z4793 u76 76),Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5435,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2498 108),Z6022,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3524,(R Z6829 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R Z7250 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),Z4951,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1857 100),Z5572,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2838,Z6232,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),Z4191,(R Z7743 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1250 57),Z5208,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2097 57),(R (R Z5744 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3116 108),Z6414,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z644,Z4615,Z644,Z644⟩,⟨(R Z1473 u61 61),(R Z5348 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2377 126),(R (R Z5850 u56 56) u120 120),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z6592,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z840 65),(R Z4816 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1656,(R (R Z5470 u56 56) u120 120),Z1656,Z1656⟩,⟨(R Z2556 u117 117),(R Z6062 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3577,Z6892,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3839,(R Z7354 u28 28),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z4972,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1893,(R (R Z5605 u56 56) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6292,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z472,(R (R Z4301 u56 56) u120 120),(R Z7768 u28 28),Z472⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5246,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2166 108),(R (R Z5780 u56 56) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3231,(R Z6454 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z686,(R (R (R Z4711 u56 56) u117 117) u120 120),Z686,Z686⟩,⟨(R u126 Z1542 126),(R (R Z5394 u56 56) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2409,(R Z5871 u117 117),Z2409,Z2409⟩,⟨Z3434,Z6648,Z3434,Z3434⟩⟩,⟨⟨Z895,(R Z4857 u76 76),Z895,Z895⟩,⟨(R u65 Z1703 65),(R Z5490 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6114,Z2619,Z2619⟩,⟨Z3618,Z6953,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,Z7051,(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R Z4887 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1753 100),(R Z5517 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6164,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3975 u76 76),Z7520,(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),Z5020,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,(R (R Z5635 u56 56) u120 120),Z1957,Z1957⟩,⟨Z3018,Z6340,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z531 79),(R Z4405 u117 117),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1369,(R (R Z5304 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u108 Z2269 108),Z5809,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3315 u120 120),Z6514,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4768 u76 76),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1583,Z5422,Z1583,Z1583⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5992 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3488,Z6746,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,Z7193,(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z4928,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1805,Z5558,Z1805,Z1805⟩,⟨(R u54 Z2729 54),Z6200,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4067,(R Z7649 u28 28),(R u7 Z342 7)⟩,⟨Z1196,(R Z5047 u117 117),Z1196,Z1196⟩,⟨(R u7 Z1997 7),Z5710,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3056 121),Z6380,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z618,Z4547,Z618,Z618⟩,⟨(R u84 Z1429 84),Z5326,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,(R Z6552 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z783 u15 15),(R Z4798 u76 76),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1637,(R (R Z5440 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2507,Z6032,Z2507,Z2507⟩,⟨Z3548,(R Z6842 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R Z7256 u28 28),(R u65 Z70 65)⟩,⟨Z1023,Z4958,Z1023,Z1023⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5576,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2843,Z6244,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z430 65),Z4219,(R Z7749 u28 28),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R Z5219 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R (R Z5751 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6422,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,(R (R Z4639 u56 56) u120 120),Z654,Z654⟩,⟨Z1490,Z5367,Z1490,Z1490⟩,⟨(R u126 Z2386 126),(R (R Z5854 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,Z6602,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z849 65),(R Z4825 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),Z5476,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z6072,Z2570,Z2570⟩,⟨Z3593,Z6896,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R Z7401 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4981,Z1076,Z1076⟩,⟨Z1902,(R Z5613 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2953 121),Z6300,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z484,Z4315,Z484,Z484⟩,⟨Z1328,Z5266,Z1328,Z1328⟩,⟨Z2187,Z5790,Z2187,Z2187⟩,⟨(R (R Z3235 u61 61) u64 64),Z6468,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z693,(R (R Z4727 u56 56) u120 120),Z693,Z693⟩,⟨Z1547,Z5402,Z1547,Z1547⟩,⟨Z2418,Z5958,Z2418,Z2418⟩,⟨Z3443,Z6664,Z3443,Z3443⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4864 u76 76) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1729,(R Z5495 u117 117),Z1729,Z1729⟩,⟨Z2632,Z6124,Z2632,Z2632⟩,⟨Z3633,Z6973,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7073,(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,Z5534,Z1758,Z1758⟩,⟨(R u100 Z2695 100),Z6174,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z309 7),(R Z3999 u76 76),(R Z7568 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5026 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1974 u118 118),(R Z5639 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3022 57),Z6350,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,Z4415,Z547,Z547⟩,⟨Z1379,(R (R Z5310 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u108 Z2274 108),(R (R Z5815 u56 56) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3320,Z6526,Z3320,Z3320⟩⟩,⟨⟨Z770,(R Z4775 u76 76),Z770,Z770⟩,⟨(R u79 Z1591 79),Z5426,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6002,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3500,Z6762,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7214,(R u1 Z43 1)⟩,⟨(R u84 Z1011 84),Z4937,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1848 100),(R Z5562 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6208,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4089,(R Z7692 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5054 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R (R Z2055 u36 36) u56 56),Z5719,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z3060 121),Z6396,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z625 u15 15),Z4567,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1443 u76 76),Z5333,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2325,Z5837,Z2325,Z2325⟩,⟨Z3353,(R Z6564 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z800,(R Z4804 u76 76),Z800,Z800⟩,⟨Z1641,Z5459,Z1641,Z1641⟩,⟨(R u57 Z2518 57),Z6042,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z6884,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3808,(R Z7297 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,(R Z4962 u117 117),Z1034,Z1034⟩,⟨(R u100 Z1867 100),Z5580,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),Z6260,(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z451,Z4247,(R Z7754 u28 28),Z451⟩,⟨(R u121 Z1274 121),(R Z5231 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z5766,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6432,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z674 u46 46),Z4667,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1498,Z5376,Z1498,Z1498⟩,⟨(R u126 Z2393 126),(R (R Z5860 u56 56) u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,Z6622,Z3412,Z3412⟩⟩,⟨⟨Z864,(R Z4832 u76 76),Z864,Z864⟩,⟨(R u1 Z1678 1),Z5480,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u58 58),Z6092,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3608,Z6911,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z268,Z3862,Z7435,Z268⟩,⟨Z1082,(R Z4987 u117 117),Z1082,Z1082⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5619,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2957 121),Z6308,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4339,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1340,Z5277,Z1340,Z1340⟩,⟨Z2204,Z5795,Z2204,Z2204⟩,⟨Z3257,Z6486,Z3257,Z3257⟩⟩,⟨⟨Z701,(R Z4737 u76 76),Z701,Z701⟩,⟨Z1557,Z5406,Z1557,Z1557⟩,⟨Z2428,Z5966,Z2428,Z2428⟩,⟨Z3451,Z6680,Z3451,Z3451⟩⟩,⟨⟨(R u84 Z906 84),(R Z4869 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1735 u36 36),(R Z5499 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2649,(R Z6132 u28 28),Z2649,Z2649⟩,⟨Z3644,Z6990,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7003,(R u1 Z5 1)⟩,⟨Z915,(R Z4875 u76 76),Z915,Z915⟩,⟨(R u100 Z1741 100),(R Z5505 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2661,Z6142,Z2661,Z2661⟩⟩,⟨⟨Z292,Z3875,(R Z7450 u28 28),Z292⟩,⟨Z1103,(R (R Z5009 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1931,(R Z5628 u117 117),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6318,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z497,Z4367,Z497,Z497⟩,⟨Z1360,(R (R Z5289 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2214 u44 44),Z5802,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3263,Z6498,Z3263,Z3263⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4744 u76 76),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1571,(R Z5414 u117 117),Z1571,Z1571⟩,⟨Z2439,Z5976,Z2439,Z2439⟩,⟨Z3458,Z6704,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7118 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z1000 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1787 u36 36),(R (R Z5548 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2707 84),Z6184,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4027 u76 76),(R Z7591 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z6362 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4439,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1391,Z5317,Z1391,Z1391⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5822,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3326,(R Z6536 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z775,(R Z4786 u76 76),Z775,Z775⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R u108 Z2491 108),Z6012,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3517,(R Z6796 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,Z7247,(R u65 Z63 65)⟩,⟨(R u84 Z1016 84),(R Z4948 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5569 u56 56) u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2825,Z6224,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4111 u56 56) u120 120),(R Z7739 u28 28),(R u1 Z404 1)⟩,⟨(R u57 Z1242 57),(R Z5204 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),(R Z5739 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6408,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z635,Z4591,Z635,Z635⟩,⟨(R (R Z1470 u30 30) u61 61),Z5343,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2344,Z5842,Z2344,Z2344⟩,⟨Z3373,Z6580,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1653,Z5466,Z1653,Z1653⟩,⟨(R u121 Z2542 121),Z6056,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3833,Z7338,(R Z163 u36 36)⟩,⟨Z1049,Z4969,Z1049,Z1049⟩,⟨Z1879,(R (R Z5585 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u57 Z2941 57),Z6284,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,Z4279,(R Z7762 u28 28),Z456⟩,⟨Z1282,(R Z5243 u117 117),Z1282,Z1282⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5775 u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3209 126),Z6446,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z679,(R (R Z4697 u56 56) u120 120),Z679,Z679⟩,⟨(R u126 Z1536 126),Z5384,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,⟨Z3428,Z6636,Z3428,Z3428⟩⟩,⟨⟨(R u84 Z891 84),(R Z4850 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R (R Z5485 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u118 118),Z6108,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3614,(R Z6936 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3690,Z7025,(R u1 Z11 1)⟩,⟨(R Z938 u20 20),(R Z4883 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1749 100),Z5512,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2665,Z6152,Z2665,Z2665⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3883,(R Z7491 u28 28),(R (R Z296 u69 69) u72 72)⟩,⟨Z1114,(R Z5017 u117 117),Z1114,Z1114⟩,⟨(R u54 Z1940 54),Z5632,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6328,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z515 u15 15),Z4387,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1364 u28 28),(R Z5299 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2224 108),Z5806,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3302 126),Z6506,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R Z1579 u15 15),Z5418,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2448 u103 103),Z5986,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3472,Z6713,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R Z7135 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),Z4921,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1791,Z5553,Z1791,Z1791⟩,⟨(R u54 Z2722 54),Z6192,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4057,(R Z7596 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),Z6370,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z605,(R (R Z4459 u56 56) u120 120),Z605,Z605⟩,⟨(R u84 Z1422 84),Z5321,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z5827,Z2310,Z2310⟩,⟨Z3333,(R Z6546 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z779 u15 15),(R (R Z4795 u76 76) u117 117),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5436,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2499 108),Z6024,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3545,(R Z6839 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R Z7252 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1020 84),Z4952,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5573 u117 117),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2839,Z6234,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z422 65),Z4195,(R Z7745 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1251 57),Z5209,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3119,Z6416,Z3119,Z3119⟩⟩,⟨⟨(R Z650 u69 69),Z4619,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1479,(R (R Z5349 u56 56) u120 120),Z1479,Z1479⟩,⟨(R u126 Z2380 126),(R (R Z5851 u56 56) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z6594,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z843 65),(R Z4819 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1657,Z5472,Z1657,Z1657⟩,⟨Z2560,(R Z6064 u28 28),Z2560,Z2560⟩,⟨Z3579,Z6893,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3840,(R Z7357 u28 28),(R u100 (R u84 Z183 84) 100)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z4975 u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z1894,Z5608,Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6294,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z473,(R (R Z4303 u56 56) u120 120),Z7824,Z473⟩,⟨(R (R Z1312 u28 28) u58 58),Z5262,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z687,(R Z4715 u117 117),Z687,Z687⟩,⟨(R u126 Z1544 126),Z5397,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,(R (R Z5872 u56 56) u120 120),Z2412,Z2412⟩,⟨Z3437,Z6650,Z3437,Z3437⟩⟩,⟨⟨Z897,(R Z4861 u76 76),Z897,Z897⟩,⟨(R u65 Z1704 65),(R (R Z5491 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6116,Z2620,Z2620⟩,⟨Z3619,Z6957,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z7053,(R u1 Z15 1)⟩,⟨Z943,(R Z4888 u76 76),Z943,Z943⟩,⟨(R u100 Z1754 100),(R (R Z5518 u56 56) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6168,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z303 7),(R Z3983 u76 76),(R Z7526 u28 28),(R u7 Z303 7)⟩,⟨(R Z1126 u118 118),Z5023,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1959,Z5636,Z1959,Z1959⟩,⟨(R u57 Z3019 57),Z6342,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z535,(R Z4407 u117 117),Z535,Z535⟩,⟨Z1372,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5810,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3317,Z6516,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4769 u76 76),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R u79 Z1585 79),Z5423,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5994,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3489,(R Z6754 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3754,Z7200,(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z4929,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5559,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2735,Z6202,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z4071,(R Z7650 u28 28),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R (R Z5048 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2030,Z5711,Z2030,Z2030⟩,⟨(R u121 Z3057 121),Z6382,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z620 u15 15),Z4551,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u84 Z1431 84),Z5327,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5834 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,(R Z6558 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z787 79),(R Z4799 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1638,Z5441,Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z6034,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z6843 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,Z7264,(R u65 Z71 65)⟩,⟨Z1025,Z4959,Z1025,Z1025⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5577 u117 117),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2849 u56 56),Z6248,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z436,Z4221,(R Z7751 u28 28),Z436⟩,⟨(R u121 Z1268 121),Z5221,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z5755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),Z6424,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z657,Z4647,Z657,Z657⟩,⟨Z1495,(R Z5369 u117 117),Z1495,Z1495⟩,⟨(R u126 Z2388 126),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,Z6608,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),(R Z4828 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z5477 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2572 54),Z6074,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3594,Z6898,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R Z7413 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z4982,Z1077,Z1077⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z5614 u56 56) u120 120),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2954 121),Z6302,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z485,Z4319,Z485,Z485⟩,⟨Z1336,Z5271,Z1336,Z1336⟩,⟨Z2189,(R Z5792 u117 117),Z2189,Z2189⟩,⟨Z3244,Z6472,Z3244,Z3244⟩⟩,⟨⟨Z695,(R Z4734 u76 76),Z695,Z695⟩,⟨Z1553,Z5403,Z1553,Z1553⟩,⟨(R Z2423 u15 15),Z5960,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3445,Z6666,Z3445,Z3445⟩⟩,⟨⟨(R u84 Z903 84),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1730,(R (R Z5496 u56 56) u120 120),Z1730,Z1730⟩,⟨Z2635,Z6126,Z2635,Z2635⟩,⟨Z3635,Z6976,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7076,(R u65 Z21 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z4893 u76 76),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1763,(R Z5538 u117 117),Z1763,Z1763⟩,⟨(R u84 Z2696 84),Z6176,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4011 u76 76),(R Z7578 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),Z5029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u118 118),(R (R Z5640 u56 56) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z6352,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z548,Z4419,Z548,Z548⟩,⟨Z1384,(R (R Z5311 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5816,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3321,Z6528,Z3321,Z3321⟩⟩,⟨⟨Z771,(R (R Z4780 u76 76) u117 117),Z771,Z771⟩,⟨Z1592,(R Z5427 u117 117),Z1592,Z1592⟩,⟨(R u108 Z2485 108),Z6004,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3501,(R Z6769 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R Z7217 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1012 84),Z4938,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5563 u56 56) u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6210,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4091,(R Z7694 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1219 84),(R (R Z5055 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z5722 u56 56) u120 120),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3069,Z6398,Z3069,Z3069⟩⟩,⟨⟨(R u79 Z628 79),(R (R Z4577 u56 56) u120 120),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1447,(R (R Z5337 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨Z3355,(R Z6566 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z4806 u76 76),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1646,(R (R Z5461 u56 56) u120 120),Z1646,Z1646⟩,⟨(R u57 Z2522 57),Z6044,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,Z6885,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,Z7306,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R (R Z4963 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1871,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1871,Z1871⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),Z6264,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z452,Z4255,(R Z7756 u28 28),Z452⟩,⟨(R u121 Z1276 121),Z5234,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z5768,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),Z6438,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4671,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1499,(R Z5378 u117 117),Z1499,Z1499⟩,⟨(R u126 Z2394 126),(R (R Z5861 u56 56) u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,Z6624,Z3413,Z3413⟩⟩,⟨⟨Z873,(R (R Z4834 u76 76) u117 117),Z873,Z873⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,Z6094,Z2590,Z2590⟩,⟨Z3609,Z6915,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z269,Z3863,(R Z7444 u28 28),Z269⟩,⟨Z1088,(R (R Z4988 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1924,(R Z5621 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R Z6310 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z489 u76 76),Z4343,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨Z2207,Z5796,Z2207,Z2207⟩,⟨Z3258,Z6488,Z3258,Z3258⟩⟩,⟨⟨Z702,(R Z4738 u76 76),Z702,Z702⟩,⟨Z1558,Z5407,Z1558,Z1558⟩,⟨Z2430,Z5968,Z2430,Z2430⟩,⟨Z3452,Z6682,Z3452,Z3452⟩⟩,⟨⟨Z907,(R Z4870 u76 76),Z907,Z907⟩,⟨(R Z1736 u36 36),(R (R Z5500 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2651,Z6134,Z2651,Z2651⟩,⟨Z3645,(R Z6992 u28 28),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7010,(R u1 Z6 1)⟩,⟨Z917,(R (R Z4879 u76 76) u117 117),Z917,Z917⟩,⟨Z1743,(R (R Z5506 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2662,Z6144,Z2662,Z2662⟩⟩,⟨⟨Z293,Z3880,(R Z7451 u28 28),Z293⟩,⟨Z1105,Z5011,Z1105,Z1105⟩,⟨(R u54 Z1934 54),(R (R Z5629 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2963 121),Z6320,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z503,Z4371,Z503,Z503⟩,⟨Z1361,Z5292,Z1361,Z1361⟩,⟨(R u108 Z2219 108),(R Z5803 u117 117),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3291 126),Z6500,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4745 u76 76),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1574 u15 15),(R (R Z5415 u56 56) u120 120),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u79 Z2440 79),Z5978,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3469,Z6708,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R Z7128 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R (R Z4900 u76 76) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1788 u36 36),Z5549,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6186,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7592 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5041,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z6364 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4443,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1392,Z5318,Z1392,Z1392⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5823,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3327,(R Z6538 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z776,(R Z4791 u76 76),Z776,Z776⟩,⟨Z1614,Z5433,Z1614,Z1614⟩,⟨Z2495,Z6018,Z2495,Z2495⟩,⟨Z3519,(R Z6808 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R Z7248 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5570,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2836,Z6226,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z415 65),Z4115,(R Z7740 u28 28),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5205 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R (R Z5740 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6410 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4595,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5345,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2345,(R (R Z5844 u56 56) u120 120),Z2345,Z2345⟩,⟨Z3375,Z6582,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z823 1),(R Z4812 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1654,Z5467,Z1654,Z1654⟩,⟨(R u121 Z2547 121),Z6058,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6890,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3835,Z7340,(R (R Z164 u20 20) u36 36)⟩,⟨Z1054,Z4970,Z1054,Z1054⟩,⟨Z1885,Z5586,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6286,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z459,Z4283,(R Z7766 u28 28),Z459⟩,⟨Z1288,(R (R Z5244 u56 56) u120 120),Z1288,Z1288⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5776 u56 56) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6448,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z680,(R (R Z4699 u56 56) u120 120),Z680,Z680⟩,⟨(R u126 Z1539 126),Z5385,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2406,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2406,Z2406⟩,⟨Z3430,Z6644,Z3430,Z3430⟩⟩,⟨⟨(R u84 Z892 84),(R Z4853 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),Z5487,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u118 118),Z6110,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3615,Z6944,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7026,(R u1 Z12 1)⟩,⟨(R Z940 u20 20),(R (R Z4885 u76 76) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1750 100),Z5513,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2666,Z6160,Z2666,Z2666⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3885,Z7510,(R (R Z297 u69 69) u72 72)⟩,⟨Z1116,(R (R Z5018 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1951,Z5633,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6330,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4389,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1365 u28 28),(R (R Z5300 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2225 108),(R Z5807 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3303 126),Z6508,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4749 u76 76),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1580,Z5420,Z1580,Z1580⟩,⟨Z2454,Z5988,Z2454,Z2454⟩,⟨Z3475,Z6725,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7187,(R u1 Z37 1)⟩,⟨(R u84 Z1005 84),Z4924,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1794 100),(R Z5555 u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u54 Z2723 54),(R Z6194 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z340 7),Z4059,Z7641,(R u7 Z340 7)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨(R u7 Z1995 7),(R (R Z5651 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z6374,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z606,Z4467,Z606,Z606⟩,⟨(R u84 Z1425 84),(R Z5323 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5829 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3334,(R Z6548 u28 28),Z3334,Z3334⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4796 u56 56) u76 76) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2500,Z6026,Z2500,Z2500⟩,⟨Z3546,(R Z6840 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R Z7254 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1021 84),Z4953,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5574 u56 56) u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2840,Z6236,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z427 65),Z4199,(R Z7746 u28 28),(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),Z5217,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2112 121),(R Z5748 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6418,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z652,Z4623,Z652,Z652⟩,⟨Z1485,Z5350,Z1485,Z1485⟩,⟨(R u126 Z2382 126),Z5852,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,Z6596,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4822 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1658,Z5473,Z1658,Z1658⟩,⟨(R u54 Z2561 54),Z6066,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3589,Z6894,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3841,(R Z7359 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z4976 u56 56) u120 120),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1895,Z5609,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6296,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,Z4307,Z7826,Z476⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5264 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2175 108),(R (R Z5786 u56 56) u120 120),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6460,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z689,(R (R Z4721 u56 56) u120 120),Z689,Z689⟩,⟨(R u126 Z1545 126),(R (R Z5400 u56 56) u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2413,Z5954,Z2413,Z2413⟩,⟨Z3439,Z6652,Z3439,Z3439⟩⟩,⟨⟨Z899,(R Z4862 u76 76),Z899,Z899⟩,⟨Z1706,Z5493,Z1706,Z1706⟩,⟨Z2623,Z6118,Z2623,Z2623⟩,⟨Z3620,(R Z6961 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,Z7062,(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R Z4889 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1755,Z5519,Z1755,Z1755⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6170,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3991 u76 76),(R Z7528 u28 28),(R u7 Z305 7)⟩,⟨(R Z1127 u118 118),Z5024,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1963,Z5637,Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z6344,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4409 u56 56) u120 120),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1373,(R Z5308 u117 117),Z1373,Z1373⟩,⟨(R u108 Z2271 108),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3318,Z6522,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4771 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1586,Z5424,Z1586,Z1586⟩,⟨(R (R Z2478 u46 46) u64 64),Z5996,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3491,Z6757,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7201,(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),(R Z4933 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u100 Z1845 100),Z5560,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2745 u61 61),Z6204,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4083,Z7676,(R u7 Z344 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5050,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2052 u36 36),(R (R Z5714 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3058 121),Z6392,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z621 u15 15),Z4555,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u84 Z1435 84),Z5330,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2321 u61 61),(R (R Z5835 u56 56) u120 120),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,(R Z6560 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z788 79),(R Z4800 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1639,Z5442,Z1639,Z1639⟩,⟨(R u57 Z2512 57),Z6036,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z6845 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z87,Z3805,Z7292,Z87⟩,⟨Z1027,Z4960,Z1027,Z1027⟩,⟨(R u100 Z1863 100),(R (R Z5578 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u120 120),Z6252,(R (R (R Z2872 u103 103) u117 117) u120 120),(R (R (R Z2872 u103 103) u117 117) u120 120)⟩⟩,⟨⟨Z440,Z4227,(R Z7752 u28 28),Z440⟩,⟨(R u121 Z1270 121),Z5222,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R (R Z5758 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),Z6428,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,Z4651,Z663,Z663⟩,⟨Z1496,(R (R Z5370 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u126 Z2390 126),(R Z5858 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z6610,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),(R Z4829 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R (R Z5478 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2573 54),Z6076,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3595,Z6899,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z247,Z3860,Z7433,Z247⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5615,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2955 121),Z6304,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,Z4331,Z486,Z486⟩,⟨Z1337,(R Z5273 u117 117),Z1337,Z1337⟩,⟨Z2200,(R (R Z5793 u56 56) u120 120),Z2200,Z2200⟩,⟨Z3245,Z6476,Z3245,Z3245⟩⟩,⟨⟨Z699,(R Z4735 u76 76),Z699,Z699⟩,⟨Z1554,(R Z5404 u117 117),Z1554,Z1554⟩,⟨(R Z2425 u15 15),Z5962,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3446,Z6668,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z904 84),(R Z4866 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1733 u36 36),Z5497,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2637,Z6128,Z2637,Z2637⟩,⟨Z3641,Z6980,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7080,(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R (R Z4894 u76 76) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u84 Z2701 84),Z6178,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4015 u76 76),(R Z7588 u28 28),(R u7 Z313 7)⟩,⟨(R u7 Z1137 7),Z5035,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1976 u118 118),Z5642,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),Z6356,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z551,Z4431,Z551,Z551⟩,⟨Z1388,Z5312,Z1388,Z1388⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5817,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3322,Z6530,Z3322,Z3322⟩⟩,⟨⟨Z772,(R (R (R Z4781 u56 56) u76 76) u120 120),Z772,Z772⟩,⟨(R u79 Z1595 79),(R (R Z5428 u56 56) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u108 Z2486 108),Z6006,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3503,(R Z6783 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,Z7225,(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z4939,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1850 100),Z5564,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6212,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4093,(R Z7695 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),Z5195,(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u100 Z2067 100),(R (R Z5729 u56 56) u120 120),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z629 79),(R (R Z4579 u56 56) u120 120),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1458,Z5338,Z1458,Z1458⟩,⟨Z2336,(R Z5839 u117 117),Z2336,Z2336⟩,⟨Z3357,(R Z6568 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z4807 u76 76),Z811,Z811⟩,⟨Z1649,Z5462,Z1649,Z1649⟩,⟨(R u57 Z2524 57),Z6048,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,Z6886,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R Z7322 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z4965,Z1044,Z1044⟩,⟨Z1873,(R Z5582 u117 117),Z1873,Z1873⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),Z6268,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z453,Z4263,(R Z7757 u28 28),Z453⟩,⟨(R u121 Z1277 121),Z5238,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,(R (R Z5771 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3203 126),Z6440,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4681 u56 56) u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R (R Z5379 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2401,Z2401⟩,⟨Z3422,Z6628,Z3422,Z3422⟩⟩,⟨⟨Z882,(R (R (R Z4835 u56 56) u76 76) u120 120),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5482,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u118 118),Z6100,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3610,Z6920,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z270,Z3864,(R Z7445 u28 28),Z270⟩,⟨(R u54 Z1089 54),Z4989,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1925,(R (R Z5622 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u121 Z2959 121),(R Z6312 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4353 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1353,(R (R Z5282 u56 56) u120 120),Z1353,Z1353⟩,⟨(R Z2210 u44 44),(R Z5798 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3259,Z6492,Z3259,Z3259⟩⟩,⟨⟨Z703,(R Z4741 u76 76),Z703,Z703⟩,⟨Z1560,(R (R Z5409 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u79 Z2431 79),Z5970,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3454,Z6686,Z3454,Z3454⟩⟩,⟨⟨Z908,(R Z4871 u76 76),Z908,Z908⟩,⟨(R Z1738 u36 36),Z5501,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2656,Z6136,Z2656,Z2656⟩,⟨Z3647,(R Z6993 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,Z7016,(R u1 Z7 1)⟩,⟨Z932,(R (R (R Z4880 u56 56) u76 76) u120 120),Z932,Z932⟩,⟨Z1744,(R (R Z5507 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2663,Z6148,Z2663,Z2663⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3881,Z7466,(R (R Z294 u69 69) u72 72)⟩,⟨Z1108,Z5014,Z1108,Z1108⟩,⟨(R u54 Z1936 54),Z5630,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2964 121),Z6322,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z509,Z4377,Z509,Z509⟩,⟨(R Z1362 u28 28),(R (R Z5295 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 Z2220 108),(R (R Z5804 u56 56) u120 120),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3293 126),Z6502,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4746 u76 76),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1577 u15 15),(R (R Z5416 u56 56) u120 120),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u79 Z2443 79),Z5980,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3470,Z6710,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3735,(R Z7132 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1002 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1789 u36 36),Z5550,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6188,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4047 u76 76),(R Z7594 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5042,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R Z5648 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3045 121),Z6366,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4453 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1393,Z5319,Z1393,Z1393⟩,⟨Z2295,(R Z5824 u117 117),Z2295,Z2295⟩,⟨Z3328,(R Z6542 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z777,(R Z4792 u76 76),Z777,Z777⟩,⟨(R (R Z1627 u28 28) u30 30),Z5434,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u108 Z2497 108),Z6020,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3521,Z6828,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R Z7249 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1018 84),Z4950,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z1856 100),Z5571,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2837,Z6228,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),Z4119,(R Z7742 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5741,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u108 Z3103 108),(R Z6412 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z4611 u56 56) u120 120),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5346,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2346,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2346,Z2346⟩,⟨Z3376,Z6584,Z3376,Z3376⟩⟩,⟨⟨Z833,(R Z4813 u76 76),Z833,Z833⟩,⟨Z1655,(R Z5469 u117 117),Z1655,Z1655⟩,⟨(R u121 Z2548 121),Z6060,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,(R Z6891 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3837,Z7341,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1070 u69 69) u87 87),Z4971,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1888,Z5602,Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6288,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,Z4291,(R Z7767 u28 28),Z461⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5778,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3211,Z6452,Z3211,Z3211⟩⟩,⟨⟨Z683,(R (R (R Z4709 u56 56) u117 117) u120 120),Z683,Z683⟩,⟨(R u126 Z1541 126),(R (R Z5387 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2407,Z2407⟩,⟨Z3433,Z6646,Z3433,Z3433⟩⟩,⟨⟨(R u84 Z894 84),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),Z5488,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6112,Z2613,Z2613⟩,⟨Z3616,(R Z6949 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,(R Z7043 u28 28),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1752 100),Z5515,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2668,Z6162,Z2668,Z2668⟩⟩,⟨⟨(R Z298 u69 69),Z3886,(R Z7512 u28 28),(R Z298 u69 69)⟩,⟨Z1119,Z5019,Z1119,Z1119⟩,⟨Z1954,(R Z5634 u117 117),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6332,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z519 u15 15),Z4391,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1366 u28 28),Z5301,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2241,(R (R Z5808 u56 56) u120 120),Z2241,Z2241⟩,⟨(R u126 Z3306 126),Z6512,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4750 u76 76),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u79 Z1582 79),Z5421,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2463,(R Z5990 u28 28),Z2463,Z2463⟩,⟨Z3486,(R Z6738 u28 28),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R Z7192 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1006 84),Z4927,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1799 100),(R (R Z5556 u56 56) u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u54 Z2725 54),(R Z6196 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨(R u7 Z341 7),Z4063,(R Z7647 u28 28),(R u7 Z341 7)⟩,⟨Z1184,Z5046,Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z5652,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),Z6376,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z609,(R (R Z4543 u56 56) u120 120),Z609,Z609⟩,⟨Z1427,(R (R Z5324 u56 56) u120 120),Z1427,Z1427⟩,⟨(R (R Z2318 u46 46) u61 61),Z5831,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,(R Z6550 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z782 u15 15),(R Z4797 u76 76),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1634,(R Z5439 u117 117),Z1634,Z1634⟩,⟨Z2504,Z6028,Z2504,Z2504⟩,⟨Z3547,(R Z6841 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R Z7255 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z1022 84),Z4956,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1860 100),Z5575,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2842,Z6240,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),Z4215,(R Z7747 u28 28),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),(R Z5218 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2115 121),(R (R Z5750 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6420,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,(R Z4635 u117 117),Z653,Z653⟩,⟨Z1487,Z5351,Z1487,Z1487⟩,⟨(R u126 Z2384 126),(R Z5853 u117 117),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z6600,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1659,Z5475,Z1659,Z1659⟩,⟨Z2564,Z6068,Z2564,Z2564⟩,⟨Z3591,Z6895,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R Z7360 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z4978,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z1897,Z5611,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6298,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z483,Z4311,Z7831,Z483⟩,⟨Z1322,(R (R Z5265 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u108 Z2177 108),(R (R Z5787 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6464,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z692,(R (R Z4723 u56 56) u120 120),Z692,Z692⟩,⟨(R u126 Z1546 126),Z5401,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,Z5956,Z2415,Z2415⟩,⟨Z3441,Z6656,Z3441,Z3441⟩⟩,⟨⟨(R u84 Z901 84),(R Z4863 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,Z5494,Z1712,Z1712⟩,⟨Z2626,Z6120,Z2626,Z2626⟩,⟨Z3632,Z6965,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z7072 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z947 84),(R (R Z4890 u76 76) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1756,Z5520,Z1756,Z1756⟩,⟨Z2694,Z6172,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),(R Z3995 u76 76),(R Z7530 u28 28),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R Z5025 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1971 u118 118),Z5638,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3021 57),Z6348,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4411 u56 56) u120 120),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1375,(R Z5309 u117 117),Z1375,Z1375⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z5814 u56 56) u120 120),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3319,Z6524,Z3319,Z3319⟩⟩,⟨⟨Z758,(R Z4774 u76 76),Z758,Z758⟩,⟨(R u79 Z1589 79),Z5425,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5998,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3498,Z6759,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R Z7205 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R Z4934 u56 56) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5561,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6206,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z387,Z4087,(R Z7689 u28 28),Z387⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2053 u36 36) u56 56),Z5716,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z3059 121),Z6394,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z623 u15 15),Z4559,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u84 Z1438 84),Z5332,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2323,(R (R Z5836 u56 56) u120 120),Z2323,Z2323⟩,⟨Z3352,(R Z6562 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z794 79),(R Z4803 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1640,Z5456,Z1640,Z1640⟩,⟨(R u57 Z2516 57),Z6040,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3563,(R Z6846 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3806,Z7295,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4961,Z1032,Z1032⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5579,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z6256 u28 28),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z443,(R (R Z4243 u56 56) u120 120),(R Z7753 u28 28),Z443⟩,⟨(R u121 Z1271 121),Z5227,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R (R Z5765 u56 56) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3199 126),Z6430,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4663 u56 56) u120 120),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1497,Z5375,Z1497,Z1497⟩,⟨(R u126 Z2391 126),(R Z5859 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z6620,Z3390,Z3390⟩⟩,⟨⟨Z859,(R Z4831 u76 76),Z859,Z859⟩,⟨(R u1 Z1677 1),Z5479,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,Z6080,Z2576,Z2576⟩,⟨Z3596,Z6900,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R Z7434 u28 28),Z267⟩,⟨(R u54 Z1080 54),Z4985,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5616,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z6306,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4335,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1339,(R (R Z5274 u56 56) u120 120),Z1339,Z1339⟩,⟨Z2202,Z5794,Z2202,Z2202⟩,⟨Z3246,Z6484,Z3246,Z3246⟩⟩,⟨⟨Z700,(R Z4736 u76 76),Z700,Z700⟩,⟨Z1555,(R (R Z5405 u56 56) u120 120),Z1555,Z1555⟩,⟨(R Z2427 u15 15),Z5964,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3447,Z6672,Z3447,Z3447⟩⟩,⟨⟨(R u84 Z905 84),(R Z4867 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1734 u36 36),Z5498,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2645,(R Z6130 u28 28),Z2645,Z2645⟩,⟨Z3642,Z6986,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7097 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1779,Z5545,Z1779,Z1779⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6180,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4019 u76 76),(R Z7589 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),Z5036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z5643 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6358,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z557,Z4435,Z557,Z557⟩,⟨Z1389,Z5313,Z1389,Z1389⟩,⟨(R u108 Z2280 108),(R (R Z5820 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3324,Z6532,Z3324,Z3324⟩⟩,⟨⟨Z773,(R Z4784 u76 76),Z773,Z773⟩,⟨(R u79 Z1598 79),Z5429,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u108 Z2487 108),Z6008,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3505,Z6784,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z61,Z3762,Z7237,Z61⟩,⟨(R u84 Z1014 84),Z4945,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1851 100),Z5565,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6214,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z401 1),Z4095,(R Z7736 u28 28),(R u1 Z401 1)⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5731,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6404,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z631,Z4583,Z631,Z631⟩,⟨Z1461,Z5339,Z1461,Z1461⟩,⟨Z2339,(R (R Z5840 u56 56) u120 120),Z2339,Z2339⟩,⟨Z3359,Z6572,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R Z4808 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z5463,Z1650,Z1650⟩,⟨(R u121 Z2535 121),Z6050,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z6887,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z141,Z3824,(R Z7333 u28 28),Z141⟩,⟨Z1046,Z4966,Z1046,Z1046⟩,⟨Z1874,(R Z5583 u117 117),Z1874,Z1874⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6272,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩⟩,⟨⟨Z454,Z4271,(R Z7760 u28 28),Z454⟩,⟨(R u121 Z1279 121),Z5240,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5773,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6442,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4683 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5380,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2402,(R (R Z5866 u56 56) u120 120),Z2402,Z2402⟩,⟨Z3425,Z6632,Z3425,Z3425⟩⟩,⟨⟨Z884,(R Z4836 u76 76),Z884,Z884⟩,⟨(R u65 Z1694 65),Z5483,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u118 118),Z6102,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3611,Z6923,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z272,Z3866,(R Z7446 u28 28),Z272⟩,⟨(R u54 Z1092 54),Z4990,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u54 Z1927 54),Z5624,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2960 121),Z6314,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4355 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1355,Z5284,Z1355,Z1355⟩,⟨(R Z2212 u44 44),(R (R Z5799 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3260,(R Z6494 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z704,(R Z4742 u76 76),Z704,Z704⟩,⟨Z1564,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1564,Z1564⟩,⟨Z2433,Z5972,Z2433,Z2433⟩,⟨Z3455,Z6688,Z3455,Z3455⟩⟩,⟨⟨Z909,(R (R Z4872 u76 76) u117 117),Z909,Z909⟩,⟨(R u100 Z1739 100),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2658,Z6138,Z2658,Z2658⟩,⟨Z3649,(R Z6996 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40067 ok40067)
