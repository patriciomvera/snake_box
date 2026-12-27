import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s36262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178773) (lf 57349) (lf 57349)) (node (lf 10805829783) (lf 126450682986507) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 9150566939844758159404) (lf 106115691421857) (lf 106115691421857)) (node (lf 52232909840411) (lf 16443621486) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 10268778629) (lf 3440961) (lf 10268778629) (lf 10268778629)) (node (lf 11611185285) (lf 8855247886883911794712) (lf 11611185285) (lf 11611185285)) (node (lf 8486466157489772093574) (lf 8043744286519220420662) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 13208400242012121219142) (lf 6493992581253686394892) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 6936768500368374268044) (lf 1035922479140667420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376005711) (lf 8412697187890150195264) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 6494019608349008805910) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7896026205551489900678) (lf 125353386082332) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 128649974677532) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 8486511197877514797142) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 7453376409769309945894) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 1008926172627337306) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6644359235) (lf 8043645206227906461748) (lf 6644359235) (lf 6644359235)) (node (lf 12913153249393488019486) (lf 82472499068936) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 9887580933094851559428) (lf 3195211) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12282355879) (lf 7896071238244798824472) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 8855464076158700388406) (lf 13490512069) (lf 13490512069)) (node (lf 16712081639) (lf 108861046964236) (lf 16712081639) (lf 16712081639))) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1116991671687872540) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1035937872303784008) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723713616) (lf 6272631660065350516762) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10330573015638421438472) (lf 963869285364187188) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1098981675319459988) (lf 1026943867054456860) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 972895731106496662) (lf 8855491117547673960538) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16577847487) (lf 108864402407486) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 774702701744455704) (lf 1335331) (lf 1335331)) (node (lf 55530236715013) (lf 8043744285419708792884) (lf 55530236715013) (lf 55530236715013)) (node (lf 140752589553824) (lf 107761266884616) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1187975) (lf 3490133) (lf 1187975) (lf 1187975)) (node (lf 58827831877675) (lf 1053925882802634776) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 136347495596090) (lf 14027399305) (lf 14027399305)) (node (lf 1630363545429098538) (lf 7010483405318030360596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980732527781374738436) (lf 810731504870522904) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62125695672337) (lf 117653516009500) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948497) (lf 8855491107652069310536) (lf 16174948497) (lf 16174948497)) (node (lf 974899) (lf 6272631663363885400096) (lf 974899) (lf 974899))) (node (node (lf 972865490711117960) (lf 9328820282) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220062870) (lf 7379517379178834346028) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287332425) (lf 1103489669972656136) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162371) (lf 130855843250256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3473717) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 7379472332187444281368) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687883331) (lf 8486367065097252634678) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442819) (lf 7010429357724455305228) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731789) (lf 3375461) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 9150593950447406153752) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 9150485886046581620800) (lf 14027415749) (lf 14027415749)) (node (lf 1974509) (lf 9932881940) (lf 1974509) (lf 1974509))) (node (node (lf 84022336846697872777953286) (lf 3892543495) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174817457) (lf 1080969471201902620) (lf 16174817457) (lf 16174817457)) (node (lf 14430134467) (lf 1053965465221333076) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 7969786163542802956324) (lf 2040053) (lf 2040053))) (node (node (lf 1946378253) (lf 1008916276754251848) (lf 1946378253) (lf 1946378253)) (node (lf 34638576148511) (lf 981879282807242796) (lf 34638576148511) (lf 34638576148511)) (node (lf 119311441666201) (lf 16442982432) (lf 119311441666201) (lf 119311441666201)) (lf 3227913)))) (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 131948912214027) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 819754093865517108) (lf 141300197630113) (lf 141300197630113)) (node (lf 14698496154) (lf 1103492972668338246) (lf 14698496154) (lf 14698496154))) (node (node (lf 13490135177) (lf 3178821) (lf 13490135177) (lf 13490135177)) (node (lf 125906229502117) (lf 7896026202248525037592) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 8855401025763917086774) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007367) (lf 738667311011233804) (lf 15504007367) (lf 15504007367))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 8707709974640019669132) (lf 819754091852234780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 8486511185782886891584) (lf 7449731147) (lf 7449731147)) (node (lf 16175194319) (lf 107762206408726) (lf 16175194319) (lf 16175194319))) (node (node (lf 13745439023113) (lf 126450682527755) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 1008923970718318620) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 8486529212276024311894) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161176) (lf 104465013653546) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1597575) (lf 3244321) (lf 1597575) (lf 1597575)) (node (lf 123705863954585) (lf 1080983766665396314) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 8855301945472603127860) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 87970057289736) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11610988677) (lf 3342667) (lf 11610988677) (lf 11610988677)) (node (lf 8486322024707295297670) (lf 8855301930079440338968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614601) (lf 105558753935418) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892553) (lf 130851279847436) (lf 1892553) (lf 1892553))) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 100061195714588) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473473078771728) (lf 8043744296414825070664) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194321) (lf 7305658335394219212826) (lf 16175194321) (lf 16175194321))) (node (node (lf 88520954929289) (lf 100061195714571) (lf 88520954929289) (lf 88520954929289)) (node (lf 65424633159703) (lf 1117015860944044060) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 8634103170363527299168) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17181819070) (lf 114362363281476) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 3422871587) (lf 864774695634042904) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565910645915652) (lf 8265123228703135580212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181475939) (lf 118756383326216) (lf 7181475939) (lf 7181475939))) (node (node (lf 1302667) (lf 3178841) (lf 1302667) (lf 1302667)) (node (lf 96218878664867) (lf 8265105198911463276568) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175256455500754599946) (lf 1026940568519524410) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962027) (lf 6493992585651732906004) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516071190661) (lf 83571944095768) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678096) (lf 126450682773532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906933904) (lf 1035945568885194836) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1666396739890462770) (lf 108862389141536) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590831888008332066826) (lf 136348770959418) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 8486322023603420708908) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 1103500665089097736) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 7969885260326791331908) (lf 3260675) (lf 3260675)))) (node (node (node (lf 319495) (lf 3408183) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 8264916047727113371672) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 8043681236124437119030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 55531981545509) (lf 6493929530858903093260) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3288473609) (lf 3506533) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 9150620972045170425880) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513093) (lf 1026926274868314176) (lf 15906513093) (lf 15906513093)) (node (lf 1941677) (lf 882786897133862932) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546408279781031942) (lf 109960223064092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 981894675969933340) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 1053967664244621396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 118758262374436) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302559) (lf 117653516222475) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1053936877918912556) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930329) (lf 1103490771497566246) (lf 136904298930329) (lf 136904298930329)) (lf 3178765)))) (node (node (node (node (lf 548875) (lf 3293463) (lf 548875) (lf 548875)) (node (lf 35736342749209) (lf 981902375571374166) (lf 35736342749209) (lf 35736342749209)) (node (lf 1153027620231053472) (lf 8855256909476329340980) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 745501) (lf 5903588682303826657288) (lf 745501) (lf 745501))) (node (node (lf 352267) (lf 3162439) (lf 352267) (lf 352267)) (node (lf 30239724199971) (lf 8855256894083166552088) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964745) (lf 8855419040162426601526) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 7969759128750899150860) (lf 16577781959) (lf 16577781959))) (node (node (lf 1812127763) (lf 3539313) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 98961684070428) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 8855473088855513284672) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994799) (lf 118757322850326) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 48929945346057) (lf 94567328809004) (lf 48929945346057) (lf 48929945346057)) (node (lf 103915996995749) (lf 1080981565829988380) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511405016791359471638) (lf 8412724223781565628506) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1153058410315284696) (lf 118758665027626) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 1080987063388209159) (lf 123708011454617) (lf 123708011454617)) (node (lf 14161633475) (lf 963869282075836468) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7231862342004387381256) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647185) (lf 3260753) (lf 647185) (lf 647185)) (node (lf 1450151) (lf 8043681219631762702360) (lf 1450151) (lf 1450151)) (node (lf 119311039013061) (lf 1008916274136809530) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876169) (lf 7231799298206673846292) (lf 1876169) (lf 1876169))) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 1026920777309929500) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 9150548940839411433544) (lf 16174948559) (lf 16174948559)) (node (lf 16175177905) (lf 111061009776666) (lf 16175177905) (lf 16175177905))) (node (node (lf 119307817394325) (lf 981884783653765174) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642841255) (lf 1117018059967332380) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882133) (lf 9150666049822886068324) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105569) (lf 111063962566726) (lf 2105569) (lf 2105569)))) (node (node (node (lf 10000343173) (lf 3522861) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 981868287690506264) (lf 15235063971) (lf 15235063971)) (node (lf 13490495621) (lf 100061195747382) (lf 13490495621) (lf 13490495621)) (node (lf 7181459491) (lf 7674728314962298044424) (lf 7181459491) (lf 7181459491))) (node (node (lf 1433735) (lf 3342681) (lf 1433735) (lf 1433735)) (node (lf 783720904639398026) (lf 8855401009271242670104) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698537163) (lf 1035951066443415610) (lf 14698537163) (lf 14698537163)) (node (lf 1071986469458493610) (lf 6494019607249497178132) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 810731505810817156) (lf 981868290710913048) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686383) (lf 900825483422728220) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 1008926169741606996) (lf 5704933395) (lf 5704933395)) (node (lf 2007219) (lf 10738188320) (lf 2007219) (lf 2007219))) (node (node (lf 119857371897994) (lf 963875879145439243) (lf 119857371897994) (lf 119857371897994)) (node (lf 12685058221) (lf 981879282807029804) (lf 12685058221) (lf 12685058221)) (node (lf 66526963769369) (lf 1103500665894404116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3350935) (lf 8781587038866296668234) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 10773348927599370608674) (lf 7084360455804573614104) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 118210990497987) (lf 963870381587464246) (lf 118210990497987) (lf 118210990497987)) (node (lf 1603336999258325028) (lf 6272586616372495335436) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 94561892663324) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756332376260) (lf 1116998268757901376) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856929839) (lf 972858889681436692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615985504407) (lf 9328820252) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 1053952271081603100) (lf 3557187603) (lf 3557187603)) (node (lf 46734814781461) (lf 1080990361923141716) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798647) (lf 104464745218086) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 119856096297044) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 8265105209906579554348) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1117012018962432152) (lf 1103496269726875696) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1080981567373705302) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 1080962874132086836) (lf 5033730115) (lf 5033730115)) (node (lf 1567305452923551772) (lf 76974940848136) (lf 1567305452923551772) (lf 1567305452923551772))) (node (node (lf 1400971) (lf 3293511) (lf 1400971) (lf 1400971)) (node (lf 10847144907794593103878) (lf 963853888912834584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852041) (lf 8855446061760190873654) (lf 48933703852041) (lf 48933703852041)) (node (lf 135805189808295) (lf 7969786150348663422988) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 1026919677798285340) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 963880277192114248) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 891795195900248086) (lf 16040911023) (lf 16040911023))) (node (node (lf 48930482233353) (lf 1080958477897957420) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098981675319574692) (lf 1035947767908483100) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311441649815) (lf 9150593986731289870426) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007277) (lf 118759067680816) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1089541) (lf 3211559) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079192) (lf 1053968765702455398) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734143692867) (lf 1035926877187506228) (lf 46734143692867) (lf 46734143692867)) (node (lf 141302345375905) (lf 6494019600652427411464) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647199) (lf 3277139) (lf 647199) (lf 647199)) (node (lf 1351817) (lf 981868287690965016) (lf 1351817) (lf 1351817)) (node (lf 119310502109321) (lf 125351037141050) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664420122824) (lf 7010456383720266088468) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 46732801155093) (lf 117656804573195) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 1116992771199516700) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948553) (lf 8634085142770878251080) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 7969849208440028119066) (lf 16174948529) (lf 16174948529))) (node (node (lf 7969714099905612644488) (lf 1080963973643681803) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 1117021358502264860) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348761) (lf 1103472077786349576) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018049) (lf 130855172161606) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 1053925882802176024) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 864791189650931766) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789603) (lf 7969885227341442498568) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695919) (lf 3277151) (lf 1695919) (lf 1695919)) (node (lf 1053937981793255562) (lf 8486484142194890063896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772377291) (lf 900825484228100160) (lf 15772377291) (lf 15772377291)) (node (lf 15906726117) (lf 108861583835156) (lf 15906726117) (lf 15906726117))) (node (node (lf 47830433718291) (lf 94567328481308) (lf 47830433718291) (lf 47830433718291)) (node (lf 16174686381) (lf 1008911876090232860) (lf 16174686381) (lf 16174686381)) (node (lf 6107586627) (lf 1080983764853276756) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 7969759141945038684196) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236557) (lf 109960223162440) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 7896107278036934131756) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048137830297449857048) (lf 1103492969447112726) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3547567))) (node (node (node (lf 79791760533807327459983364) (lf 3309887) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148056227) (lf 8043591147639215128600) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 1035927976699134006) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 6493974566855176880140) (lf 15369543845) (lf 15369543845))) (node (node (lf 14026940557) (lf 3441003) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511117) (lf 963864884028997660) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756332327052) (lf 8486466149786613104704) (lf 129756332327052) (lf 129756332327052)) (node (lf 61030076833839) (lf 87970996813846) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 118209782210711) (lf 119852807454731) (lf 118209782210711) (lf 118209782210711)) (node (lf 12282405043) (lf 119852807913500) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 1117024657037197396) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 114360350015526) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228112407) (lf 123154631229524) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 8265123224305089069100) (lf 175926223028256) (lf 175926223028256)) (node (lf 6376087579) (lf 16443326538) (lf 6376087579) (lf 6376087579)) (lf 3244303))))) (node (node (node (node (node (lf 90117) (lf 3195157) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 126453166162004) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 8412724198492798189612) (lf 106115691323553) (lf 106115691323553)) (node (lf 120410684874907) (lf 1103490773510832196) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 13490004101) (lf 3473729) (lf 13490004101) (lf 13490004101)) (node (lf 15369347237) (lf 9150395792063801491480) (lf 15369347237) (lf 15369347237)) (node (lf 8486466157489704943750) (lf 8265105215404137693238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012121219110) (lf 90169349013516) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 8707709976289488486564) (lf 1053936877918584860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449747535) (lf 8855419045659984740416) (lf 7449747535) (lf 7449747535)) (node (lf 16175194347) (lf 93468555034646) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551422750854) (lf 125351036682251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 819754100241744018) (lf 131948912214044) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106488855) (lf 8634085150467459645526) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 8781541983078813581350) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 1026940568519524359) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 8265006135112823734324) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297))) (node (node (lf 9887652990688889487364) (lf 3244363) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503581351) (lf 8412580072309605793816) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 8855473083357955145782) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128777) (lf 114358605185036) (lf 16175128777) (lf 16175128777))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 100059450884124) (lf 11879702699) (lf 11879702699)) (node (lf 62127843385361) (lf 1053952271081701448) (lf 62127843385361) (lf 62127843385361)) (node (lf 202317723713584) (lf 6493992588950267789338) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 88520954929301) (lf 1116991672695062580) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 1035951066443415580) (lf 1499191) (lf 1499191)) (node (lf 1108004270019068054) (lf 9150639022727563657306) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17181884654) (lf 114361960628286) (lf 17181884654) (lf 17181884654)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 810731499300290584) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021381) (lf 8265105214304626065460) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214162190496) (lf 108860778528776) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 1302673) (lf 3539285) (lf 1302673) (lf 1302673)) (node (lf 58827831894059) (lf 1080947480969510936) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564270217) (lf 1008923970718318650) (lf 14564270217) (lf 14564270217)) (node (lf 1630361895557480490) (lf 7231844334202947633172) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 83418980840614172431630340) (lf 810731505138958360) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62126769446929) (lf 119852807700508) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 981902372551442516) (lf 132506252353737) (lf 132506252353737)) (node (lf 811091) (lf 91270202834976) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 119856096297018) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 819749695819005996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 1103490769484300296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3187075) (lf 14496284760) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1105927) (lf 1105927)) (node (lf 55528357404707) (lf 774702704428941336) (lf 55528357404707) (lf 55528357404707)) (node (lf 56630687948871) (lf 8855301946572114755638) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442787) (lf 666609716973174796) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473613) (lf 3391845) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 8486529178191163850776) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513099) (lf 963875879145603136) (lf 15906513099) (lf 15906513099)) (node (lf 16175177901) (lf 130851816718356) (lf 16175177901) (lf 16175177901))) (node (node (lf 84023517438318590189256710) (lf 9328607260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 1116998268757737500) (lf 16174686353) (lf 16174686353)) (node (lf 14430134419) (lf 1080987063388209236) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 107763145932836) (lf 2007269) (lf 2007269))) (node (node (lf 18143888187405) (lf 1080973871060746312) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 1008900880974118956) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136903762043033) (lf 1103500666699710496) (lf 136903762043033) (lf 136903762043033)) (lf 3260681)))) (node (node (node (node (lf 548871) (lf 3211543) (lf 548871) (lf 548871)) (node (lf 855771900802187414) (lf 131950724382804) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 869299194305052832) (lf 7896026217641687826484) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 120410617757850) (lf 1103500669249847366) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565637) (lf 8264961083723387158552) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 9150548930943806783542) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 91268860657676) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488437388) (lf 98959939239964) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989319) (lf 8634085138372831739968) (lf 6375989319) (lf 6375989319)) (node (lf 16175194287) (lf 108861718052886) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945346069) (lf 128649974218763) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856916) (lf 1026938369496236060) (lf 169328347856916) (lf 169328347856916)) (node (lf 65427317907479) (lf 8634112172065223917654) (lf 65427317907479) (lf 65427317907479)) (node (lf 25233924214) (lf 107763548586026) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1204363) (lf 3277089) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 1117012563684425818) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 900818887158333492) (lf 13624729795) (lf 13624729795)) (node (lf 6510288977) (lf 6272631650169745866760) (lf 6510288977) (lf 6510288977))) (node (node (lf 774698310208405636) (lf 3178833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879637157) (lf 9150449835259330035736) (lf 11879637157) (lf 11879637157)) (node (lf 14564270279) (lf 1080969471201902650) (lf 14564270279) (lf 14564270279)) (node (lf 16175112393) (lf 7305766414088694906892) (lf 16175112393) (lf 16175112393))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 963870381587218460) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 8265105225299742343240) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 7305676349792728727578) (lf 16175194289) (lf 16175194289))) (node (node (lf 119307817394327) (lf 100064886947894) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437512784544503578662) (lf 1035953265466703900) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1777753) (lf 8855473106447699329120) (lf 1777753) (lf 1777753)) (node (lf 16510730430) (lf 118760409858116) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 3422904355) (lf 900803493189877784) (lf 3422904355) (lf 3422904355)) (node (lf 13490495683) (lf 8486484157588052852788) (lf 13490495683) (lf 13490495683)) (node (lf 6778806339) (lf 9127575560) (lf 6778806339) (lf 6778806339))) (node (node (lf 1433739) (lf 3211609) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 8412679151501408124952) (lf 129204361732267) (lf 129204361732267)) (node (lf 12175328513094792527882) (lf 1080983764853276730) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411765419) (lf 90169885884436) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 810731505810817156) (lf 83568521052171) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11879702701) (lf 128649974464540) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1053959967663112276) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 111061412429856) (lf 2023669) (lf 2023669))) (node (node (lf 120407194820755) (lf 105562445086784) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414162721943142426) (lf 8633895976193365557292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426865689) (lf 16442818572) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293443) (lf 891820484667686980) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3473719) (lf 581639) (lf 581639)) (node (lf 55528357404677) (lf 8486276976612030644248) (lf 55528357404677) (lf 55528357404677)) (node (lf 98531217821735768226848774) (lf 8265042165009354391606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 195719848542276) (lf 82472767504396) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 5435957257) (lf 3539301) (lf 5435957257) (lf 5435957257)) (node (lf 103915728511147) (lf 9150666008041444212760) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027366541) (lf 1035933474257272896) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 891794096388620308) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301523) (lf 5637373959) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 1008916274136809500) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369429) (lf 1080989262411497556) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147479) (lf 93469628776486) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214846491) (lf 117657073008724) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 1080958476085788716) (lf 12953575583) (lf 12953575583)) (node (lf 1117015867454570696) (lf 16443064362) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3195149)))) (node (node (node (node (lf 286739) (lf 3326231) (lf 286739) (lf 286739)) (node (lf 53330676293663) (lf 1008923973335646294) (lf 53330676293663) (lf 53330676293663)) (node (lf 1153027620096835744) (lf 98961684119604) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 794709) (lf 6051162634893771505672) (lf 794709) (lf 794709))) (node (node (lf 614411) (lf 3211591) (lf 614411) (lf 614411)) (node (lf 56628540137507) (lf 9150404799263056248856) (lf 56628540137507) (lf 56628540137507)) (node (lf 48933703852101) (lf 9150566945342316298294) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 96766418878476) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422740499) (lf 3359091) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 963869282075574300) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 8855491103254022799424) (lf 14027448519) (lf 14027448519)) (node (lf 16040943823) (lf 10067099670) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 981879286095626284) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996995733) (lf 1117010363385823260) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441748167) (lf 8486511200076538052698) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105589) (lf 107763951239216) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1597587) (lf 3260709) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 1117015860944044039) (lf 123708011454609) (lf 123708011454609)) (node (lf 15235375299) (lf 981883680853753908) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 7305649318299359805448) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 253963) (lf 3293521) (lf 253963) (lf 253963)) (node (lf 1368201) (lf 8265042148516679974936) (lf 1368201) (lf 1368201)) (node (lf 14027399365) (lf 117653516222522) (lf 14027399365) (lf 14027399365)) (node (lf 2040049) (lf 675621314274443284) (lf 2040049) (lf 2040049))) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 1035927976698888220) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573321) (lf 8265123239698251857992) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 114359544709146) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119307280490633) (lf 1026920779659116598) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841239) (lf 1080990361923141660) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106603545) (lf 9150639029324633423974) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105537) (lf 114362497499206) (lf 2105537) (lf 2105537)))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 1008889885857382424) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 1026920777309962294) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 7969876220142187741192) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 3178845) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 9150548914451132366872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772278987) (lf 1053965465221333050) (lf 15772278987) (lf 15772278987)) (node (lf 1062978719843958954) (lf 93468420816916) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 98966046916740) (lf 1008889888475185176) (lf 98966046916740) (lf 98966046916740)) (node (lf 132504104607919) (lf 105558753935388) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107619411) (lf 1026940568519524436) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 91270471270436) (lf 2023651) (lf 2023651))) (node (node (lf 119857170497674) (lf 981890281211904064) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565801316524) (lf 864785692092792876) (lf 105565801316524) (lf 105565801316524)) (node (lf 66526426767385) (lf 16442900502) (lf 66526426767385) (lf 66526426767385)) (lf 3449251))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 10773348923200854310916) (lf 7379508360984463310872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118211393167559) (lf 981884780365381686) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789637) (lf 84671790792716) (lf 15369789637) (lf 15369789637))) (node (node (lf 9731940489) (lf 3457383) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 864785690750451740) (lf 103915460059277) (lf 103915460059277)) (node (lf 114362766885004) (lf 8043744292016778559552) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856897103) (lf 84672461881366) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 118208171548823) (lf 117656804573212) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 1080973869248479260) (lf 3959873587) (lf 3959873587)) (node (lf 5973385285) (lf 1117019159478976596) (lf 5973385285) (lf 5973385285)) (node (lf 7986667575) (lf 107763280150566) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 123151745449991) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8412679162496524402732) (lf 1581121) (lf 1581121)) (node (lf 9150593986187843141784) (lf 16443228222) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3326221)))) (node (node (node (node (lf 1106053) (lf 3195163) (lf 1106053) (lf 1106053)) (node (lf 35736342700049) (lf 1117010364392734806) (lf 35736342700049) (lf 35736342700049)) (node (lf 5570601027) (lf 7379562419573154644020) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034775) (lf 81372987424776) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1663115) (lf 3342663) (lf 1663115) (lf 1663115)) (node (lf 88859811120685952352403462) (lf 981868287690752024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039078920) (lf 9150593966940080570422) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9076870067985174806694) (lf 792710506539778060) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013707411) (lf 3539315) (lf 12013707411) (lf 12013707411)) (node (lf 7449468971) (lf 1035926877187244060) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 981894675970031688) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 6272613645666841002010) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330573015638421454868) (lf 1116987274916986924) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1098981675319574676) (lf 1053962166686400540) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415255) (lf 8486529214475047567450) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007229) (lf 7305793455477668479024) (lf 2007229) (lf 2007229)))) (node (node (node (lf 872488965) (lf 3227943) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079184) (lf 1080992560946429963) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530236715075) (lf 1053941275965423668) (lf 55530236715075) (lf 55530236715075)) (node (lf 140752589619408) (lf 93467615510536) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 647215) (lf 3342675) (lf 647215) (lf 647215)) (node (lf 1450121) (lf 1008889885857841176) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 126450682986554) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 693635712783958036) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465157) (lf 123154362793995) (lf 29139004465157) (lf 29139004465157)) (node (lf 62126769446959) (lf 105557411708956) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027399313) (lf 8855446071655795523656) (lf 14027399313) (lf 14027399313)) (node (lf 141303419117745) (lf 7305793443383040573466) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 972865490711134356) (lf 1080963975456096310) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161190) (lf 1117024657037197340) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882121) (lf 1103473177297993736) (lf 66526426882121) (lf 66526426882121)) (node (lf 17248952545) (lf 118760812511306) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 1080947480969052184) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 7896071254737473241142) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772475619) (lf 7969930263337716285448) (lf 15772475619) (lf 15772475619))) (node (node (lf 7600842271574581133446) (lf 3318163) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417261) (lf 8412724187497681911832) (lf 1417261) (lf 1417261)) (node (lf 129206509461699) (lf 7896107289032050409536) (lf 129206509461699) (lf 129206509461699)) (node (lf 1941739) (lf 111060607123476) (lf 1941739) (lf 1941739))) (node (node (lf 47830836387863) (lf 98965106622492) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766673) (lf 1026926274868150300) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 1117012562409111636) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 765702102915039268) (lf 1859763) (lf 1859763))) (node (node (lf 2214830107) (lf 963880277192015879) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244511) (lf 8043681230626878980140) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622509769) (lf 1103496267982045206) (lf 123709622509769) (lf 123709622509769)) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369281699) (lf 8412526029114077249560) (lf 15369281699) (lf 15369281699)) (node (lf 7896134315035445444742) (lf 1053942375477051446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 87970325725196) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10805715081) (lf 3457387) (lf 10805715081) (lf 10805715081)) (node (lf 130304007577741) (lf 981879282806915100) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 8855401031261475225664) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 6272631657866327261206) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6715326495144419672198) (lf 119856096296988) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170915) (lf 123151745450012) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 8265123247394833252438) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023655) (lf 118758396592166) (lf 2023655) (lf 2023655))) (node (node (lf 6375596055) (lf 125353386082388) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 8412697176895033917484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6107586635) (lf 16443375696) (lf 6107586635) (lf 6107586635)) (lf 3260687))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 128652189450324) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 8634085127377715462188) (lf 141300197744817) (lf 141300197744817)) (node (lf 14698561738) (lf 1103496271069052996) (lf 14698561738) (lf 14698561738))) (node (node (lf 10268844169) (lf 3522881) (lf 10268844169) (lf 10268844169)) (node (lf 12148056197) (lf 7379517368183718068248) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 8412679167994082541622) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 7674584201973245181964) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 8707655931444491223180) (lf 1080958476085461020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214727) (lf 9150566950839874437184) (lf 5302214727) (lf 5302214727)) (node (lf 132507192090799) (lf 96767089967126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 125353654517788) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 136347495596060) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 8855446079352376918102) (lf 52232641470487) (lf 52232641470487)) (node (lf 16577650871) (lf 96768432144426) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1204359) (lf 3178785) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 1026940571136852058) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 8412580087702768582708) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 6051225685288554807304) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9887652997286160605194) (lf 3260747) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 15503646887) (lf 8486367048604578218008) (lf 15503646887) (lf 15503646887)) (node (lf 119311039013063) (lf 9150639002936354357302) (lf 119311039013063) (lf 119311039013063)) (node (lf 1974503) (lf 118756651761676) (lf 1974503) (lf 1974503))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 864791188308672540) (lf 11879702695) (lf 11879702695)) (node (lf 12396644407632502259728) (lf 1080973869248577608) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1657386792661942320) (lf 7305649328194964455450) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84122774184073) (lf 100064886734902) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 1053965465221333020) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 9150666044325327929434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999085758) (lf 118760007204926) (lf 140753999085758) (lf 140753999085758)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 819738698689249304) (lf 2885984291) (lf 2885984291)) (node (lf 11953868501719538221060) (lf 8412679166894570913844) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859683) (lf 111059801817096) (lf 1859683) (lf 1859683))) (node (node (lf 1433745) (lf 3359063) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 1116976278525345816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7969930299079227113608) (lf 1026938369496236090) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407546245347) (lf 720657310548230164) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 83418980840616371454885892) (lf 819738704125280280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11215908654132681342992) (lf 123151745237020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 1008923970718318676) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 104464342564896) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 123154631229498) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 7896026213243641315372) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 1103492968507588616) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195139) (lf 130856380121176) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 7895981166252251250712) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 900819986669961270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8634112179769926238370) (lf 6051207673089068548108) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5435957261) (lf 3424613) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458404) (lf 8855464059666025971736) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415693) (lf 981890277923520576) (lf 14027415693) (lf 14027415693)) (node (lf 1941733) (lf 7969849205141493235732) (lf 1941733) (lf 1941733))) (node (node (lf 84023517546404981246148614) (lf 105557411463175) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132504104607889) (lf 109956800512028) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 1117015860944044116) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 108862657576996) (lf 2007221) (lf 2007221))) (node (node (lf 2214830101) (lf 117653516222471) (lf 2214830101) (lf 2214830101)) (node (lf 106115691372719) (lf 1026915279752036396) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930377) (lf 16443015204) (lf 136904298930377) (lf 136904298930377)) (lf 3293449)))) (node (node (node (node (lf 155659) (lf 3227927) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 136348502523988) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151792) (lf 8043600170231632674868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 794715) (lf 1103512763877933126) (lf 794715) (lf 794715))) (node (node (lf 106507) (lf 3227973) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 8412535036313332006936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 8265123229802647207990) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 7453232280287582666764) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 864790088797028380) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 9150593972437638709312) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 111060741341206) (lf 16040943847) (lf 16040943847))) (node (node (lf 18143619768329) (lf 136348502523932) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 1035945568885194780) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 9150621006130030886998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 108863060230186) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 1335435) (lf 3178789) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 1026943867054456839) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161600707) (lf 7896107282434980642868) (lf 14161600707) (lf 14161600707)) (node (lf 6510288929) (lf 6493992579054663139336) (lf 6510288929) (lf 6510288929))) (node (node (lf 253969) (lf 3211601) (lf 253969) (lf 253969)) (node (lf 11208532105) (lf 900803493995544600) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125705) (lf 109956800512058) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974501) (lf 7969849200743446724620) (lf 1974501) (lf 1974501))) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 981884780365135900) (lf 12819226795) (lf 12819226795)) (node (lf 14027448521) (lf 8634040106774604464200) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 104463939911706) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280507017) (lf 963870384875814966) (lf 119307280507017) (lf 119307280507017)) (node (lf 11437512784544503578646) (lf 1053967664244621340) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348821) (lf 8855491120846208843872) (lf 53332287348821) (lf 53332287348821)) (node (lf 2105593) (lf 13154107460) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630814725) (lf 3375405) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 83568521084952) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 9150611980239078457396) (lf 15369543875) (lf 15369543875)) (node (lf 7181492323) (lf 130851011411976) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695883) (lf 3227993) (lf 1695883) (lf 1695883)) (node (lf 129204227498147) (lf 8486466127796380549144) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 1117012562409111610) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071986469458690250) (lf 738671709057744916) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 83572884127876) (lf 83572212531224) (lf 83572884127876) (lf 83572884127876)) (node (lf 106114751783085) (lf 131948912001052) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1080981565829988436) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 114359947362336) (lf 2007267) (lf 2007267))) (node (node (lf 86871821664394) (lf 963875879145439239) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953559221) (lf 8855256905078282829868) (lf 12953559221) (lf 12953559221)) (node (lf 66526963769417) (lf 1103490769752735756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 7969930296323065118788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 9150359763266782461976) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8486403093894271664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542244) (lf 7305586270103599759372) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 3288604689) (lf 3359079) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 810742494416699420) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513037) (lf 1053947873035190336) (lf 15906513037) (lf 15906513037)) (node (lf 62129856929895) (lf 909808494898135060) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 100615582834835) (lf 9060384796) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 1026930672914726940) (lf 3959857203) (lf 3959857203)) (node (lf 5704933445) (lf 1117018059967332436) (lf 5704933445) (lf 5704933445)) (node (lf 8121147447) (lf 96768163708966) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846487) (lf 119855827861588) (lf 2214846487) (lf 2214846487)) (node (lf 12819292335) (lf 1116987273641623596) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627905540248) (lf 16443113520) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3244301)))) (node (node (node (node (lf 548883) (lf 3408153) (lf 548883) (lf 548883)) (node (lf 35736342732825) (lf 1008923973604081750) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 981883680853540916) (lf 1597507) (lf 1597507)) (node (lf 794653) (lf 6272523563778688778248) (lf 794653) (lf 794653))) (node (node (lf 1155211) (lf 3227975) (lf 1155211) (lf 1155211)) (node (lf 56628540203047) (lf 900803493190123544) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 7305703363693911605260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570224147) (lf 3391859) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 981883680853491740) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 9150639008433912496192) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 130851950936086) (lf 16040943791) (lf 16040943791))) (node (node (lf 48930482233365) (lf 1035922481624170540) (lf 48930482233365) (lf 48930482233365)) (node (lf 99517816152213) (lf 1008926169741606940) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 8634085152666482901082) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105581) (lf 108863462883376) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597603) (lf 3309861) (lf 1597603) (lf 1597603)) (node (lf 864779649745617040) (lf 1117015862219309152) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8338874188302428700867) (lf 1008905279020630068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 738665111987978248) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 385031) (lf 3342673) (lf 385031) (lf 385031)) (node (lf 11879620745) (lf 9150485864056349065240) (lf 11879620745) (lf 11879620745)) (node (lf 114912455598217) (lf 119852807913530) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974473) (lf 6272586620770541846548) (lf 1974473) (lf 1974473))) (node (node (lf 46731190542357) (lf 83571943604235) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 1053942375476805660) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353743) (lf 8486484168583169130568) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 118757591285786) (lf 17248952529) (lf 17248952529))) (node (node (lf 119307817394313) (lf 1035927978913873974) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642742935) (lf 1117019159478976540) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1103458883646619656) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249018097) (lf 118760544075846) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 1026904284635299864) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 1080963973643714614) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772459235) (lf 882780300064096264) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433759) (lf 3162463) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438154) (lf 8265123213309972791320) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698504387) (lf 1080987063388209210) (lf 14698504387) (lf 14698504387)) (node (lf 1071985919098699946) (lf 96766955749396) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 98966248267908) (lf 1026904286984699928) (lf 98966248267908) (lf 98966248267908)) (node (lf 12953460909) (lf 963875879145439260) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 1035947767908483156) (lf 5839151171) (lf 5839151171)) (node (lf 2023635) (lf 93469494558756) (lf 2023635) (lf 2023635))) (node (node (lf 981871590588432522) (lf 1080969472745799744) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564735) (lf 8855301941074556616748) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 1103489670912180246) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3482023))) (node (node (node (lf 1122313) (lf 3473723) (lf 1122313) (lf 1122313)) (node (lf 10773348927598900822020) (lf 810731501447970840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 1008906378532257846) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789605) (lf 7010456379322219577356) (lf 15369789605) (lf 15369789605))) (node (node (lf 10805715085) (lf 3359083) (lf 10805715085) (lf 10805715085)) (node (lf 130303739125901) (lf 900814488306286620) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756332376204) (lf 8265105220901695832128) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856897071) (lf 7305604289999667413014) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118209782161559) (lf 117657073008668) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405347) (lf 1117002666804314140) (lf 3691405347) (lf 3691405347)) (node (lf 5973385237) (lf 1080992560946430036) (lf 5973385237) (lf 5973385237)) (node (lf 2040055) (lf 108862791794726) (lf 2040055) (lf 2040055))) (node (node (lf 4228112411) (lf 123154362794068) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 8486466138791496826924) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117015867454455960) (lf 16443277380) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 1138821) (lf 1138821)) (node (lf 53330676293657) (lf 1117010364661170262) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033746499) (lf 864790090139303988) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 666607517949919240) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1155085) (lf 3457353) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 7379562404179991855128) (lf 11745419427) (lf 11745419427)) (node (lf 114912455614661) (lf 8486529194683838267446) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504023753) (lf 104463000387596) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161191059) (lf 3252619) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 1053941275965161500) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1008916274136907848) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 87971265249306) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 98965106884660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098977826827436180) (lf 1080983764853276700) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 9150612001129799385178) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941693) (lf 7453376415266868084784) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 1080992562758418538) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042021443) (lf 1080962874132299828) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709555343520) (lf 96766150443016) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 81605370723245044590002182) (lf 3391829) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 1026904284635758616) (lf 96768164659336) (lf 96768164659336)) (node (lf 14564335817) (lf 128649974677562) (lf 14564335817) (lf 14564335817)) (node (lf 61030076604459) (lf 6272613642368306118676) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801187861) (lf 83571943637016) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605713) (lf 109955995090972) (lf 35737416605713) (lf 35737416605713)) (node (lf 16175079633) (lf 9150593976835685220424) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107209818288) (lf 7453376403172240179226) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972861642219094152) (lf 1116992772206690358) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220161174) (lf 6715425585324827770924) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 48934106505241) (lf 1103478674856214536) (lf 48934106505241) (lf 48934106505241)) (node (lf 17248952513) (lf 118761215164496) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 1116976278524887064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 8043645207327418089526) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187857) (lf 3342687) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 8486511163792654336024) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 8043681241621995257920) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906726061) (lf 114359142055956) (lf 15906726061) (lf 15906726061))) (node (node (lf 47832447000599) (lf 98965375057948) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 1035933474257109020) (lf 132504104607917) (lf 132504104607917)) (node (lf 102157552558725185994768402) (lf 1026943867054456916) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1728691) (lf 96768029491236) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 981894675969933319) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211759) (lf 8855337969871575646252) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930391) (lf 16442933274) (lf 136904298930391) (lf 136904298930391)) (lf 3178761))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436579) (lf 8486313005409049673752) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1080963973643927606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 7010483400919983849484) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 3539307) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 1008900880973791260) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465227) (lf 9150548936441364922432) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 6493992586751244533782) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7895918115861830975622) (lf 123154362794012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170899) (lf 125351037141020) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8855419057754612645974) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 11140841510) (lf 2023639) (lf 2023639))) (node (node (lf 6375858207) (lf 125353654517844) (lf 6375858207) (lf 6375858207)) (node (lf 175926222913568) (lf 8486484153190006341676) (lf 175926222913568) (lf 175926222913568)) (node (lf 6107586587) (lf 16443441240) (lf 6107586587) (lf 6107586587)) (lf 3293455))))) (node (node (node (node (node (lf 286725) (lf 3277077) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 131950455947348) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 7084369478396991160372) (lf 106115557105825) (lf 106115557105825)) (node (lf 14698561690) (lf 1103500669115629636) (lf 14698561690) (lf 14698561690))) (node (node (lf 13490069641) (lf 3547567) (lf 13490069641) (lf 13490069641)) (node (lf 15369412773) (lf 819738700702728216) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453701) (lf 8486466144289054965814) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911075) (lf 7969732107153134878732) (lf 16040911075) (lf 16040911075))) (node (node (lf 7674638256168252833928) (lf 3375473) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8707709976289488486540) (lf 1116987273641295900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 8412724209487914467392) (lf 6375989323) (lf 6375989323)) (node (lf 16175194343) (lf 7305703369191469744150) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143619768341) (lf 126452897726492) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 981902372551442460) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 7969786166841337839658) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 106113677910169) (lf 1035947770123173978) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 8486367063997741006900) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 84671522357256) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11611021453) (lf 3293515) (lf 11611021453) (lf 11611021453)) (node (lf 127005875298467) (lf 8633941001194523066392) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 9150666024534118629430) (lf 14027399367) (lf 14027399367)) (node (lf 2040039) (lf 9396011020) (lf 2040039) (lf 2040039))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 900819985864507420) (lf 12819243183) (lf 12819243183)) (node (lf 12396716465226540187664) (lf 1117002666804412488) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 202317723467824) (lf 91269800181786) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 119307280507029) (lf 100061195714567) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 1080987063388209180) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270018969750) (lf 8486529217773582450784) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 17181884606) (lf 108864805060676) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 83566776254488) (lf 2886000675) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 9150548929844295155764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6913040483) (lf 114358336749576) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8043744270026546003992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1008926169741606970) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 6272631656766815633428) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 99516071190675) (lf 83568521052167) (lf 99516071190675) (lf 99516071190675)) (node (lf 11216124826914795126800) (lf 125351036928028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 1026938369496236116) (lf 132506252353681) (lf 132506252353681)) (node (lf 679987) (lf 107762877497376) (lf 679987) (lf 679987))) (node (node (lf 85231410240267290920763402) (lf 131950724382778) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 8412535047308448284716) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 1103496267042521096) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 7674737355146901635140) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3359031) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 8043555118842196099096) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 7896107283534492270646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 6272568601973985820684) (lf 1876069) (lf 1876069))) (node (node (lf 2214731785) (lf 3457381) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458380) (lf 9150611964845915668504) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13624713357) (lf 1008911876090396736) (lf 13624713357) (lf 13624713357)) (node (lf 15906676909) (lf 7674728321559367811092) (lf 15906676909) (lf 15906676909))) (node (node (lf 84023517546408279848181766) (lf 105562444922908) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8855301943827497320592) (lf 963880277192015900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 1035953265466703956) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 114360215797796) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 117656804573268) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 1035922479140995116) (lf 12953575607) (lf 12953575607)) (node (lf 123709622395033) (lf 16443031590) (lf 123709622395033) (lf 123709622395033)) (lf 3326217)))) (node (node (node (node (lf 286731) (lf 3277079) (lf 286731) (lf 286731)) (node (lf 18144022470681) (lf 136348770959444) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620231151776) (lf 8412535051706494795828) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 745557) (lf 1103500669920936016) (lf 745557) (lf 745557))) (node (node (lf 221195) (lf 3342661) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 8486322012608304431128) (lf 1368103) (lf 1368103)) (node (lf 44535120453641) (lf 8412697182392592056374) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 93467883945996) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 900818886352863260) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 8855464081656258527296) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994831) (lf 114359276273686) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48930482233367) (lf 136348770959388) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 1053959967663112220) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 9150666042126304673878) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 25233924184) (lf 114360618450986) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 1597579) (lf 3195173) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 1035951068658057312) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235342531) (lf 9150485879449511854132) (lf 15235342531) (lf 15235342531)) (node (lf 6510223393) (lf 90169080578056) (lf 6510223393) (lf 6510223393))) (node (node (lf 385041) (lf 3244369) (lf 385041) (lf 385041)) (node (lf 1368229) (lf 7896107267041817853976) (lf 1368229) (lf 1368229)) (node (lf 13490512009) (lf 981894675969933370) (lf 13490512009) (lf 13490512009)) (node (lf 2040037) (lf 82473304375316) (lf 2040037) (lf 2040037))) (node (node (lf 29139004465171) (lf 3219847) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 1008906378532012060) (lf 16040452267) (lf 16040452267)) (node (lf 15101206735) (lf 8855401035659521736776) (lf 15101206735) (lf 15101206735)) (node (lf 16175177937) (lf 108861986488346) (lf 16175177937) (lf 16175177937))) (node (node (lf 88520954912905) (lf 981884783385329718) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512780695877238806) (lf 1080989262411497500) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48934106603593) (lf 9150666047623862812768) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105585) (lf 130855037943876) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9463472261) (lf 3391789) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 963853888912588824) (lf 12013838499) (lf 12013838499)) (node (lf 15369576645) (lf 9150620987438333214772) (lf 15369576645) (lf 15369576645)) (node (lf 7181459523) (lf 7305793433487435923464) (lf 7181459523) (lf 7181459523))) (node (node (lf 1302663) (lf 3277145) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 8634040080386325397528) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198019) (lf 1026943867054456890) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458690218) (lf 91269397528596) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 98966248267922) (lf 963853892201398296) (lf 98966248267922) (lf 98966248267922)) (node (lf 12953460911) (lf 136347495383068) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 1117010363385823316) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 118757993938976) (lf 2007251) (lf 2007251))) (node (node (lf 981871590588432522) (lf 963875882433953856) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559213) (lf 94563637608492) (lf 12953559213) (lf 12953559213)) (node (lf 53332287234073) (lf 16442884116) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326211) (lf 7969930297422576746566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 10773132750418740527108) (lf 6715425574329711493144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113812943986883) (lf 8855337975369133785142) (lf 113812943986883) (lf 113812943986883)) (node (lf 1603336999258325028) (lf 6051225687487578062860) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (node (lf 103915460059301) (lf 819749693805658140) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906414733) (lf 1080969471202066496) (lf 15906414733) (lf 15906414733)) (node (lf 62129856929871) (lf 936830092662407188) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 118207768879251) (lf 5637373963) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 1035937872303685660) (lf 3557187619) (lf 3557187619)) (node (lf 5704933397) (lf 1053968763756265556) (lf 5704933397) (lf 5704933397)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 119852807913483) (lf 4228128799) (lf 4228128799)) (node (lf 12819292319) (lf 8043744281021662281772) (lf 12819292319) (lf 12819292319)) (node (lf 1117015867454570648) (lf 1103490772168654896) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260685)))) (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (node (lf 53328528777241) (lf 1035945571099918422) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 1008905279020417076) (lf 4765294659) (lf 4765294659)) (node (lf 696349) (lf 6493884492663606050824) (lf 696349) (lf 696349))) (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 10846928735012479320070) (lf 83568521330712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166948361) (lf 8486511180285328752694) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 7674638245168773726220) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10134659219) (lf 3473779) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 1008905279020367900) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 9150666030031676768320) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 7305793441184017317910) (lf 16040911055) (lf 16040911055))) (node (node (lf 48929945329673) (lf 1053936880133685292) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915996881045) (lf 1026940568519524380) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 8855446081551400173658) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105533) (lf 114361021104176) (lf 2105533) (lf 2105533)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 1080989262411497483) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 1026919677798547508) (lf 1613893) (lf 1613893)) (node (lf 141302345441441) (lf 91268592222216) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 385055) (lf 3195219) (lf 385055) (lf 385055)) (node (lf 1450149) (lf 963853888913047576) (lf 1450149) (lf 1450149)) (node (lf 14564270277) (lf 123151745450042) (lf 14564270277) (lf 14564270277)) (node (lf 2040009) (lf 84672327663636) (lf 2040009) (lf 2040009))) (node (node (lf 46730922074117) (lf 100064618266635) (lf 46730922074117) (lf 46730922074117)) (node (lf 1450033) (lf 1080963973643681820) (lf 1450033) (lf 1450033)) (node (lf 15101206729) (lf 9150566955237920948296) (lf 15101206729) (lf 15101206729)) (node (lf 17248952497) (lf 10335535130) (lf 17248952497) (lf 17248952497))) (node (node (lf 720660063086346376) (lf 1080963975187660854) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802505322647) (lf 1080992560946429980) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769431) (lf 1103464381204840456) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 13288325190) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 1035911484024258584) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 7674737322161552801800) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695903) (lf 3211615) (lf 1695903) (lf 1695903)) (node (lf 1053936882281627786) (lf 8412697165899917639704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246211) (lf 1117021358502264890) (lf 15772246211) (lf 15772246211)) (node (lf 16175177963) (lf 107762072190996) (lf 16175177963) (lf 16175177963))) (node (node (lf 1237015) (lf 1116976279532273688) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 981890277923356700) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 1053962166686400596) (lf 5839151123) (lf 5839151123)) (node (lf 2023603) (lf 7674611236765148987428) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 1080969473014235200) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 900814489111822380) (lf 35738356244535) (lf 35738356244535)) (node (lf 103972048137830297584074776) (lf 1103490770423824406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3514795))) (node (node (node (lf 9739988966106397196292) (lf 3522875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348927599370608644) (lf 7896017195049270280216) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023044291) (lf 1026920777310175286) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676933) (lf 6272613637970259607564) (lf 15906676933) (lf 15906676933))) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 94563637493788) (lf 97318390243469) (lf 97318390243469)) (node (lf 129755929673868) (lf 8412679173491640680512) (lf 129755929673868) (lf 129755929673868)) (node (lf 61030076833871) (lf 8781343815899115896854) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118209782145171) (lf 119855827861532) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405331) (lf 117653516222492) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 1117021358502264916) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 111061815083046) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 123151745449995) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 9150548925446248644652) (lf 175926223028272) (lf 175926223028272)) (node (lf 1794139) (lf 16443293766) (lf 1794139) (lf 1794139)) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 1008926172358901850) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5570617411) (lf 7896071253637961613364) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 6051207670890045292552) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 80999653353768227677749252) (lf 3162443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290339) (lf 864774696976515096) (lf 12282290339) (lf 12282290339)) (node (lf 119310502125765) (lf 8634103147273783115830) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 107761535320076) (lf 1892581) (lf 1892581))) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 1080962874132037660) (lf 7449468967) (lf 7449468967)) (node (lf 62127843434569) (lf 1026930672914825288) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 7010483408616565243930) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573015638421454856) (lf 98965375320116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9002857884217955877012) (lf 1117012562409111580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068102) (lf 9150621008329054142554) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140753864851644) (lf 7969885249331675054128) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453030032) (lf 1117021359777448042) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 55531042054213) (lf 1116991671688134708) (lf 55531042054213) (lf 55531042054213)) (node (lf 140752589619360) (lf 104462731952136) (lf 140752589619360) (lf 140752589619360))) (node (node (lf 1187979) (lf 3473749) (lf 1187979) (lf 1187979)) (node (lf 1400875) (lf 1035911484024717336) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 131948912214074) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545429098570) (lf 87970862596116) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 83417800140907063963435012) (lf 83572212072472) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446957) (lf 5637619740) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206673) (lf 8855473093253559795784) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 7969885237237047148570) (lf 974947) (lf 974947))) (node (node (lf 972865490711134344) (lf 105562444922938) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107986125593821334) (lf 810742496564248620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882073) (lf 16442785800) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248821441) (lf 13959413840) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 6641602569237720039448) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8412580088802280210486) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 81373255860236) (lf 15504007331) (lf 15504007331))) (node (node (lf 1140957193) (lf 3514795) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8634085116382599184408) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 8855337980866691924032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 118757188632596) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447049751) (lf 100059182235655) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460881) (lf 1053947873035026460) (lf 12953460881) (lf 12953460881)) (node (lf 14698602707) (lf 1035951066443415636) (lf 14698602707) (lf 14698602707)) (node (lf 1108019663920054450) (lf 7305703376888051138596) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1946378261) (lf 1008916274136809479) (lf 1946378261) (lf 1946378261)) (node (lf 35738356211743) (lf 963864884029325356) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622509721) (lf 1103490770692259866) (lf 123709622509721) (lf 123709622509721)) (lf 3211529))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148121765) (lf 8633886957998994522136) (lf 12148121765) (lf 12148121765)) (node (lf 8486466154191170060422) (lf 1116992771199762486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 6272631652368769122316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940553) (lf 3162479) (lf 14026940553) (lf 14026940553)) (node (lf 130303739076749) (lf 1026915279751708700) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 8265123235300205346880) (lf 5436465223) (lf 5436465223)) (node (lf 13503521126143666798638) (lf 91269531746326) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7896026202252887867526) (lf 123154631229468) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 126450682986524) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 8412724221582542372950) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023607) (lf 130853024677926) (lf 2023607) (lf 2023607))) (node (node (lf 10805829787) (lf 126452897726548) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421873) (lf 8855419034664868462636) (lf 106115691421873) (lf 106115691421873)) (node (lf 6107521051) (lf 2007134) (lf 6107521051) (lf 6107521051)) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p36262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e2205c4110f2e102a89ac1f9102122a643d88a8903324b440c51338a2a13d2898c08d01c60b8c022809ea25f042c0c38160a25b080406d512b82da04a2894c42308a93fbe04c8fee9feb01547fa51279202236430f5125a14e0a6603482988ff701b489240bd8ff602f2892c5df0bb6022a891c5e70c854486082851301b5447e85780a2a23b0d3c06d511b86a2036a403c901100d44662479106a22f22443ee47d180ca024c3e890faa22b2444443888507f9444e11a863ea2231a04887c91511dd1fde05e88a10fed443604a809b09e9441602f814ca0df0c5c83750999126228649788a0912b188c29247f9817a42640b147f5817a1fd43fc892d123a1f7444a910508c9137e04d84dea21722ac2925109892a1492883c71f0a4d4416004807aa2070e9c40850f9a1f2137a880c03b014543fe3f08846a1f713f4032841d21f543f603290fb891e119a87cc02901b51ffe3ff80bca1ef02f43fa892d0fba01ea87ac1a70be943ce032818d02c5439631490e4a1e31f8445750ef8fea02f2839d0730531245649889150e9143a603290e8a1db1f8442b50eb81ce01fe032807ea1d300fc03b50a380ca4242840c3f5069120fe314852a9023019440888db107e0a5c00980072101204603287e51022428a844c019017a42243e2484b91b6212a446c91d1119226e43d889aa15f42bc05e50e78fee02f27fec0bd1ffa1492872c0bd0a563ff67fe87f4a1c7435c1fe50e18fc21fb2162c3c50589437e04882c490e324c443850dd9202212286dc8b510f61fca86cc84b11b61fc2842c09501ee0bdc84250d7924622023e6c7cd116929fe86a8a7f187604d458e50d5a1aa04cc09c8b80a1ab2b0409e8a58a0a716a40d5859e90df414c4374923924a248a3fec7fd017922f649888bca1a70db41c550d185420eea3edc3f70fb621ba867c2ab077543361b68388a197104c864c0f52125200e401892f0fbd431e28a80daa12b03cc84a490d8186032448650c581f608d285fc36d217d210e49688429077247441d50c390521f8648e87e0a16f01a485b50c180ce02f484c8168a17f0e2412bc257079142f6499886e847b040c31a823ca177109427c50b9811a0b8c0515059a0b21e2a812c051204942de01e8076a0b7416c3c547eb925e1faa835d06b068d42d633690778e9241dc47050a5812201a412390a5058e20e44978844a16701a485250b1812a03e405550af8fea24b43f450ad81c60b8c1a35095812a013c055483796022c6c1348baa8fa3226c3e6c0bd0fa21ffa3e1c837107e1f0c3e687dd11324252855c7f90179425684a807aa153247444a50a7907e236c44c50a5848e0a62851c077000a0582850c09f068a1fac84fc92f10a9427604d909b8a22036a84bd0970179203648e880ca133203448e87f8a12f1fec810816090b31f3442c50958012119a849c095121920264968808a12301dc834c0bd20d21f72847c901103d41f683e8836a11b07cc0b0508b925a20da40dc92f103522464968890a11324bc3fb5087904a0882842c0590155420e08b817a901f203c480883ca103058403b907f901241f649687dca0f7087c09f882720f324bc40150779266244a838c09920e141d63e6883e91ef24c447b5073907e02f43e687fca0e30cb416a41d1812e07420eac09703a941be123829683ab047c0ea506d868a41ae05e885320d324b43fa5067856e104a486c05701551f563ea890ca0cb1474278504f850e40ca436c09703a91f663ec886c84af413c437425584aa095c3af5049a092300a831c175077d41863b48788a087410c437505f86da41763c6905b87164166490885d9262217282bc76520ad1f4e49187d311020fda2c6c76f08be163282bc379073541563bc904690fb094401b47db8fb621f2829c7db10fa0fe2828c3f9075a21f4433c93310cd217e42f83f90fa62202827c93310b541361b5838aa09705741d650498c262f92823c7b90f231d843c850458a821cf240bc7750f491f5e3eb8816a08724cc48f48c592662312820c92510bd0d4e1b2835301b540fe01880330cc940f619682d0a0770d0c10d83fc8ab7153c2ad9039888a0064444892d0f8140de36d84d909e10bbe12682ef05a140d604d85170856137a819c765079a0e62818c1a3205f045c0a5502d8f6640ae1e7879ea053031c06b8236a04f01cc23e878108f5409603680fb035e022a811c89720432404407501f80e6145c80ec47d20371a24348875ea0330334069803684a3093c128875e8b431e042d080730a2e11f280bc0730a2e11ea80ac0fb040206a411a5013823a15a2808c7530eb2168a807c4fd0a51403607d8201035208da805c0fb00da06d425c808aa01306c42fa48d5925a2352803c1a3022e053211fc0c1019e08ea11cc23f018608e2802c7610eea1e42801c407200304041b34fff8a4a22447fec92d1155169e2d387550b413fee31c879e9ff31efc3cf4ff78a2601cc24e842308f93fc62898ff09feb01b407f84b501153fce28984a908f53fc625485489fdf0cbc16a4fed84a60b427f5c78b0cda3fa649088e39262238a7f3c74f1fcb1ba43cf4fe38eba1d5415283be9fc314cc2a280da9fbf1dac2df878c839f049c0e74fdd9fba358c2d88d849fbb16dc2e18d4c9fb71db43c64fd9867e1c9a7ebc37307ae0f1a7eac25306560aa27e9c33f05c9) (ReplayFast.packedGroup 6 0x196432b8036a42b1d043c652138eaa1812908c5470c81280630b8a00a41f1c2c06d520da1ae0fe2905c20d0c81482619f82e6a40f0cd438d520587aa0fe2901c36d0795480612682d2a3ff024c04886c2a3fb248c47c51fb86aa1032361c6490d8547e628c871a8f571df43d551f780d2226485490752156003c14c51f58126142446f51f3812a03d406d51f18f3a13c28f7c423093e11ea887d10f0d0542ee85d84dea3db1fac44951eb81d6037c0748e96a3d3119c8f3d11700f5479640487e8a3c7196c36651e18082122c233911700f1477e194872d0a2a1c6a8eec02510d9476e102811f039947662f3863ca2fb027c8be8220a3af04940e651d583f20e9c0b050ff81d20c5c12390fea3a7157c30251d18232473e0ff81cca39b039402380a2a2f31b648bc51cb839a07440938604a3931fac05151c38202470c11a51c1a192015c17c91c0a38f18dc3cf51c5a32640528a1c03f00f5198e3319142a387101c864805723830bdc8c551bf81aa08d28dec32706cd46ee3bf87a2a37310bc216875ea36f0e9c085906f101e0582204c409080e1e7a8dac51308f946ce08b81a5029946c638487a2a35f186c11051ad86f20e628d5c4a108f946a628088dea34f03dc84951a580de082406d51a38efa46863d887a6a33f00ec24a919da03a01e28cdc6db0da5466617c80aaa10f202484351978dae1c0c3685195834608d28c9c355212944b6037912c8e7700ec8b647338e761ccc3cf519181be00ec03b518f878a07d40e3518d8dc21e7a840c245058e4204139518b829a055408d8398a313196c36951878c6214928c2c41708c9460e08b8182a28f08240379146a30305f4019847aa2ff0884050917d8fd6209a8bdc42708a90ede1db83b30ebd45e632a86d2a2ef027c09f9175900a1fb28b9d0f10a49430e8618220a2e319e48a7516fa2c604fa8b6d01d00ed45ae22a86e509e945a6289847aa2cf058c81087c8a2cb1cd4397879e85ff0bfc17e879ea2c72024400487791be421a3a4c8770e9145862bb81408dff236c37f5155a2aa0fc28afc14122bb201c3e450ff85be00ec87f515b8fc201ea8acc51b084611f28abc3f10efa455619a87a2a2a7105c233515184120c1608b817a86030c143ce8300a29f108c2508454a29b016407a914b85fa02aa89cc41b122944be36d879ea24300c4090839b0519234e33c8454918f231c469511f87e60fc288cc7e100fd44263f08076a1ff0b1c87f8076a0ff41fc03b5101a1fe01ea213c429084e1d7a87ec2db015543ce0fb88dea1df01dc83f908ca00b1eb480250a58f6242863be87a2a10320c4423507381c60114171892ea03f01740a8501d8fbe3fe63f580a092671fb405043c180ae3fe21dcc3b90eae0f02498c023227124be04690a0925b023488f455b80d241ca2acc5590ab52496039901c923b03c488c47d18a0a1f423e1c06b0f8516862d085a2923710ac80f42c581220b1248cc0eb221120fe280883e922f0c4c840491383da44ba487c073224124160f690f2920713fc87e48ff811a440247dc317214901ee032807a80ef019403b407d80ca01f203cc06500f1071e04781c6852f01a414b40a3811a028a163c091058d072604781c888d301ac234446780d6119a04fc08d013d132e04984ca88cb01ac232446d80d611b2235c06b08d50a6e034829a82d3019c0b4416380ce058a0b2c06702c9059e033816682c3019c0b044c981261322050c08d0141029604680a4899b024c26648f1924a23c2472c92511c9213e498884e8f8f24743e348cd923a2332418c91d1061201648e880491bf24b487747c1925a1f0244fc92d11fd221e496889e910b221c4424877910e21da432c88710c921464438850918f237c46348c191be230247ac90f11f523ce48788f2913b243c44e48e7921e239a45cc933117123b649988f490f724cc476455d90f61572480c87b1209237643d88dc91a321ec46848b590f622d2447c87b111d236e46d8902906b236c41a48b7920222da46cc90111b1233e48088ce9057240441547cf925e1f3a3e2c92f0f89222e497888a905f24bc417474992361d22469c9190e9122ee48b87489173244c3a4461991a618622aec8bb0ab922de45c855c8f9f22dc2ae40198f9e00623e5c7cb00311f263e480188f8f1f1c00c47c58f8a00623e0c7c1003141be034906ea11b0444033908ca07b026481e42ef81320bba7f9c0731fe53fc607f8ff0873b1d941ce439f8eca0e7a154c07105510b6604c82d885a3026416842d381320b4a16ac09905a93fb604c8fec85af026416b447d80e611f20bdc06f02f506060378180830701bc0c1408b80da022a055c095015505fe037817e82fb01bc0be467b8ec619ea1cdc76507350e863b283a087331d941cc41cf812e073a0e6c0970399074e04b81d288ff01cc23f448180e6120223dc07308f5405e2159016a01701548054fd580e23f52276c4ed0f3d45263d8879ea28f0cd486351458dca1e7a841c20100de068c84151438cc200da8a0c057029942de07490b69ff303d404a80ab046a3fe437483cf06053fe607a8095015608dc11a86e905fa3fe289fc06f040206a40bd513d87a2427e3748302908b427c4224fe58f7e0f3c7f2513b8dd213c289cc03302a544de31a8548890701cc24150dd8e0621e63d787a8903f437440f441191b6)) (q (ReplayFast.packedGroup 6 0x26ee4dd8c8925ca33ea4ddd1a3214a0cd44ea92e507d6328c4dd89b70e2e2f5606d89d7846614fc32049d5a346429419a86eb13aa34444eb8c630e2e1c341f780db1a2632ac35f86c1098e0b045ea853f014e1ba427a4a7b94f64bcc52a813916f94bce099813d157929ee53d8b19026a30da978c7bb0a7a190a977c93d129204f44a052eda5da256c09c896ca5db04d4099899ca5d72484471866aa4871c1c461c77b0f4522fe3c2875e8e871efc8154671887e22fc2bd87430e8e19c4772838a917f22fc46188e710ca490a974c43f25cf192433552e58efe0f9c96052e38abe181492285a8a5c3080c93b52df89b213da96ec7850b3d4b6e32488e111da1afa96cc6ed0c9a1afa8c4c09b0132462296bcfaf1c9a122c7dc52d59c6e3dcc2458f74a5a73dac7bb86bd1efd4b46324866d2483490447552cf812a0264373828906114b3613f83a0a5970f543d252c985c63a3a963c41d21114b1639485488e5f1cbc2a449bf8bba26fa95fc23108254aee95d86170c2225344f84f39813602648bc8095005e007479c52bba57625c279cc6db1e714aee307894d12f5499e37587a8a0973afc75b81d91cbd3d2e490885d21a53d162e5813920b939763708e5c9e7313dc27a853708a93b9647388609d7b0f3c04a809906ba3b92756c36b02660e2a73bc5090e031c0446d87fc9cbb026c04a853d09e9250e1608942929b026c04b860892870264756894303b2077475e49439d5a025404c8e5d03ae39da49fc93f1e72250c09e894c9e7304d4099899e927f24fc4ae813912e13c7e3b9904a94572194461496392c600ac064817b1456060a78dc6870ebd28ae78d898f0c223cb451549a587a2269278dc5e30f5a26fa73ec3cf012a026473e4ee58dc60c1a760c2c107961b0475cc8f510e93ad62f189be9d5b025404c80971ce23c6c0f18eb48fb30eb43ec878a9cfb0d5418349c18c9219b24d2c27f0611258e4b180c9005605ec4e089a50356069c95f8f44934b00ac064817b1382060c2cd81a70b563cb44b18157136226943d983731cea270e1ea87a69383032401581831e5a258c0bd81571e96499c4d8897b06e626944e183d513a6270473ac76d2575274e3d982310c7d270e064802b03063cb40bd92c5012a274c4e1823113823b940ee8eac9387270c76081dd1cf9274e04a80971e723ae473a89c103c608c478f49a592c625ec4d8876d06e6055c06580c9012a0fc44e983d7134a0eb44e183c910e221a2962c02b0192060c1ea92c38efa4b063d987a6a57f071404a80971e3a39cc0f18eb6a5770eb43c687d98fb224aa95cc2b5082548ae3b2922a9e97032401581831e5a032c84192bb07e21ecc31f8f4b0c224ae27a5c97b13823d2a95dc02b0192060c79692bb12f6468c30a8a20a57700ac06481830c224aea95ec54909e94aee8d192b98c1a25fa933c6111e8b183c4b84f2d8136025c79649c58076499c03c49c193e2170c51049a58eda0dcc1eb905092c726944b149bf8eee1e424d2c02b019205ec0c189a50bbe26fa4d2c9a50f660324015818302f626947a2863f138a39844e489c11e97025404b8f351d4a07647a74f45819200ac0bd89a5046226fa74ec7030e7927062e189c09cc31ddc2f190469387075c0ec8e60937f18544e249a5937e269401580c90306032c1f8809b012e3a744e18f2d8abe182a74ec0c90056060c06583f1017e468c11d49c3812a3cb474e83d71e96270a74ece9d03b23d127a5cf2d0136468c4e282191e9618047a84f2d812e3c74796821907ae468c4e252b784b2096c3af52b581220c3c3fe52b380d2090c3e051ab884646aa958c1110ff14abe92484dea55b024c28388de9c23038c0768e10a55705241d052a9840e0732953c6bb05a54a9608092a38406036a950cfab092a3ef294fcedd092a3b5a94ec51b09014a6e19182e9253309341685297840649ea94acf491f2a3e84949c203064e4a4620183f0a51f014c0454d9f9b3e183c6b94da58c1e3692946cfe90f154a2e2388036a50701bc9415289a3fa1b02943c723250b1f5449348d1a41a3f6a401c13f100601e22ebc5d711a21f9a941c0730b4d4a0628d87a2a3cf13fc24791e708d510be21787a30d2a11f293fc6010991436616f809f21b2437a93ed08f0fde028293dc32707e149e6870809ea2c3012c8b0527781320cb406d5275a06a49ce36d86cea4e303a403b526f8aee1752936c12510d949ae3e287dea4d321fc1fc52678fbe1fac47f47f980ce1fe2932c061006d498e3d887a2a4c303ec0da808aa4bf197492ec7830ebd496e20c84171f3921161878345108a437a92cc6e50cf5495e187824505ba0b1a92ac71f0691494e102811f0305491628b9244a4a3081c19683f0a49f191c33650b58c8e42d2926c27f0731492e3dc879ea493157c3034155823207320a7c155003e053a3dac7610f6a4632923c6d70f3d4916215847ca4870e343a28670a48321941c4523f8eb619ea91ec43f0cd548ee26c91d2940310dc81b498994022622904c08d0122482291cc287073948de0ba92358f0a16a2919c785077948c61e68287074148be3df863aa45b1eec3cf522b879a1e7a914c3790739489e1e6839a909b23b4426522589b2182a911c6550d99488626c8604a43f1ef41b08412a43b113c27c521b911622b290cc7632289485690a838aa42f) (q (ReplayFast.packedGroup 6 0x4ddc2489379891e3ef29bbcfb51ddf12647d9441f883e3bbc9a153378036009c1cb828ca667398c7034ef1862e42ca777d33309223f0a42ac07300da390c724848d1c8d20be41788549dd70c4412182e31dd53bb6060801b01553bae49680a308ba1fb441d82989d9b0344036802705b60b447668e1305ba3852774c76d1dc741648264ecd85be0b8c7154ec5804a006c0a94e638052006c3b18454883f4d0c20f848b2665107e731841e9d7700a400d848508aa199c073807300e200942478f7511a63d9401f824321d21f7c4178275070a054a759cf4d091e3d22731ce631d7e06c47a84e6380e63edc4fa848f1f7e3eb407384eb26ce3cdc2108ea693eb009400d8185029925f64fa861712f928be35685488e77248439ac85d2099107e0398eeb083e123c39a84850e763bbc06980c100e215249628ee31d9e19fc3528a2e8e77121420f848b0922123c39d4e1d8d3e115239dc06f1de23bbc7598ee90c6a3b1499b80e709c21cec7768ebb0a0a10748ee85f70992228c46987e121d23b3239dc0e709d6398c210c1d90e75107e0368e1c875319fc18f90ab215211b400a8421083e43041d483a526eb1e249b9c8b9123d39560c78583129d1cd6311873500e601b472a8e42a6e348ac0a54e55940e1cd424280d3018201c40368e471c6e15249628e551c994dbe3ac87530b494cd612f807100da0af272ac67f0d4a4cd24f0c31d2205229e42e838e8e6b281c24280d301a203040398071004e1cd476e8ed91d9e1524245871d1dae13849628edb1dc6141420e831f0cfe229c35d86bd05b23b4a39ac73513c206c49b749e19f86278472a536f890a27842fa4735890a27840378735030a173c2fa9368a6db3c249b5c18d1e8d4da6788818d1e9d1cd6503848513c2034c060807300e201bc03680630e6a06fc4ab89350b9a3ed47888f7b1f7a3d3c24581ed0a92039c7d5871d0e5213847e28fbb063e19fc73b47358e6a12144f085eaa6c301cc038806f00c6122c0208f751e163d247ca831f01ce07b403b87dd0fbe1f948fa87eb10b23ec41a484e50432028475051f79f663d8e2458fa88e6b281c9b48fbf0916121406980c10a921cd47b148d38052006c4694f63890a034c0608549091615f4014801b26c2034c060854900e201bc0318f731e123d1c962873901ce07b47d78f9300ee143418f867f0fc242ac008d1f7002211b239ac0c1003600ec01f936b1bea3a7c7b1873505fe02aa9b5c0290036115427586791d054da62be807300de3ecc7858f4901ce4d9c7978111120a40843f180770076010475084eb1f4d4d9e0678154940f01cc5038fb6a1fb0c4487e8346a2eb078c8ba536389b21b3272ac5cd0b822832503c5211caa184c5034e55890e123c03693631ca94d9620e84c8a56307cc95851dd819e47729b1c029003612149b0c6ad08a94d6e323866a9e973d2c3c75175814245d40a0532380da02340498e1909ce3912395c31f062239343958e3c93c34c9c4f0848500e601b4014801b26b6390c9919354a6b7121403680290036123c243935aa3d34d5472149e18d6e278242fc85f21a5005e00b800723d14d7e020807926bb111c44587dea6b74c8c720535980da390299ec06f00da4cf29abc6b314314d5624784951f4d4d4e3ee889108c94d468f680a0a69f00a400d867708a94d36373879ea69743a43ee829511bd478620b91e0a69349049275347a1da0d1a9a2c88b08894d0e0368e4aa68339240c78e20a67b203c99e8e1b00de01b499fc1871c414cf6037880f00da38a275fc02500360532407c80f031a064c757480f9d7e062477c41698536203c0b4527da4fa072299dc1891e1d1cbe06980c10e5d4ce606780c1046d4cde0c4818d1d894cd630989fea66701cc7db53318036009c37286e905194bbe42e838aa5db4bb49774a2b9456434a993c6b7264d4cbe039806f00da3c2c721818d1e914cb63738289265748fc1cc532980e201bc1bc83bea64f00a400d86b30d5e115406980c10a9201cc0368fb31c8e3ea424589e193b2184c4f0532580de01b47878e47031a3d324a9c9530c262522991c6af08a9231e3b788c70b194b1606980c125894c86038806f07ce0ee298fc7e3112e123c232800900f147de18891f68f871f0c14c505183e607d4828531d8eb21d7412e531b840a4c662cc81ad02f94c5e20b848908c94c561219313863e0a628adc52522b622ba988c04f01e6022a987c4fd0992111444688a2a61b146c23e51b18f5e46c2985c77f0f494c2618a80e32155229e26586fd11b6229a86cc3c505be4c240e3800500264362984c821211e212c3f782c5000e027a86cc30f21b14c1e03381fb0ff94c1607a80aaa6071584980c4330ebd4bfe0d1817ca5fb13448e949018cfe0d0604986bd048e156c14c88fb10820d0448086fca5f748343c749bb937632fc30b8b4ca5ef185c63e4d138bb618ec9418fe097ab2f541f849bb9a26468c1ea87b10ed21dac3b687410e7e4be492481c3079221d443888f510fe26ec97b920b07f14bde6898767129a157c92490a523a614648d18207066a4bec2d4807325ed4bee68990a50a32468c19a853f23494be697a860f0c222e0a97bc53f01b54bd66ac861717394bce2af8d109a271dac6a68617172134463a0873f0c0e18140e184c707923ae435f4cab838a3b024eac8ed10b5) (ReplayFast.packedGroup 6 0x39c01e81b9221220a20dcc6231d8600440c980e7044201cc0088ec30372078c75041b983ae064c039806d0256033c037802509d613947658ddf10da474c4aa8e031e2e13b47e581b91f923b362c0894e92ab13944aa874f0c092556060801b09ca02ac095806f00da13b430281b90eba4bb44a4839f087e0a244aa4ddf80e6377c79d84ed092e3cfa765c0c1003602ac0eb819301ce00f4067807300e201bc031802505e60bf40e68f3d1e4a3cac79d8f291dea1064874810b1d761f7a761c07300da390a503c629140d3ade0f18eb69d77024412387c49d6f03840504901808607740a04551900a2072274c0cf004a073220fc1e322fd00a602180e122e9004606984e90182121475b8549002200a420f807300e201bc03680631b7e390c71b8e211c82142c0fd8589082e4b1439c872b25ae38f433f846d1136154470c84e522ca3914776890105e638ea75bc011005201cc0368e431c82121c7234eb1811a018c18880e31d9a41b22a8c08d0622038c3ff43c1a386432417a83c089d31544008802909d201cc0368e431c8238a424386351c8d15462a88623002200a4274841f00e601b40f88dbf1c36390c720850b090e391c50f8eb11c3213b477683d11d893ac63f9806d00c6009404680e1008e1ffc18e8e3f01420764517d2a91c4d287e03680731c8601bc71085890a163aea49dc79509f113b631984ec8e5f4a143904551802201c40368e36802301cc03880111eea1544020801109d2107c067807300de1cbc50f893b0c4618d43198a2f01ce07c476c8f0b1bee1e7c76283d102aa3bb449c8f2f03b23a82517c0731e9124ee49d801109d201cc76c8f4903624ce249dc0d3143e030424285490e3a15440208011083e01cc031820d01ce07c499792c50e7201dc7dc93610fba143c18f893b11bd287e2a88495002227d60398fb29273063486180768e5f15440208495002200a4274841f090a0344039806f00c6009c8fb8f0b09c61cbc0fd8fb1265e3d2437486db0126141c07382d31f1a0c5c84847338fba01da397c6350e5d1546008802900e63e9a1d4c9270f1d00460088185091e122c0148a2f07520044245802909d201bc31a85511d620634761455193ea00421d4c011091600a40c2806f1e124ce49b54011891e122c20f850b005213a424280d3018201cc038806d00c6287c0fd858923ee3dcc1d48549258a1ce496b8f930cfe03a40088004875301c47b9858903f6142c2d580630a7a18d42a88f470bbe17a40738a1912721ccc50d83a90f1e4a143924a2f9d7e3b9a2a8c94f03f616ac31185dd12ae25243c78921117a15ec2a8854f02c6289e30e88dd1025287e0378f08942f18d47a34a118fbe0b8c8e447cd8f9a14a24a8c243052d10861608fd6805313a420f8073142e138427580291db23a84210936700e63ec479786090c0227b43098a1e884301b40398e4301be18d49978f4926ce10847974029942e1214270806d09d2107c03780291c363884722858912a23afc9b385df1c4e18243008a1092a301b406980c10a92234c39c93351c5d00a64a88a17090a00a400d84e108aa13a420f806f145e3adc22f858926ce3c3477986090c021a7c5134a2f81a603045174eb789c23afc9b385df0c12279c3078a1092a3285c24284eb09c201b4274841f01a60304038806f00c63abc7678edb1cbe07ec2c4803b01be234c7658eeb1daa1ce42a48635036e4cf44a791d323ba25443008eb69cab386c76c848f1db9285e03684e9083e1214038806f00c6285c28590031dba391c7878f7903f616244698e551ece4c947a6803f01ce01dc3ee88911012059c482800d002a4d2c2365003883e285c03684e9091e386c72a8e290c52400a881c7b10c81400e036806f1c4216240fd850b1d7e4d9c0c28e270222058c4098ebb91ba188250bc4e900e63b647d98a171cab06c475f4a1780da01cc721932f1d763d22509c9cf1c86125c7d349cf8922122472048118ed61e32274c4e910a91cce285806303f6162449c800581d20c4446f87f90fba001403b44e989d2107c941848501a60304039806f0e661524962881109223c2c2c08a1290234a0c039807100de3ed47888f7b1f8a162433f86a5142d1cce27480730e66107c941807100de01b403188111dbe3ed47888f7b1f32142c245933303f6162418880e91f561e5c49c863f11be0af43f48679229a4cdc75282db11fd2046039841f25060344067807100de01b42488f951e163dd407481fb0322160418888112206253c1d18fa1037e08c41f844e98e66107c941807300e201bc03690031c7a390c71b8e211c92142c2bf8489062207ec72084e9142614f450c84eb1c32395406780c1004a006c31c89cf26e208d24e7c93900c6061411889cf067e0d0c49680050ff1400e0368e1a9427121406980c10a92284c38e85cd26ae286a399c06d0e66386c399900309223b7a801c0731db11cce39988550f2e121406980d10182009400d87390a9218fc80183d102a51cce20f9283090a034c060807300de01b442a93691c8638847248dbf09121ccc720854909d23fec72ac1bf1caa38a29b4c8552506121406980c100e601bc03687390a924ccc7da8f0b1bee125c2c081911f4e253c2748ffb037d4cce42a9283090a01bc036848b09224ccc7888fab0b1213a47fd81bf26d2253a42ac07310aa)))) (q (q (ReplayFast.packedGroup 6 0xfcc036806300220624242818502564cf46df89171c8e02cc00284ff00e238dc72589e103f638649a784091d6238f2059c48511a5018e002801100de01b40598e210216034c723848709fe390411f81fb0b120a4471e816505d201b40598485002201bc710810b01a6391c00284ff090e390411f81fb0b120a4471e816110161fac05c80711c6e36fc06880c100c64d3c4698e2f04861f1420e8e4509ce102470c80e501461fe416d872b06cd0ba6059806d000a034c723848726463902148c06d00de38840388e37062203c499187f8847f02cc9a14161816601b4002801100de388408583491c9502e6059806d01a6391c00284ff002201bc710810b025606dc714893503da03bc5038161101a02e40b1416580920adc717416180da01bc71081ed00e238dc0318025105242ac110831d03ae28bc71f40d380da01bc0598e21002204ac0b281611026408444d823f036e38a449a81ed01a6188c50f8e4a81a701b40378e2103da00140388e37090a034c060807300c61524962872b0e724b5c71e850d01da02f211fc00500da390420b89cf1c9201bc71080711c6e12140398635258a4b5c286867f017211b20b0c00500da05940598485139e39240b0863501a603042a480711c6e01bc71080110216475471f8dbf019e4594200823a82c301b4059801100de38840858e2903da058c2be816082cb0044036806f01663884085800509d6386402184e11c8a141420e823f101605940f984e91c4d08fe046807100da38dc0688063004e22843f587c51d76132c1218e3b0d7638bc16982db05d2028c0718e3c82cb02cc036801100de3884242800502ca147408581630afa160c3998e4882cb004403680b309d63864021806f1c42042c0b28e2902c207b475b857d0fda20340b1416581660014008812b00de01b431a8e49037a4a0c725857f129d0586036806f016638840028011025606dc4a780b98b12392a059c0b301d2037c002848f091602e47cb8f9309d63a4a05cc0b301ce037c002848b0922121406980c101721ce42a4816109d6285c7d541619cf618d475240b98166037c002848f0182006c6fd8ea301721cc439b91990f3d02e642a8073000a123c8fb80b301be3a8c0738eb31bf6034406084ef08120d9c17c91c7047d02ce008803d00ee1f744048005091e004403780b31e1e042c1a48fbe8167058414887df0fd61f7444f8011007a0014248848501a60344060807100de009c27580b31dfe3c4473586350a924b14270871d0e723c540518f0d1e0a143433f83150dfa1af416d86bb05a63c0a059c7dd1012004401e80050922042c22c863509c224dc0b18165016602e40f9895309d23cc24a9c7dd110e22443ef807100c61074264846d0f8a17dc14991dd1e4d24de002848f090a15f4399d3270bd511660368005002204ac03781bd25063f0c2c4894e852301b4008812b00de06dc4a987e310560044037862305223be478981f10442075c2748ef2852301b4008812b00de06dc49a87dd1012001408582911ea20d260fd858902c50a46008810b0fba20243ef803d000a01c40318905122607b422c858908b61f147be829111bd05863ee8809000a123c2458491002201bc7d58fa91e12042c0b086351f5a3d1c2c4890482c3001424580711ee6123c7d487e510b21f7444f908b090a034c06880c100e601b40138549258a1c7439c92d71f26143433f8315068e42cc37e82db254e3e2a002c011090a034c06780c100e601c40378ec3000a3dd4785818913ea05849aa8fb30c6a1524962871d0e723ee47ca831501d242dc3f2885906920fcc11d416193ea004403780731e163b0c0c48005007a12146e68fb301d61ccc761801100de01cc78581890216121401e800513ea37347d980eb1f6e07ec280893707aa0834404816107464a5403980711eea01b40318027066e0c4446f8091011a3e3475082bd05e240f249bc06f00e63c2c0388f7500c60ee47d0831d074e24dc84b4ddfa1ae1e3a6e6c06f00e63c2c06980c100c618d42758549258a3a8427087391f72023406f8fb100ee3e5418a85090fba237c0fd8fb693eb3b0c008806f00e63c2c0c4806d02563ed40de92831d9a3eda4f0c0cf0182006c11a8237015613bc3a1495583f6058249cc33f07f9245e31a9338800b01cc0028f4889db07e44f04005922e3b0c0738011007a01cc0378005140e13b47854005800a27d248bc01109d2075c0398f2e89db07b449c41b983da039c49c4005800a07b4037807303e23c62002cec30022064c073803d090a034c06081b90a9213b448b800522ca1214039806f0ec6398c6eb8e031b9a042c0f19175087e2602002c0d3018212142a4819300e601bc03184eb09ca45943b08dd71c06382424b80931c1617ac39c87290afa37bc70685090009245e06980c1090a152403980711bd24592276c48501a603040dc85491d860044039807109da3dd439c871d0326039c01e80d1019e01cc037806300ee1f743ef87e510121fac42c8eb71cda3a54489891706220d241d1911f1d5513b606980c1090a06e42a48ec30022064c073803d003613ac27280770fba1f9442c914b0e721c74073803d00e601c4031872909da25547c08f83062a47d24aac0e70182006c87e44ed80e63e74049807300e201bc7b78f071f363d7c085925b256506e676180110326) (ReplayFast.packedGroup 6 0x4ef609c8ab4a4bb1d8c329925ca7770cfc3e953b9889a19ea69ecd3d27554ede2e185c70b962aca944d2890f154dce3b4864d26e641829dac76d0ed231e29d9c60d1a3534f62e285c91a794ec6376864d0d054ebe1b5876d07554eae5708ab50b822b129d4c4d109e14af604a809b017e033495e51998c9a1bb49ac4fcba7563f2c8cc93a8a75b4eac7e593a1158a227c6a753aba75e4eb49d553af9a8a35942dd8d1ca75b16c42e38d2aa26b3c447bd8e491f323b7c7d2831d074e06240749134a75734f42d78d86a753353c2da8d26a74f196413d867aa74b146498953a38c9a1bb43604c0b8eda1dac60553a18ba216dc2e68aaea73f4e7c2df85d31a554e7e55985bb159149e63b6876b18b51b7e93c84f681671d8c36f80b2a73b146c23d4b81a73a184c30a8b80a73b358430b8ba4871f04cc1c753138f5a4c4a920c74124814dee30a937aa7370d4415e53998eae46c232fc7830cbe1d7a6ccd3991b3218445d453998c1a18545cf5397865a0b4a9cad38f0cd94e4e84a84f8a72316ac3c7538f9fd21e229c6c45f02ba3c2a6abcd570c222e029c5c61118654e262a98bdea1731b8c85c47d38fa61e2a9c3cce50c222d4a9c2cd5b0c222e129c1cd530c222df29c0d3810c2218345bd53819aa218545bc528da51a4b9a682c60f1a094dfe30b8b5aa6d3185c9b448a78272229a9bec60f17354dee3068b9aa6ef183c3098d94a6e3018422a536b86d64dd29b4c6130c1e2e529acc45f0b764d629b3c613165d4d669ac878ca6c321ec48f5359924e23cc3405205841a48129abc6470ed23faa9a7c36b0ee222e29a5c6151ac94d0e490885d07121d147f5533b8c2a30d299cc783077d4cde09c8a4aa667184c5d4532f8c262bf2996c61316b14c9e3098b16a64b157c991c78502ea168a98fc3611b994c6e29e8640a23714f431d436386c6446a989c7750f454c3e3b4878aa61309a4980c36b07114bfe21893009aff16c42e18d7ea5d7146406d52d7866e0c0a967c4330cc94b163bf87a6a56b16c45c452a78e521e8a952c77d0ebd4a56869838b06d6314a56dc219042a2b6a890c3cf2241229e453878ca4f3137c28884f892d325a45ad52718432296292dc3cf22b5239647c88e525cd495610c924b87ae2342921c7ad2005488e019802302a114ee29d80daa4371d843db879ea3fb158401b50e3a1c61e228fbc43309bd47d63d888c2a3cf147439051dd8f661e8a395c64d0ed21caa8e1c519065e470a8e4c77f0775471e3bd869aa3870b6401a84de9d871da476192d8a377170c2e38d3aa36f08140ea51b3820615228cfc5370c753ee62e28fb8a33316dc2e68d189bbf377c1fe48a7914e24828cac5630ebd460e09e8139149145f629e90baa2eb1eec3204e8d9d1a06fa8adc7612495452e22f8680a2430d5418550fd889e19ea86cc5c10b5a34b239dc73b1fb50a2e229828b0cf5435e11885f0a18707fc06d50b986ba37324b4c21715450016002896893b300144ec50b38b6a352a848c25306560b6283ec0c501860b6401881cca0071dd43d34fed8232054a7e5c5c10b8616b46984fb98b8216b45574fb78b6e2ada7d8c1ff04753eb61ab830a9f4f23d496c4fa181d6456a7cec31321b110be2cb842e9f3703848be4f83822e4482497c0e3125d107e070841e9f0303ac98f4f6f88324c3a7afc08d26113cfe07892549e7b03ac8f34f3b83f246da48ec50312391f4607587d09c971dac7254901821a2402798c04521713cae07280a09e530c9c9524f258bbe274a78cc7b10c7d3c5e072919e858b0c64162483f81de20fa517c4fd145d24de07b89369d6f010c75b4f1584024bfa789c11f263538460748e109227019c48948ff81be23fa766c7b31d993c3636c92229e0f0cb41774f0587a24b3a4dfc7b7137d3bd63d79242902f1eb440b4eed86563fb2775c05905193b9e35286b508f9005e33f80169db7023c04892029d9b0f9c9854ecb803e00cc22a4ec3a3fa1e3275dc727250a1e3a758c0e9002d3aae83e80769d2b1d741df4469882e11a2746c181230607023e1c519065e1b2c38d4017802e1f0a736c77d0abe167a731c05d02a5392e2d8854d0b21391609e8a730b8e2a0a71fca4d1496171c52e4e2f957218445264a178076285a706c1ad097e4c42704c051236537be32f80369bd3108c8b44dcd8f7a1cf2517c4190991287e346930c942f037c93c8076940f080407a919493eb46ec1f849e187a24cb24e7c6db0cc2135c3664953807a49c249bc2ed126b016c05548d38926011c07284ff082e234c98b88932152222c45784450b8a1492469c493008e03942d985b9088a486c292489f8b6616e42df8d6490ab015425d808a8e6f08dc3a182348e671da432392eb0f151cc6323872ba6e61e2a35ec67f262518ce3f6883104e513a63a7874b0b51116630384de883f010c20f42e990720a5a148c1e5044108fe0f680ed0ff10596319879e82c3437c42592b481a702340498e8c81a30c5446f40b98ad21d7a059c7af0f3d018e3aa875d0785004606780c104690016008806d00c602cc002818903163922002c0b3000a01bc0368e2109223c42059c0110256018c99e818500da001403780b31c42123c48b933a816700440318189016601b4008812b00c64cf40c2800526b2121c48b8e468167018c008812b267a061406780c1046a)) (q (ReplayFast.packedGroup 6 0x1554a2554d1822e05faa67c20903014bbe09c92eea68705d40df5241a6861cfc9205343a6861e2a9a3c0e9268e01eaa66c5570f89532e030828ca9934eac01b81470735531e3bf8379079a46b482b87b307ce01741de9007081d0eae1d583af03f2058aa62c75d0eae168a536ca6514d93e1e3b28f86a98718740e4881b11ad456e36d915aa983152426984f6a97f0f348d654bd850e46b2a5dc267219952e6078850120d9520e32488e711ea520c33654b780c23a427e8c5070a02143c7e851078c023c9a758c3111d61426e0ff80970206426a87bc0f1220d31ae03290f698d331a43068c6aa96b0bac3cf54b3807a04340eb80e70392508c03c54b183f61604a2553178a164c5aa57c4ff0b064c5aa56c0fb0c8552ae04c832b01b552a6282841d08c9529e08681eb03910b5616a82d104b61b32a52c4170912528e2bb8444a9431954367549f8e061b3a7d2cf7b074e3e92a4ec0e900f5526e3b5905ea9331aa44da4295852a1a0aa4bd49312f9525609e904ca927184ca48c61512d9523e1b683c8a91b21c4901548b8c2625f2942d2850f1552263ad8753077d521e71b867f1c8549ae935807aa6171ebc985548586e60f5c1d55483a7be097c15f8302a2fb1b848be4f8189fe3e021e0c79907813cfe18a8f3ea703061ca41521f879a487a9b4d36927010a2e374828aa3871b2c8e14f3181c63cc296fc6db25bd400e3d690029e2b045c78a54098ef2502273bc0931ced425e0339096a0a307ac8284e45826a3912a41c1ed2895520624a804100f14ac604792b0869b0d6c1a680daa0071dd43d18335200551fe2f88dfca8fb0144045524d87a24932a3dc77b0e321e92a03c7b1280d51e61e8879ea80f1dd4a035473846651c2906d20d0f150fee19f83fa966b51cc59a547786da51d6099905ca8e7185c63d520f8e12483aa38c3eb07d2036aa37c08902ea17840de546d9dbe39240c48f10a8d71b3c776869aa8d3025404d84f6a8cf025c04d860aa8cb49148da84f0a8c705dc2d154619f8616247da542b9aca50aaa2fc16d077d51761eb83f6a8b71d543ab81289f3b038c7ce54598cb209eca26c29f04b9508e40d87dea79307fc436533f80be0542964c38110d946563c293c89f0f0de492f42e585820b927b0d4230b62171c66d480f901e38a499f8e1a93ab27543604f5985ba0fda7aac78123293a667c292c91ea93a4604d944c9d0f3a1c7c38e9905c23d82743ce8705ba0b8c7484e879d0e0b7c7ac5457983a183c61048bf8abe22fa191c32306521b3aa2ac32305a1514e16083c6a8a308140be4f2b808e3caaa27c205023e05eaa26c425006d512e08581629f1b0cb416c4f8b877e0eec104817c9c773e2c71d848b1f1951262c492b0a88f16ac2d38fca9d673acc71454458f0635943af5443807a01e29d0c42327554e7e9d0939ea8830efca1fc1230ebd50ae3c291948e0b1b4c38282d0a7570dec1be80369acb0dfc1c080369a7b34f455685d11a3934f62e585c315650d0618f83408b9f34f49d585cf1ac934c6698942aa87b1e142b183810ebd50ee0ba83b8942f392450b8ea4a8731d741dd54378bea48dc2f54fb99f4a3e641fa8f4e8b6b3ee42da543582f248d2a19c60f199950c608d811d0ebd50be2a484f8a85750ac6784d319a6216c469885cb1541509e15b8398959f509c2d885cb159d507e2df8ac29a63338c2df8a9e97ef507c5fb85c90b6634c2a16cd7915d616cc6c7542b99fa16cc5554a61a856171c2e58a60a8572f5c2e98a62a853171c2e98ab694cb50a42d885cb14c950a65ef85bf14c5509e6a585bf15812f66a1385c70b622f62a13cbdf0b762f5aa12d4250b8e16c469654259a4616ec6a5542399b216ec6714d29a846171c2d88d28a847350c2dd8d1aa843138c3cf541f9a9e2b142de8d2697ef2ad42d78ad294db2fb45fb85b314d9507638f87cca8370a7c1df5419884611faa0bc6490d7d43e628c90f8a82b05747885413a7fa0e62a08c7c5067a439a8a5c6ed2295503e3d8863aa81b436c2944671827219c2a05c5370be150263db94078bd21e42891c53722454e262a79388a417482ca02c53f0a5e036aa01c5b71a8d4906920866c9bdf1e043af865d8cba37ba32fc65f006d500612f83a9875219b29ffc5b70b862f7a9fec279050a00da831c78520c54fee37084f8a7f3158492f53dda1b614927e9d3dd1fa54fde44387e88753239c1d453f5850a0e7a472c8e527bd3fa67f4878e82c30c3c0b0536b8eda4daa9f9c50909914fc63c48fe99fd22702564c5cb0b622b228c6c7af2319236605e88d90c394fbe47588e3110a24241fb93cd0e454fb65fc860f17c54fae15783bea1f3026c87c53e986d604e41c553e784be0e629f2c6b71a354f8e306861317c14f8601a80310ad14f7e32486c0a7bb270442888eaa767184c9d945b98c2616e2772d3011dca27029edc36b27b309a49685115a22a1c9a9ebc33f1fb24f569e983f6902b217440a53c789a218222dcc60d1aa514ee28c92ff09bd14b6296853a8b6b16d468c85b9155934ae9e38d2b0b662aca8ccc76b23314dee9bd8d608b9f173c69353d38faa220a9e8c6eb26254f3e091817ea79b1bac1ea8816a79715849525065898e41929e4c5610ebd4f1e2d785c9159116d62da85cf156d4f1619f8722a78721ec48353c19fb231f29dfd08f0f91) (q (ReplayFast.packedGroup 6 0x167a1d5c26926910d0601c8133150e0dacaa0876d025e04ec3b2876314f61e6c3cc83411bce0eac6df82b9057637941348a6306160c0c98886a90d6a12bc26084bb157e37dc278867f0f8638021d5c94b07561214354807d157e1f74323934925661e2c399913912410eae2d58aad0922125c2e68df71bea36d455d84232a9e3b9a1a0c039150e0dac4a589470f361e6414782b305620abc6df8ded1bca254c13282690fba298c40487c106060eac3258fd510d21aa43528915083636d20eac7652a6e311c2e58b77026630c201cc341007204ac2d581d50112070411881bd12c651bca9a89a0868307542d58039011204ac4b981c1045a1e6c3c9834101b20d3ca38840c868307542d58039011204ac4b981c1037a0804116823101b60d04268936886830754044812b0b5606f43a7834123b6182a1a0c1d5011216ac0958039038208c49b441d58072551c2d587630f361e4c3b0879903aa01cc1a08085010255144e98fcb1fe21ae415c82bb08f2104c206822724ee0c0c9c943418b5604ac3b081bd03820804118822d1f963c740b789630ec23f2c03987630e9a1e6c3c987990d721a4c346867d08f211dc2a480db069e103493b86cf039a4abc6ff8de71c0237b46f58ddd1bf23f440fb834083ab00e42d5812b0e961d843a781d5038208c423441d58f361e4c0ea82bb082507562d5874b0ec21d3c11881a90b4a3f2a01cc0392a7602040ea95450ec6115421284152a8e1d8435c82b905660aec33e8de51bce37b46fb8df904860c442828299214e11b20eac7612a76551c01c86690ec61ae415c82b30576379433e81d51bea01243b187650aee351c4f48c3113ca10ec1328de71bda0c4414c8b77107204bc3e241d5809219f42d58df50912124c6fb8dfb1bce37b47f8806904860c44aa58299107241d43f58f311b9613946fc91d3012610643e5810b021a374c0ea8ddc8cd337d401c953b2a8e06143b187510ec21d942bb8d191a4e30ac68f924104ca19a41c386b905660aec33e8de720c637b463283110eda0a643c58839107a248446789150baa1834087841b0f9d370e1218dbd86220a626ddc7df1b731fac75b44698b3e3f2a01ccdbf2a8e54ec01c818508d236d63b187611bea1ae433e8db51bee124479e807d1bf61f7427095509b6b19f4aa2868d0d26016c0308e011bce372c6f2931501be3aaa234c12b0b5607041068dbf2a8e54ec01c81850ec61d843b28577092e34646938c2b19b2347c03e8f1d0fba1ae463292411122422c33e920d04ca11a41ee8df705321a4c6f340398ec61d8401c8007007a010c02580491b8236d46dc86b9229e139c15782b70cfa13ac6e18dc51b7636f46e3850506221234892846aaa7702242d5953b02560702aacc8911111555e27f8fff2951555606f80a0a6a303949a894a8aaa70aa415e5551912252a46fc553baa7616ac0448485030a1d2c3a7859f2aa236fc6ff84a7007a01f46fd87e30c4a233c2ea55518aee12846fa553b8aea1d84106874b0f26338c6a786a91a924c3c495888513860fe2a40c0eb290125cea9d8972aa9f1e4c29a863a988f1d843b28c46aa8f551c2d587932235553606583f0aa971e4caa4c2290c7d311e62387611a9e04f45c955478d6a551a906c76d2419551e3529547248a1d3c3029368aa8f16ac3b08fcb0e961d3c2cf55458ec644a2aa1c74b0e9e08042d155418ec21d9461f8ac502662e12a9fcb8502722c82a9ec765127d54ee3a5874f00de01cc2d255398c2e30fa627cc4702722b4a565c5cb15952ba65748139189d54de3b28a77149e04f455b55358ec228742e189eaa94b012ca5249a18eca2e24621813d1a8925ce3b289e712e604f44d0553385820f2aa98c6dd0cb61b3a944c64d0dda4a2296bc3d71fae0fdc15f92d6aa5f0cdca41552d8c16476c2d44fd385823f4aa95d431006d47ee3d983cf07ce47eaa94ca530c2e2aeaa92c33f2a49549e19f878b124e24ac3ea88852a4b1c8c1fb92cb8dd64b2aa91c2692481548607490e8aa3f1c34766551d81f608daa15d42b006d546e3869312aa331df43d34e2380ca388aa8bc36f0715388e033806b1c455456074830f048a00fc16e8345105e09ba111c629044541ce1fa831320e5543697485c7271d3c760ba81bc9ce7543478e8e72a1ef140c87b551390721fac798551182320474303550f8a7a13c2a86c1e31ce536366c68ae90b6635caa1cc7552871005e2868016a6bb010420c935d2a17037c03d5509865e0b62a83c51309011f6e7eb83d70fb54a163d994710f4d39ee31d81030c7d39ce73d81d71ce53c760ee8f1c8e4f4a143935505933e264413489fc8c67011417186331e614d069a08199031a3c4240dc81b03911176035845d11bd540e01d809eaa0304440b154ffa862052aa7ed2b705a153ee10391caa9f300ec0dc54f7a56e40f2876d0ed068953d624e8de8a9e710742828466a9e300ec03c54ef8246060aa76c4c70c0953ae1b983c89ce302440478e70a9d3206c4134845848a0b74422506d81220c3c16e906ca9cf01547fa808b0972190aa72c88f0fe5538e35b9310a9c32e8c52b821d16b9537e84282ed04b9514608f945082a301440a854dd830205fc061801f0115536e28b842b0905461e2469186a9431b64a5054d980ce01a41d754d78e4228bca0b54d5a6220af2a69c80d0f8e) (ReplayFast.packedGroup 6 0x3176493886107161e3c2ba8d5097ab1f543918337067e2fe4a41959093631aa45cc49afa4164bea488c7b10e2e1c643b689111902468c9c889b1135e31741f58bd4a7234b94902cce519e7185c5ab4c8192221dac3b68c8125ca33ca1fdc33f07f64f4c39149118dd61d9cad2851d0e42242c4888923110a468490293911e3156963d88767234218ec32083d50b56568e10692fa97331da45cc55a19a362da630b8b68ab3f1da43868b999aaa185c5cc4d979376365aaced59d026a04e458f559d970604cc61e559b913e2de40998c32913f04d409c8b148b8b227c2e285cb0ba23512975c09b00e20ccc97555998f2a1e7420645c5913e17146c3551d8a6e13e22e2c89f0b8a353aa36cf0f1dba06247234fb783fe5472564cac915c22b142d68ad29c4351b47db8eaf032e38827dbc1910316386a564cfb715922aea7dbc5c31f6d396672984951cb14ece32d86550d7141ae046830f05be41aa9a0d341276551d61b59474a8f31d94a3c55978dda1c82acac6e70cf5564e36e86ccab231a7c6c8558f8c924daa7efc36b25de24847ef558d89b2466aac5c0ab018a03e481b82d2a6973aac30b934aab131e54ac3c4f12b0b42c427b55838a0207f446f52a3866a4a8aac0c185029e203aabfc11910d955f677981d91cd555ee0f190728013140407286010392208c84788a90fde132400480a0aaf30ca43968366a35303bc8d45577879a415a310c6290c4155d62db85c319c555ce4578524aae3010424a9534aadf1a3494e556d835605f2ab5cfe50a9155a62479534aacf090c01f953504e620d43f2515389fe121c8a9556581ba01eaab1c6550cf50a6e08187290a2a0a6a7e6c4231f994ab60f892aca18f041486355618d965422aafd0210fc601f234cc6c708b11a5e34b86990ebd557636d91e2aab71f9c45a8918a1cb07c4872555180823e82aa7c503064242aa8c3c4ff230d431e19490c6aa8f039c0cc8078aa8b008c0455541890e46123fdc7fb0a914ade2158a1ea26f1cb42a450c1a56e0b62241c58908d50a6e25e913682d303ac63540138a36120a007c209030500360fc8067074e003485590c11076004c14d400d801a003c0b4553d876a060ca1fc121287d439628090e4aa771c7c1a341ef83de0c4c46f553788563fca932c42724c954d6075807aa76f06b47fa48fb85ba23ea78dc0f10a061c7c294468b8d163c6a7e6c4a1143d396e8d880da9ca7396c729848f1f99396e243848b1cb5173e2e78d3d9a7a4edc2e985cd1575294e5268a530b862972a3ec39920ae01740a653618dc60d646da504ba61e4d8477e4e739ce6412aa37c60f14a150de2cb85930ebd4ece7a78e2903223be277ec6470d0939a677e82e105ba39a277ece6505be3bf2958c50125614ebe0ff8606a72705cc0de4aed8f0a168a52fca5f27262bdc09c8aeca72704cc09a8bbe94bf298c520813d14bd383e3c987610e9e1904a1b4833900e20ca398c7311c1d271606f89c4a71f015c0a9533380be054a8d7c1f32042423c4158163235e0722963c05b2a894ace2128454a29f0054232513994ae2dfc09c8b1aa24b03fca3e51178aee12245564af597ae185c57a502fa76634ca655c05f205d28563268caa93f30f549d749eb93d616c42e18a1493d727ac2db89f8a0870b043edc33f0fb528a67ed90431fad269604a8099134925fe4bf86170c2a39744fc497f92e2184c72e897e944b28a43078a0a930b2894308898492eb18444ba4ec985c20b7c76450a78076445ca854e178a0a4b1a70ac6e5257a113ca344e139c2a429c70982dd1c2d429e16f82e11c5938e63de922a8a7314e422a48d7938e235a51ec1d90441271e45084c89333266451e82c1138d385670a8e2b05c638e283bc09b012a14dc27a5059a48a46d427a4fd19fa22d143098b3e9fa3185430b8cb69e7b15943024f1d99ce18545a94ee7a71e4b9a755d3331709391630a861316f9382e6f886110c1e2cfa6f8cb430c2e32d26e3c4d10c09371604c809b22f136d61e8827f06050dc61b8812f0715344e3549016988f1d8c3a6874b0ec21ae4158869a93d30bb484a49e5a1c223fa4d0c4c7282d252e07d928e928f1a6c35c47cf821607ec0b14731891e382a337c0eb01d237c2334c76d20b24c02234c74507110d0644888c883ab445ca54413b81e20d1201cc0392a7a16ac3b292ed03aa0d0409d81970cd255042e985d108d204cc5b2873116f511a63b28468827700e43b2876314f61d84337813b14ea15dc3e74731a346503c1f783ed1fc104ee01c866f027a04ec2aec615157504ee01c81d506821d94976953d0b561d2c3a8813b054a0efc1dd81790f2618fc31d8e7b280a0f9411a413b807219bc09e894b128e5504097813b0eca1d8c53d8abf0ed2191c3c5892111c6493c399838704ca2454308841b0aba0062337c7650ec629ec3b08a4d14ba38fc52185770ad61aa452b86470ed21e2c3988921070e238c337434180721d943b18a7b0ec20d042b58669134204f452e8e3f148a1db41b586a90e62295a4e9d0770cd5268633485770eca1d8c53d876114861f3e3e78e4492e71e4c68947cf8eca1d8454186a90e6629f2334c7610eca172c09c813516410d0601c81d50eca16acaa08669068229d42e9819708d330ac3a5874f08d119a6aa085ab0e961d3c52685d3032e2d94234cdbf095e))))) (q (q (q (ReplayFast.packedGroup 6 0x564458e4c19969a04f460c45a18b421812ac8cb4b027a32f2685c55f24921df48ed85a2974b081c4494adf856242441804319863a0c647b54aa7954e342c5d2821515bd16862af924923b61682abccfd505520ccca505081861e420259dc617167555b62af92490efa1e9c952954d840e475aaa5d53125c5550692491cf0c8154c68ed9248aa1f1d5c3a8875d2181542e090800eaa0704940e94a3d83d628f2a14c65b285152ce08195da9e7b07aca5944838a16120a26ac4d51e793bf63b48efca43b1b9490e4f9d83ea3e729b2c50526c944de0829136aa0301b4ac854f189fe55025eac62317a952c61da95309a671ebc69954ab820a55e2a53c2012ad9527e064954ca8931b84a8754418bbe552a98bc0df29e14b7601d950a9f93062ca584fc78afe4c5a7ddc1d7294d3e0e36b949e9e7f01c4a554f1b8f624b726bdc4bf1af539c60468e709d2b142ca244e5987025102382c6d70e09395e3b5935897ef007c7c14aaf955e2fda4ebc7bf13ad289e513944a9bd3405c6f484f490fb017443e4a3d81c228f2729c1f32a01240e44d87e700ed215e113840a8ffb190c3ca84f08d7b0b7ca81446780ce07e43fe421384861af4420889b0cfe14348a98fab12063a94109848508ce107442b490384861af484587dd008a55a4724951305763e62109c2430d7a210444d867f22a63eac109885789ce3eea109c2430d7a210444d867f1cae20ec42b88b510720c7c286806b083a43ec4818e491f324c440788f3f1e36394c2ad82131e9d395e12186bd1082226c33f808d01263a947dd84e51f7a454c2738faa9ca740940d48edf1e22012408587c4920719fc98a88411136240c15d8e48880b081c93b43ff87fe10143cf4e51865e1b2c90047018eaa3a520fec1fd0e01393e7278e53092212342448e509c9f396472784970926395a727cfc70932393a72cce591f9147a68f48fb2ab8f1b9429b844f09e1446e3dd911aa4e31ee4ae34aa7954e085c10e8b5e954f49c455355e187ae4a1a510c15d1441577e2558a1ea50f0dcc78f519fa50e1e2a7e7c4871f9d42262f3919e82b7056c0ac9088a69b1d8c9a655dd87aa4bea468c3d729d6075c46855db8a2a4a8aaecc5bf2829575e8d192a32149575698d853d0dc21eec43cc229045e483c3d188790e7a1dfc93d4c3b80b64c1258ecb1d0c2e30ea98dc7bb26353f3e32386809cb339647e755d388aa016c27a529fa53e068289bc515226d5746a64814920ad472e8e58608ab9f1c4c8ee54298e1a478c36a86dd1dd93c063bf8f8a870704841c14d2b89b218142b3814d00be015c96f4abb8f7e48aa557caaf0b7650a2557caaf0b7e172c68c4aaf955a16c455745b58b6a34ac68e8abb0b7a3512734c05f08a9399e7808e691ccd20560ae8814871b0db41c655cd9e863bfc0c68e36ab970af4ae4c3310551571e1e695c587321d5c3c84c8187ce3202ae1c61515ed570611695b6aac71b64ab155bf86e62452adec4ff0a4d5396023844529ca0282234c26911c62174234866cab7756343ac9224ab73019c032819eab6f0d7c20955b583da0882ad9c19522c152ce0c994b2ab6304cc09c8b52ab171954ac686e52ac64b7c126805905e2562a96ec77b25171c5c3d14aed95da4b740bb928aa74301cc9d055af8c0a074aad6c05f24461152780c09d1cd23bec1718f00ab57027416f8e989c6300ec02280471c6156a68dc847aab4f0084018814ca37f03148df55a580be45ea89cd1392b4a04d409e8a7cab4b2afc0998c38ab3f016c8bd559181f64b821a0c50b0c4e15fc23283410ba945563bd87a6912745543d340b191261f7c23280b100f154c6104833107e14d8e28386270c3949fe283927ea6a755a427f93529c2f024c70b527d817e032411d522d85824e8a8fec11d23f93ae63608eb9078d197e1bc8f870cbd465e90b82892b29433e08c93c8902b04cc0cd881520993f9636d93629b2f1d2c7f242d7806a0b4416b832f139d365626c91969b27011c07081d924f935ee0d991249aa31b849164d338e061e9267fc3d7042a4832646c3d127560e7a624c3cd07412e561e694bf00ba415a3a0c3790e0f05241ce43c987921da45ea8d930eda32343b58d7b054a1aa469987070ba650eca94470797aa1da46c9869f1b221aa4699873f0f1e2484471866b087e35421e4cbd507922fe43b48d930e0e1db4646869f1b221dac6bd86a91a660a947668cff07aa548c624891115aa174c97d821517290f265ea87691b261c1c34f8d910d5234cc66383d50e82365c1e382bf2a6236541e4887f11c64ba46a843c997aa1c1c3b68c8d1d9a33fc663874107aa365c1e483f903b62e526cbcbd50e0e1db46468ecd19fe4e446248cc707aa21cc438904110fe434c1fc81e51729317610a92fa97ab1dac38390a5170e185c6a14b9982ea177c7f1932294431e3c0cd87d7125126c63cb954892230de483147078dd6567c5cc87190e2e1c1c6cb89111b2a26c46998a21219e1e543cb87b319fe2f54493878f0b8e3542510ca210eda32344be87410e7e0fbc1f380db19fe564419b833f17f21a7c6c880a727223124968825f06020afc36088f518b956463b68c8d07ce33fc1ea93d50e454f4e3749478a7230f4413f91aca19f2e643838d971222433a905c6e90602470c27a50cf8ed654646bd4c81879a0de4a5f90cf0819) (ReplayFast.packedGroup 6 0x6d431d4913830a4314a36409f85be038c76e80431e1e042c04f87ed100a04fc0c2946d0316252c2618fbc90073b74787810b070a3d340c3880312263a8a499cf67073a44c4170837b1f2e51547c7480392660f341e88f4d070a425472382ef1ece0e74914837b1006031406180f705a20fc47cb8f8f1f460fd4a8a480392660f44177839d0eb61d5c7a690951c8e039c0db87970f3a3b7478781870156016c7d4867b1006075c79991d7216f081c3d348039dba391c01e838514aa200c21f8a4c85df016417780aa92673b747878f4d070a0e844998ea320f70164177827f015524ce0c3810b1227010c0f180e108b704fc402893285df03d47a68edd01e6391c0c9803d01ee3e5c06e838505de3c3c8ed8f33021a075c0f5813f20f6201c1f983f50fc63e8c85b94b11ef10bbe07a8f4d1dba03cc7238193007a03dc7cb80dd018603141c28157021607b40db845b079a0bbc24280790fba1f7c3f1880920f220ac9c08913028615f41d183f11f460fd41129103247a16b47de523d8d6e17ba177c0c50186037407b8f9701ea3d3476e80f31c8e00f40c9845b079a055c0db82ef14962a7410c91031565116e0f68edd02160e1482b839b23ae3ccc0eb907b07e60fd41f88fa285df03d40798f4d1dba042c7238193007a03dc7cb80dd018e030c062838505de3e3c048830f08b63ccc0eb813f100e1f8c4a9445b80ca0734019845b0fba426222dc1ed1012237c9c0857d08b611ec7d951d58572391a84cc03d01ce064c03b48039c8e3b74787946d0216200a7d3c10b01c6010c6fd813f1002201440487ed013e0b7c7c78eed29ee3de48ea8fa29d57024418790aa940304142a442139f8a3da47de8fb504263dea49ad365213252a2483c4f5126a13c239fc907176a3bd439f4907920e2ec439f825717262e142a683d116422d3c1b6876f0c8e22e447086b5247a2dd2483c6ad0e7f095c5c98b850a9a0f443cb8bbb14022dd42d789070e7e1d9c3b78773176a2ce47558f1b2b163e9c5d8558b970a26344c7843f0cd623a446091a10f4615ec19a83ef1506501406d822f0c813e9e12b8b93120e1dbcacd4907a6962e1490a8bbb14022dd412b8b93170a15341e88b21169e0db44838bb1087e274c3238bb50c8a19245dc870d1fc9241e4c6898f120e19147d395db17713e9e14584d50f3a496426c958d09ea0b341658037280a159c0e59224920f095c5c98b85177628045ba854d07a22c845a7836d0f3a22e445d890711e63e9c5dc865524b213647f284f523cf1bac8f34fa79776452cacd4a5d8a3a440a500c3cf04ae2e4c5c2854d07a22c845a7836d0f2e4d2c3078b9f2bc628045d8844f0d3a5794ae3958b176a22ec2638fa7177128063cb83cf07a2095c5c98b4f170a578c29b9089170a1534590836d150629742d990d310b6218c45c88c10c9215ec5008bb8abc714dc590836d16c61dcc59c91032bc608348448a5d24d34bbc93455e58d3a2ed4227879b0f2e1e74322864d2b2a2ee417f958b2a3a2e7c3068ba8abc70f54aeec77f2341576e324864d1762566e34f8bb4aadb021415e550387da51eaa75d5a90d3521be1eb886f2659496617982fd24b2139c8cd54358e1a478a1e1c1d3024e00cc3c2950303a246dc06b9435040e0f0c23e49b18f8220b4139425784ae53ac9b4425793620f3c12b87970b5654fe3be87a71e32523e1018892a4670f5c90649b1936214f412b85ab0f2e18ea73dc09506012d0e3cb85130c7526c6a759233136205d43cb82570b561e7431d8e7b25064c8c2d390110a262d0c0ba87850f4e42941f692770da63f8c38d523384ae16ac1e787970c7e25c40bc8203298a48caa2bca750c2e290a562cac50c2e297290ac60f173d45c63ad875902ee04a2889c79b0f3a03ec39b4cf38e22478a5abc60f19e5095e12b85df0f2e2d5c31d4c3f80c245c24d8c5df13612d5e12b87970bbe552473d83cf0f36468c5ab94c50b4e40448ab9195214a129c50f4b5782ea258c8a390a496871e5c3ce909d085640d484482cb0d9e1c448da4a79ab362ae409e8a7892e339ec88942578f2e0f3c12b8970962b1a248d549719cf618fc11a888184065462439c7a7281e52cc78c425784ae1774a7583d10f2e25c458a861710e60f548d1487391022ae45628a97038a523c43989230f1d220610a8133110218446ad488187f221fc440885d1246485258ac617187e29d43be87a7042a57724b8d4eb07a225c44d7cb150c1e2c424b8c3d10bba176c002825729d61e5c5a18b3f170a29344b8877d0f461e9c1b6833507aa3d2c4d7878d124224ac42e8871110a0e241e383f907ee097c15f820d030e0cdc3208e750602145459480f907de036a4d7c3d5066a25c43b68b2907de26ba5a1c6230c1e2e7c5288b430792227c82f4257a9d60f441e78b570f2e515c30b8ce5153e32a4099877d0f4e0db40e290d307aa095a5abcb570c1e2d4aa75c3cf17494cee678861716c52a0e541953f026a04cc61f4a83958a297409e8a82a0971da4825532d87ae53aa5d2c79724921df43d386ab17494c9e30b9326a46b4cec588455d8c2e15722d0c55f0b413c7678e861726591a5e26c84f487871e6c34b83c28d571e142af879b0f2e428492487a72ada0fb41f78d0b0c0a14648ed84330d8e073491a8031085e1a5433286ab0e35306660c8cbeab23)) (q (ReplayFast.packedGroup 6 0xdac99a8388a4571b6c915536f8022009400d87bf02a605341e692bea61f0044037806d046206da966c13920bd4a6e37591dca52f1b8471c52898266416a4ecc01100de01b411885e7037d25264ec8949129d48f637693c4a3db1c6c3d151d589fe11928e6c33b227d465601d8fa0a31f138c30251778efa17c24a4c5b112913d661eb8f591fad45be12b879ea27f1da4376919ea1131ba4185493d8c2e256a008c011127a252449e9089292225f249ec011227e185c49e513f8c2625f4844c0050f624222879c3d707f13e9607380e921c5279e7d28f10802306140088ebf267900460c2801093b3172c2df89e6800b276430b8004941b283430b898ca18b191c2a6876f218710fc4e950978dc651e2846c54d26e941ee3ac922094731e2449088e327e2493c51c49ad8ed61db44d64947855e251a837c6cd0da60cbca7e4fc5865a543a0d0c21b21c603a40d04fc1a79a0fda7dfd4cf2485147e377851f0e412fc69ff8bf10b622f8a7d4d13b21293e9e04b90c29f471d3c3a881289ea31e4c31d4daf9b5e46ec6b14e8385ba3a0a79bd1dd07e13a9e7a88ea703b23cda7cec50d08d53e5e3c285a526de1d745644f8f89fa149486d80a295934654a1545c58b8a2b2274ac08f1d2910c604d84312ba13e1e3d8947a9ecf1d7c2b2c5670aca00da79dcfc50e3e3e62218c4311f0d3c3e374951c9e0f140c38f852a9d930404201836690e71ec44394eb19cc64ccc33d4c8b8f16248447b919f05ba1b02422c7690dda4c3c5499357233e249c42287d501e21c82549c76925112a26042822f020d2a062df8f4a949f151c39e4247848e0c5c16349659f76508c84c4963893e49124afc3d12599254e77690710775252e2d8941e926753c48f691cc9227023c879483b8b02394a401c48f1d611af606180d70a9116ce03680512a5513b62dd85c717bd0ed61da95c888b7157c2d142ef81121ae2162d59d14b604f454041f98c2e293a0e3c1c703f22a4c2d88a8883f316cc2e58c8a838f2a1c63885bf18fd04967648e5e813f3b741c2809f23b63ccc08681f907a20f340e383a324520bbc751804303ba116c09f8801100e206484581251e0e52c41628f8e824b0774086808f1f4607d48c781251f1d116e8ed8f3303ba061422d8f4d0326475222dd1db1e66080480a91bf046a391c94c80dd02023e3c7cb8f9d0d7a3e8c3f694b110760b168378f78838f07e41e683d10f2e027c8ed8f33070a3b740e38121073a0bbc75182c5030a116c1049157299d116e8ed8f3303ba010c0868fa303ea116c84787ef09da3e3c7ce8f97056a555472344eda3b63ccc0478125a5363bb494c832f1f2e3de41868fc101c601a409280bc88b7476c7998fa3231e3e3c94c83c5865e1ea2162c1dd0086043409f880110320b147cb929b10063e3c104918f1f450b160ee810d008604fc40287ed01c602820e3c1f9079a1e5c04f91db1e663b740e381d703ba3d34751820101ea08ec0bd81830bbe18ea0e3c1f9079a1e5c04f82c5030a071c034896512c2257c7bc83d729623e8a162c17b02fe0824a8c41c783f20f341e88edd013e476c799810d070a13b41ce82ef1d46010c22d813f058a20044028819122603540f482092532071c7d183c51f1d244e4018f9705be3e3c1269299207a0cbc7d18fc103ea04947af4803a5363e3c8c7927b1f4513b60fc83cd07a23b7404f91db1e6604341c2839106f63d9c024813f1002201c40c87e309da3a8c84a8e472a423e5ca2a8f8f231e3e8c104927a89db3b741c2809f23b63ccc0868f67009204fc40287ed03f20f4422d8933058907e676e809f23b63ccc037838520ae0e841cd896306fa07e47cb908525360aac7518f8f1ef2010c0ee824700d213b420a93fc89db043404787c70f922074403918f027e3e8c0c2820902f5116e07080df1e9a44fc72341f9874209fc0fc42c5821a07748bb41f9a0ae0e6c1be809f03f23e8c104817b030a1d5c3ae83a11dba476c799810d070a37ec17794f71d463e3c02181dd01c60b7c8bb41f987360df41d090571dba027c8ed8f33021a0e1496682ef1d46010c0ee80e31f3a3e3c94c80d502f6061422d409f813e07e483d83a083f307e47cb809f10063c3c3cb83d1079a453498290951ece0e74914801f1c8e51b43ab91cf1e660b14a478fa2858b54843ee884301d213b47bc8eed1f1e091416e82c483f3027c4018f0f1dba42141d0839d24520f441e6837b212a5154a368f8f252e3e8c79d82b11ef1027e4018edd1d46027c7b383a1073a48a41e883cd06fa0dec8e78f3303ba07e47cb94551f1e0b845778af115e60f5c94b8fa283f33b747518803013e0e741be91cf1e6607743ab875d07420f341e892291ece3c3c1c282e31f4e2bbc5788af312260f5c1018fa2813f09fc76e88031e1e027c7cb929b05563e3c7bc81f912963cec7d1494b8406100c19383f106f21dfc1df41f9856a51b204fcedd1d46010c04688031e1e0e1419b80e3013e09347769299207a0cbc7bc80c501aa0c347d18fc103f20e9c4a58f3303ba254c0c28913046e0f343df840c92a7042c8b7908c9297200c76e8f0f0216475c1cd83cd1226425c092c50f1f7d027e75180e31dba010c40183851f1e0b7c04f81dd1e66473c0ff812507361e5c1e6891312961fb4051494b8fc2252c4a98e46929707fc07d823b046a) (q (ReplayFast.packedGroup 6 0x37be0028dee95db0014576465f800a197a84ec0052139431e0029264a1370014a5b5097800a431a82ec0052545396e0028e5aa0a30014a22502d800a485a7f0c00522393f7e0029284869b00141a64f29800a51c2762c00528e53afe002909a9d230014a644e31800a483a6cac0051d21359600293aa9a830014a024d3f800a3592296c0050a5934ce00293fc9a3f00149704d1d800a49da688c0051e51337e00291f286a700141a940db800a036a640c0051fc100de002803698cf23dc4774bdd856e1cf2539c7651aa1297637591f494371ba48a44135827a04d4539494f800a1dd42ee894e924719849e5487992723f641068a5c8037006c359801b12ae248c5b2887914362f7243cc92312ae006c5b2887917bb185468e492392ae006c5ee8a1b12452f764ab801b124621e600286e10f5e253429e8ef522364c6c50c88790be12da6370870309b236547f282d50ea60cb46994abba02e1a6a060c7030f5e43743d187550ea6030250cc77d2a9527ee909926287f71c0c931891721ba1d54060c77f1f064944303401b92ae006c06083fb133a2aea1fdc0c1157603046928cd900361eb44fd89570eea4c4c40a91a10dd617a41ea8aad16ca085442f8c2b27a60fec5eb485f842a04cc42f40c192ae006c0608923133b253451040c1924603044ce49e389b21822060c01b12ae27ec3ba91a107aa20542f493130dd61eb406093d31432278c30b8a4a93c7185c4f18b0e8183030450cc61716a103063ba91a107aa4c4c37580c115e927fe1608eb893c70db44f192ef041a24245b449e386da49a200dc01b103126de374902c9033349c30b8b748037206400d8d25136e27ec4ab8c67000a4b9463783730f66278c4eb89ff147234fc50c86470a5e4a14a38956b0eaa1ea45ee860724421bac0e18ec11a8120664fd801b1a4a255c4db881918cf184c69d4819903216ac2d888150efa34ba40cc00519be278c633881918dd319e4dd8fdb124221c49968fd703860afc30395bb0a96350432495be8037006c5b6c9231577347430a8b649247184c30b8b6a803700144db89570f62253400d89d7147228642978abb250a51c4484890b0eaa1d9c3be87a911ee248c91086050dd61e2426394172849286697287b12206286431d4abb800a275c3d8851d0a5e1c84a38926680371ec44ab89fb003633645b68abb0b56205431f877f041a48cc6324b6d8ece1da43b592632342348468c86eb07aa1c342af8d111a452aee002894d0c4617dc3c48921125621c4442861918ca20663bf926323420f5419a83ef280a568c881461986e64cb41eb8e7520a20fe408881db0392206430c401b92ae27ec3d8801b0b5616c440a863f0efe1df41068f612466319a00dc95713f626dc30b801b0ece1da43b5926323421bac1ea8b6f0e1a2dc49798b6680371ec430b8789124e1f5455d8b2700362dbc3bd91f522aa224c375820316d329743904abb800a25343bf926323420f5419a83ef280a440c10692fb16a1268637589a0947300143bd8f1b250926de4db8d1e944300143ba924313ae0fac94293a52395286e77a92e522364c6c50cc23100e528363b283792b5127fe002874b0e9e371c4eb9471234127ee6568617167927b643088e7249d27663ab875b06f626f6699903d1f0526de30b8b6c93670b64a84832d0f4926b63d790969347196ca35499d8c2e2dca4c6c6e924b5261e1e7835512be06c4209497d8efe32024abc9571a3618445b2496da3e246b24adc7d52a5e1c8a4abc60f16d1253e43990a492930c8c07b8366928b24249e2494189b253ec30449178eb21d4c30286c724c5198e0028662902b00144a6887324c51026117910287130014a0940cf800a09e49fe86611ecd03069e2833f27a901ce2f8877d00e34924a2792e280df1c34461406d8dca13e2013c11702f90046a1f817c800b001435b8010804b19348a5401b8c8e418449088e32b7e15b49ad401180224a0ca49897d0bb60012008c027081201bc038801100e6006c01280cf130e052c40a933d08060ee44d6836114320e244db4027881201bc038801100e6006c01280cf130e052c40a933d08060ee44d6806d1c42245ca3694970c4603041aa80ab066e17c497684851cbe009c25b878b1c62249c3ea87230a063e8470d48158812033c4c380112642253c3b58945129225041b592ed20b90e261c4895b1fbe25b21c4c5bf28ea0e22204c01b004a033c4c3814b131a286c4d180cf12ae01cc008807100de01b4710933d0b56083420183b9102a26f2013c07300220d5400d8027051a4cc499e87630811261e0398011079a261c15b83a0930f033c75f49778b7e2882067d49700e600440678025056e261c81981cd0eba181c4ce860f0c2e25da4cec96d0c2227b24c3cec5261d26061e687bf0462103a1c4c617133901ce4d98389141a01cc002493d8dca2aea039c011079a01cc038806f00da1ac435482bd13b224f412f936f07361d743ab85a912921e2449088e31302261c51c8011136b1b6c55d49878c2e27ea49ec767265224f24c0c981249e261a4d9c00500da2834038948b0d621aa415e89fb13fe097c9ab493d8eda1da4a4c4389871224f44ce4389941a00141c49335002247ec038806d057a1ac4354825f13664d5c4da533580e201b400d8027057a1ac41464389941a1db43c5892110ba) (ReplayFast.packedGroup 6 0x147410387210c122424263887111ee505cb03451f8a3e185c3078b2c8a3f31cc3088b28862f1db43c489270faa498c8f3960e81230dcc3b687891256221448f8867124e1f5449088711452492c1eb932d26ee5364a42809107ee076c0f58b03062e0d0c28f8876a6f71ec400d85bb0b8e31c43b68f612a4e13b2602cc050c2a2c0a9bbc92b110a249c3ea95248e5f1cbc9bb83cd25764c3e3d99265261d4dde397877b19ca177c95d92f28e5f1aa43c3872f079a4aec51d93218bea342c9b4472f8d5233943d891a322ae22041039249214a1bac3d8801b264219043c7851d0e5d4c862e385d31c5d339633e881a8b9b17342e9952887970dcc21082c107964c846724cc7a7c64dec9bb82c1198d4dee9bd82c1196a183465b561d8f62176ca9f561b8f6254faaebc4d526d1296630b8a589493575c5245617ac2e338ab0ccd4b02ba2b02b0bc61716a9585603f84fd22e5584e5e1861715dd58465af861719d9583e3d89103291f523c8d05607ac0e500a6d4c03701b608a46d44e919aca3a4240dd36726d23c747e8876d0bee0f5c1b9878b241a248448f887110ce3f5c996881b29095836ae8932d07ae492c0ed8af9250e2902b05c5e72c01325664a861318ed58260968298999f2d1c30a8cce8533219c0ae8f1f075e090c18e829910721f143278555117154ce1b995329d233a440188388a61f1ecc3be930e94771ec4adb4a37947647fc51b53ed8bb64bca23ac5db0a8a11d49f655b78ef63c6cadb4b6196c2185c67756078c2e2cc45d68aff17162d6c5a385b12ba158165f58421197d580e59b8bb7160a2d842108b4cac0308c44c095ff9d1a08240df55fd8a2a230a624c28502923122a1fd43f163d57ee2d88b8aa8eb185c63e947515852b463df82312245252e4a58d4d0b962b42641c77b10292a2e54585c30ba22a1a63ad5fb190631d2afdc5c30b6e31c2afccb290b622caa23ac53308ea15126afcd5f0c26185c5d14c438b8616c4621546d879e0d548f1546b8a2a3cda903d46b28d915168d19207214911d62a28475234642942ed91470b4d35a66b4861717593bc63b5876d191136a60e08117037d31561b58c5490373bc41d681f303b6044440d88389b4f1d643ad8753025208243d34c838b62320a4b2c60112c9300e0a78a7b1dbd28565d08c031b52364450a8da6a80757e465c4d7f9afe500aafccc771ad22f942108ce8a9331da4a4c4a8b9516172c63a55f78a32241aaa6d54d040e05541cd55f58eba167aaf9ca872be3185c52255d78c2e2a7a592cb250c2e31629b3d3672bad57be115864083fb143c0fe55ed80ba00da7f0c37b1fc157ae01180aaa9331dac3b68c869abf52646af55e998f2579e30b8b32abcb55348d055e38ec61b948a455dba346275c79455d798ea185459455d58c2234a29b3c61726cd072e2b281cb0c1556de9608fdf1d8a56daae8c2c114514a566078a8d18ee04e494a4f458eda0dac7a255a398ee185c59853eda51618f29f1d3e327d94c9ea18814ca46b4c9c91a559f87da1c2c985559b8aca1812ac5d4db09e155d665f860f199555ae0d8863aaaab14bc3204daf8b9a36baa97d28b0c8154ae11481b6aa4305c41dc5519996616dc65b4cf5aaea33d42d88ce6a56b4ad45bd54e18f0a518a56ed4e1042a086456e4fb1837606f40428fb0aa2b392476f81931e9d14c62a0853101b546d68da84f2aa1f2c6461b5509a07e50c2a11c77f296d2b2ea118acb1a8d53ee52a8617157953ae9bf8ce8a99353246a485bf157d53262e585b1159952de1f787a6a87b40fca1e54b399d6185c5ae54b19a92185c5c654998c2a2dfaa4bc6131a913426684861319d50b5616a86d0a92729ec1348a5ea807500c6ae549187da036aa45c423273951e6278959f09e9331e3078613198d51ce29a928b22e951c65868617183929de53b8a750b7e30c253bc5b10b9629daa36cd630c2a2e0aa35c6130c2e2e9aa2fc61714b5511608c81d2a87f185c61e542b845e41727cbd47d2b4e05dc7cb5425975e185c6b554238b7e16c455e465f8f060a94a0987650e82197aa0fc6170c1e2e5a58cc6171631504e1c0945ea5e71ec497954058b3a1d7a9ffc117077d4ff60b68036a7ab39647c54741850a1d02722ce451742185c6ae53cd9a7e1d7a9e5c5611bdd4eae11995b6a6eb04640a64f3b9e763ef29b7cb730c2e349299ec5ab22354cde118840a964f2c9c30b8c64a66b131c8e952cd8b964b32998c1db24194afe09e905aa3c71efc95f4b758c2e349a388cb7516c91c3e387871101b506e601f81b895772aec8f15045a37224921b2c36520894ca616093dea64317fc361530fab823f7a979c8730f454bbe10a8938a5db1bac93152e386960d5c06d52e18f52080c4fa52a384020602945c0c701ae08d2942c36d27b14a0e3d984030f4d49de95d8f28a4d31c6c3d452658efa4a2a909c7750f5a4c4c801921311253e1e1f68f86a4b71dd44399312a4a306d415e5233867e467a90bc7590eba53aa909c0d70e35483e09a93369fc3569c1cf4fa786be3f825bacb750b622d9a002c0051f4d3e5e0028f969ecf00147b34565800a1592439c00510e52b260028ac888630014218487d800a21f28fec0052bad47ce00294b2880b00142025197800a57521b1c00506c532360028c8ca29700148cb511d800a47f232ec0050cb9)))) (q (q (ReplayFast.packedGroup 6 0x4fc4422906d07c24a1a49acaa11e8a307a417c27f22791566326829515261bb489f9597048a322c0788345105e09c20bfc7870bde4fd435a848524f21e2449388f3124223dc3588d090c9a05fc4e88cf7139a33ec9f88ee7108a2a4c37692d9009a0914adf86810ab224d20bfc6b10f0e17bc93c8789124205fc37bc64d153e2aa4551854d0ded05feaec93ed02fe534409082b907394fd635a92790d624fd46718cf9154233dc60f8cfb259a21129fad3f52bb24fb40c084c105660ae425780d501ae1c6c10953f5953e29c42a6836b26e62a929f6d5d903025344100951497eb185c5e946f7ab7e21120cec15d12ee0674108821b18d5118e32686f708c61a0214ac64d0df20a52566c78912521f5c48f88c502ba25dc2c8819d0436105c8d7433d97ea33e45c68acd1b1208544e0893906792e865d08c6ea78f3214a918bc4992f1e244958885124e1f547ec89390a3a14841069103192d4bbe1418ba08753248442e891f26020ea48264c2986060c2c7ea94d4984f307c6138025185139de0f289389a0f2ebc5828469163d26864d0873c951f2f2454792ef19452cce59b8b2b004a2cca19ec21518ba0ff4adc83df07ba0cf416e86c31cee4f7a650c7d511e61bb401293c515f10e9e10a8c5d074e067a64fca5517162d6caf08b469743193454986ed227e0afc341833706020a3ca6a4adb9942327464f8025190925a65d08adb12d2341a7e7c6ed1f9e565a217d281085d4e563be93ec86cb1b841b253638f6255229a9c77d25e5293e3dd8a4e9e0f03c4783431d8a020c72219c7590865461e0779186844703bc11148738eae21ca990c20703a14ad629e93fa9d930c9c76452818efa4a02935c7b128450ece1d9950a82b7019c0ad47f580d61fd290bc11529a546be032926a9c2f01ac70b506b81c641aa8d4c37928f9452e08891ae9f5b0824a9e4ef183ee530a6c6c48f26a529fe19b95aa8d3307c49b141ef81da07ba310c1f123510c760f88620801b0c74006400983ee0022219c4330d3125aea648d8c802f0c7c00b422383e2088a325cf05229500963b7802487530124433836b29b2582214cc43b0c9619aa096c6a9062e053c3c3867d0be23b7c34f8a7b14fe006c324814f1dbe1e3c1d48921123e238c47b92e923fe301c09681e503ce077c7a78ea51e6a46fc94581ff19bd04b61c38049149a2ddc594896b025a1dac14c4c07829e3b7c5888a75181230c40ef95d9289e3cd25d0cb5b14aa08745d04bbd8f624dda537cc0718222ef453792ef1611170e95a85c30b6e2dda6d7c05f23153686a68817f06fa489a681c35512be09fc681918a95cb2b942e585c715392b9654f85d319b12a6657285b10b962a62572ca970b7e32ca2e6c755242d0c5e3b2867d062e0f449c88ae50dd245242e64d0f8dd2029c7d64d0380ae014456f82bc95cb289418b49758f021d6c4ba8d64944b1ba413f83d112be49341bd918b141702a4185830906960b624ddc2070c1121ce3ae95e50c0d0c5e34f86a5062d1cbe12f839c8cbf1d94ad293f522f50c5e43983790f061cbc1529413062e254c90389bb0d52006ca128da10c2e18445058d5909aa197a439c873079a4aec51d93c6941b1e1c6d74873862e21cc7788a0d0f1224844388d0319212836903877b0d524c8400d48738e5e0c5c903881b8bbe586a397ca0d0f060de415283bf103628341bc8783054a0eec1df820907aa0c5c3b2872f02fa4f5408b86452452097c903894b13764e546878ae518ba2eba397d20706f21e0c15283bf214a1cbc439881514494f8e35485f091731924946856d117136865c1950d176d340e30b960297ff013414c4a0d862e28341e692bb1476481a506c317141a481c4a5877b0f0e32443078bff1997320ca05960e992333bc63e8d7517d6574465f4bff9b42340c6488ccb2ba22ffa506c3170d52006c5069207062e26ec3c4892b110a248418b887123461ec44dd86230ef6224c10392492c06147c70586170c22186467753c7862e481a506c5c70ba62b0a4c2cba526d125d623b869a90370f34a5f8bf728f91c5e1bc8783054a0efc3b2817727f234ca2e6c81b26d20f3495d8c4909aa3a4218bc6a90eca006c3bd831706f20a941dd83ed07de1c5c2e687b11e3628343a0941322f64c849e3802f012a25342b4875f0dbe19143ce91ad04be261433688e7124e1e243b5897517a94f1e06d822f26f7350432053218b5616ec2e3881523cf2ddc3088d42941b1dec18b87170d52173478d8a0d06f20a941dd83ef07da0efc00d87650f0e3c04015801f022e48a42f8917b0572350472745cd8e2e0c5c1bc877b054a0eec1f790710d521d942e68741282607348bd936909aa4f1c32f8095013602fc596c54909e5197e3a082a50cbe34cc98e80368b9b0de43bd83bb07de0efc00d87651e0200442e681170c8a48a412f83a91c891c5e18b83790ef60a941dd83ef07ce0efc83187170f6242944b8872f8eca16543454717862e0de415290630d521e1c99043178ef60c5c1e692bb0f661cbcae08fdf0e2e4772397c72f062e1dec95d83cd0f0e28ec35485f30036173459683cd25821ecc00d954d09aa4f1c7ef847b06be104c08180fb1c9e1154663c28500be0e82596c77b079a4b048388a3b198e3e4218bc72f0ef61aa467287b126f60c5c59a851f24c6583c8d088930dd6) (ReplayFast.packedGroup 6 0x304454889b919462f3409c864d08c6395c22f826104ce06842bd86f91c9610e40ad43a998da2f0491e8c6e84971a7c35682830f1e249c479949904960e9e0cf86171665092e5d08c6c833f31946388c79233231f2096c78f124221744718161026e04b40cd801b25d24a520cdcc0918ee548c5e1412d8f0e04dc0b0819b025a1ae20cdc7870be21a943719499033e066a10dcfd50579066e6fe8c6518e231e422f8fb509024d9c5a1914882c304dc0bf8fdb124e066c10d824b062e0e9c0b0861707522e446508b8c87533f6c48f88c5124e23cc1d28b491fb6247c43395d12bc229aa1d2c54d0eda0e921d3ca250495058630b8b7316de292c0b08b668497086c0cd817f1fb6249c3ea88f30eda1e1c09b85f104961a7c0a78edf058a44e491e92ef14bd092e3c381370be2066c3b6819e84371ab40cd8fdb123e219c3b681370036543430b8c9e833f053c6018edf2a1a04d609a920f161d066e0bf8fdb124e1f543c381370be2066c18b821b033a092c0cf434797be117c5f3421b82fe086c7ed891f10ce248443881372c1a1e1c2f8911b1fa1086e0cd817f1fb624ac442892110e20f4413f86e325ae1d941e88d511fa1066e0bf8fdb124e1f54479876d0f0e04dc2f8819b0436053c0968edf0d7244e497783438c9a48f43768bd726b22f7a10dc7870be22b0c1258d4c83371e1c09b85f102fe3f6c48f8867124e23cc49088f70eda1c7435286ad03364fc43248ee723fe01340a78edf2272301c14a836b04ca548c9b5949329b2106c08783590f963e6442c8347215a3e9475293111c91066e3c385f1157a092c6a3413782fe04dc0cd831729321e2449387d504361ad41a186172bd2584c91e8b3686871ad410d819b062e52643c48927026e0f4437486b10c2e57a459b829316610cf66448c87247a2f1210dc17f03360c5ca4c87891256221449387d5026e2a1c63c8b29042a0ff419b86b518fa48f45498bc3057e20ba0cdc137033607e663886171655066e09b819b2be21dac30b8b09259a2c8a0cdc76b0d6a05fc3c7892b110a24a43eb89270faa23cc490885d026e31f45438c09135240ec0968b292bd204cca3b821518ba118c8e6923d1526545c86f819b1096119a09bc137043607e455b421b826e05fc7ed89270faa086c18b86b5033a1ac418b8fdb1256221449487d7124e1f5449088f711c60d0c19e8617172248f457c434387a21ba430b8b91171a2e2c149c6ed12b509be1378835113106766a68d49247a2a4c89f819d17bd086e09b8fdb1242217410d93e90c2e2c4a10dc1371fb6248442e8c311d5a2dda09bc17f1fb6249c3ea8343062e04dc35a819f0d623f6c49387d50eda185c52d8a5714aa48f4549913f27e2290415f833704be44f20cfcabf158648f4549913f14c6067615f8337105d051630b8a46826f1ad40bf81450c2e0d0c18b84850d6204dc4c48bab0a9a3f6c490876d0c923b9c22189150af20ddc1ba8acc826f1db40ae817f1fb6247c462854d0b1e392c285806b124e23cc49088f7052a05843958461146e0ddc1ba81370422086c10e87ff11ba183c30f413782ba3f6c49487d70eda25dc0cf8137075105160bf8343062e121435a86b11fb6249c3ea891f10ce5784149814503390a4e1e88bcf197e48f465d419d9fb6247c43395e119761db40ae8fdb123e23142c785910a1624a43eb892711e60a540b0872b141235ac1b493f11dce097c026839f025606720a2c3851fb6247c433876d0e8e155ca6c81451312359c9f88bff1dcd05163b6815d1fb6247c4338747075e15542ab89290fae05841498145141235ac1d393f1007e0ea67d291ae828b05846b5876d02ba3f6c48f88670e8e0ebc149892711e6118c78f83dd29b215542ab89290fae248447b93f11dce47fc026819d0f92201c0a24343868615341d486a90d62185c2ac8a7d2b1e2b8a2acc64d26d6290a1d4c6b5068605fc3548fdb124221749f48617090a2c7c0b08b1a86871aa40bf8fdb124e23cc49088f710ba1db424286b507522afc5618a750c9a0a5437692d9227e0dac980904d26d61a0c3408343048601242ab85871c2e0f7c73a43a99fb6248442e876d0ab205844c483a9187105860ae8fdb123e219caf089290fae249c3ea88f30eda193414a8463247a2a4c376913f2b2e1a0c1a180690526058486f8211108e25dc0cf87e1007a54d22accc3d2b3a41320bfd2790f122484471817f0ab2316462b92e918be1a7c62b8c5b24f21e2449388f318c200943568c628ab31e1c93c8789124205fc2f888e30ab21a7c00d86f70496211667192e919ed1bde54f92e9154515663c392790f1224840bf85f1124e1f5447988e30dee336c6718cf925d233dc49a8385050e1ab467d85591ed11bde93c878902fe247c462892711e61bdc54f8aa5153a15341d2c64d0e56117c34283a51c951bde0bf87870be2092a1f0cceb19de009466c424ba7da5374aec417f8d5205fc62d8c590a9a121493c8789124e1f544798c610c9a118c39586b518c62a4c376913f2b2e0c3c125868301e20a5c42088b50c2614920bfc6a9090a49e43c489270faa23cc49088f70d6a05fc31183e119f233ec32686ed25b244fcacb868109fa52a40788ffe87c31ad493c86b129661e2449086f716c253ac3c4892711e61934376868300d21f54acb913f01e22a4c231891f10ce)) (q (ReplayFast.packedGroup 6 0x1a063b68a71153e0dac8c1905a8bfb04b434085bf0b9617f42d58683133e4d4a341c5bf0b9617f43b685ab06d6416c49f93528bfb1db461885fd16ed1a0609685d10b961db45bd8c350bfb0dac94445fb80921e2c49088f70c9247fc9468265122a043c20d915d22c1163e3b6878b123e219c1b983d7075a063c906458d867e517223ac3df10ed119e2fa859e88c3083488143a9a30656c454f415b8c0e04de3aa91a0825b04dc59a83a90d3e04dc096815b08c10ea609b812d02b60ea418b846188c21e3c49387d52bd2584c91e92f7166d118609b8b2487531e3c490892b110a29bcad184692c2504b6356813702b60ea43dd812d0f1e248447195a30a3e14f49739541086e4c6c00f93052569056e0ad83a9071f1ec49e9415b825a056c2c883a882b704b412b83a9026e1e3c49088e310ba23dc1c7815b08c21e04ad1851f2be61ba468791d324924bf4263944f0d86116c15f85db06060c241a59311000a5602230c78f124204dc47b812d2bd2147c3b491d3098e4b646089475166d0ea609b9366871f097c14189c11662303c1c78a8c82c304e47a54159862652e209bc12d0eda05843c4892110ba11d41d48159026e2c7418b84670eda1e244958885154e163449c8c0482b30ea40b0812d02b2163c230459184ae578a2c7c76504ae286a2c6cdad0c2a2eda2c3d515142d156620b8d8c88eb04b423a87bb0a7a468c881888122ad11d60b083a908c32a9c9258b4b0c2a334a21ccbe91ade32f47ac924e82b31db40b081590f110f2ea84814c82b71a940ad43a982c25842135c617079505860b0812d075209ac34f843908c2119e85285450a2a4a2c88144619abe4da499a8ec28873481c85285450dca031c28a95f687531e1c0b0812d04ae1a7c373876322921ac41d442c5858a567456143cb97a633bc675922d19510cf6290959684d71ab40b0417f99520b045e941618eda058413584390f12249c3ea817f07960c5c9bf8617284a2bfc91e8baa82ff1db421c8789124e1f5449088e304d6058409692e900360cf413386170c26118418b817f17462bf491e8ba688c325749ca8b168873058421c83cb062e04b4a0f86b514310f2e3b68789124221741e5443982c21db41fed50d0d6a006a135c43907fa0c5c3c386b908720ff418b826b025a39140bfc17f08e910e64d683fd84d63f6c490885d02c20f2e53d904d16310e9e3c386b884d704b40b0876d2a1a0e9c18b801b0d6a3f6c49386e90eca095c8a4826a84df01343768a932b2e1a04122826f29e10e9e1338fdb0c2e1db4a86892704ae2c3c37486b5163e256c37686a91635099e7ed891f0eda099a19ec33d025a05843b683a7062e1ad430b861312ce11d45ac43a7aa1a006a19ec33d02c1056e35a815a867b1db43c4891f0c2e2c34133c36b117105861338fdb124221c4a01812d02c20c5c13383a71fb624ac442892111ee1db43c393f11dce013419e83a9234642941ea86eb07ee0fe49ef82dd15ee085453143a98bea4da4736924523a50cf67ed89270faa0c5c09684850d6a0cf46af83a9240d0ebe5f3842119750ea691e8ec32b2e2f8c3068f6e874f33a43b68789124223dc4388bd319520b0436193350795099e0b0831704ce3f6c49383a707a21d944d68a1b04d50e9e55e8b7d19fe32e219ec5db049109ae9038d5f0dd20a4a133c161062e1db46748ceb16a61e24490892711c623cc3ea92e704ce33641358fcf19dd09ae37483d10eca0d64a4186eb0f5e459439e42679242238c4e092e7009a249c3ea8ceb090a1ad46778ec32b2e18447b74249a6a605fe066854482c31db40968789124221740b0824b02fe1db43c4891f10ce248447b887110ba238c2be92e713820924131d3090341092e6748bd3261230720b0c76d0f12248442e812d02c205fc16d876d0f12247c433892111ee21c442e88e30afa4b9c4e081a1049329d45888c5d0c2a0f548d18c34834301348ff86490eda0dac826826526d6536420d810f0f961f2442588b70bf617f4a0b86c3265a0c6c86f417f986e29ec82641618eda1e24490885d183a2a7c7568b52825b04b459a8161062e52640968789123e219c0bf81a10c2e2e3a0d0c12d02c20c5ca4c8789123e219c0bf81a114b105fe560817f19d906860968161062e52643c496110342247c43395e10c2e2d2a0d0d4990f12247c4338ac102ff352caf08cbc82c304b459a812d0f1e0566490885d163a04de86a904c825b05fc09b8161025a0c5ca4c8789124e1f540ac81a10d5a067c1d494990f12249c3ea833d125622144798249151e2cca124c54d0f12247c462892711e619342318e5708be1cac2c686f90d0a392c12481fb052e184c41e860f224d06860ac812d062e52643c4892711e6248447b8161026e1b9c35683a718da31bc89f93a3066e0afc6da4159825a0c5ca4c8789124e23cc49088e302c21e1c09b85f104960684593815925d2446c64a4159a9321e2448f88c5124e23cc49088e3150e269c4d48c7118ee31e45e193f10c920a6472b845f04d6098c37c8685052e20e43e2855702b21642125d49900362b6ca86819e834309fc1e8815b8dc60d64614412d82c204dc0bf878f124e1f54096869f0d5a52640cf824b067a0ea40d08c111522056c45341a18f1e249c4798025192e2f220adc54d0f1e24a43eb891f118a249c4798921117a) (q (ReplayFast.packedGroup 6 0x57e34e815e88c704c40d0876d028a1e2c490887110ba4134358857504e6077c9968295995a16ec65942738f0e2ddc2dd871084c71ac47e542619a9a16ec6924131834204c4356869f02bf1db43c5891f118a249c479815f0d62185c5898b0f074a2c6a0afcc31187a30e401286b1185504c60d0856d0c460514096818504e6098c2c8815f0d3e185c3b6878b124221748268669026211d42c7415f8d3e1db43c5892110ba41344958885124e1f540af834316fe39dc5f3415f8eda1e2c490885d209a19a4024891f10ce0daca6c892711e62e0c6a68a091ae22fac1b881e502be118c14a872b04c2438c2aa94108b231b942f3869d089e571c29b951d29b6425426242638eda1e2c490885d209a19a416d82630d3e04c609880490eda1e2c48f886706d65364333856f26d61cac3278651131226c22c7c76d0f16247c462892711e62e445b983a51765098e0c286b10d3e199c3b6878b12422174826892711e621c413188d1183232ec65680251965098e1318b3e88eb1db43c5891f10ce0daca6c892b110a249c3ea8921109e482449c93c5067e3f6407786f10dde11d43e9456da46a09cc0d0876d0f16248442e904d123e249c3ea88f3240e1a7c3588d5f16da1934acb934f004a14842b78d448a87117c1ee83e18c2a35121eecb7716fe117c5b242738d5a0682131c6690eda1e2c490885d209a01241b5891f10ce21c4ae883d7265a28a41d68111048a09cc41981408343051409681a104c60f7462285b1186d0f763b6928d0ae60f742d58c310b7630ac1efc537281d0f766218c310b6e30d2131c76d0f16248442e81850bf6098ca4a95fa84c71db43c5892110ba41344388b7d03be4cb465c41a1828a04b41ef81a12a1e1db43c589210c923b9c13186170ada56fc58542638c461db43c5892b110a24844388b110c22186460941a1830a188c0d0876d0f16248442e904d0cd20dac495888504c6099ca1283dd0c2e15bc57f872b0f624ddc3bd883687bb2df473b8be484cf25fc8cb42638eda061431181a10f16248442e904d0cd2012448f886706d6536416d82630c2e04c42b7898326d6193c32889b084c7188c3b6878b12562214490887116fa184430c8cb883431db43c5892110ba41343348049123e219c1b594d91256221447b88710c923b9c8ff826327b60994133936b06e218440f281a10aaa186497d87c707ba211c45190df27be4fcc36143dfa46a051409681851c8a09ae3b6878b124224ac442887104c6099c30a86110c323f42131c76d27e23b9c026878b124223dc8ff8649123e219c438885d06d64134132936b04ce536413185550aae457a0afc3df02be0eb20cec3d7265a075c9064145828a150c1f0812d0eda1e2c49088f7062e163c1358f0512be49344f081490339032e05f80cb06cd163e3b6878b123e231449388f30d62163a1f0c543028a1ac434f876d0f16247c462892711e6248442e858f0b2252541f08ce28b23309c60d45438d5a0512137d5eb09e505fe32488e3122a27041b493e6828b53ac32481451e3a1db4096878b124217440bf826f2c2e1db42a695bf167509be3b686491fd633bc5e98c8b0dda09ba0bfc78b124223dc94684372892131c3618543003654340bf4543a8921b842f385432a3a42542c845d19e3a0e3c0a2424b8eca286a0a2cf1d0eda1e2c49088e310ba1a8c2fe824b0d061744340814518391a067b0876d251a1e2c49088e31382013421b88f723fe192448f8867124e1f54479836b04ca1a049b594d92a1a0a6408785530f8e228c37b8cef07c21cd652e94d68def1ba43dd8359289214f44d0424b8eda1e2c490885d0d4617f4946857904951a8e6128b5b292a33a2341c4850eda1e2c490928d0bfa1a042bc8c1c8d031db4946878b1242238c4e0804d11ee47fc324891f10ce0dac13294d9122a585c45c810f0aaa40e22fec73528e117464228cda8b23131435194da8b1f2d445aa8b53074a2d720cec44d1ac905169748c1a825b05140968a59158104b60ce812d0ba2172c2e981451a4628149ca8d60833b04b42e585bf1a9605160a295f3028a04b42d587870b96071c54589ab26a50516096876d033a163c2c8878b124221c42fe8681084205144388421152d1a063588a608bfb1db43c5892110e217f421094fb251a15cc54b45fd9482185c53145919492163e0ce812d0ba6172c2c8858f0bfa1a04b0e8cac8d031db43c5892b110a172c2e88be31a7a2dec10a89390d6a358a2fec58f1531164609685d10b9616ac3c38d3119ce15ae4e593528abb0c5c1d7426f862e33aa0cec19d0ad60f443b2812d14361e1c2ae8a52833b15ac13785fd025a172c2df876d0f16249c3ea8681062e1ab42c8819c8d0304b43588ae484df04b42e9801b025a1a042c7876d0bfa172c2df856b04de085490683d523462a62137c78b124e1f54479838505b62df4324928d1fd60c5c35a8b7f04de2e0a340c5fd025a172c3c38ae51a62272c9ca45fd825a17442e58ce70b9617445bd8cff196d15ae09685fd0d02515c3b6878b12562214490887110ba1e1c1b58669209a097c2fd8a7b0dce15aca4a86b1155e095c96b8a968ad71e1c71f8a4d0d3a15ac3958a568bf71db43c5892110ba41343348049123e219c1b594d911ee19248ff928d04ca17ec30b891506e2184420d87c9003222dc44785bb0889) (ReplayFast.packedGroup 6 0x11fca0c950713ae09ba1d2c99d0c2e4df21cfc3cd297e55dc1bc87792352045c9f54371a3760dc21c7ccc319a200946584371941a34921a1c77f10290c26a24947309bd098e044853704c50a6635494da84e726bc30b938a84971dfc93141f9a83e4e0a0cfd26b1e363e1c6a0819b8812036a0a2c887099104b626a8d3e8093497c32e90508033012459a8049025a092c0a280490032066c0cf86172bf21e3c49386b10d3e23cc5998b26833f1ac434f819e8337092c133812c803304b4125881b0092568c09680490496006459286490a3e1ec443993d3033607e42d581b128020e720fcc7b1102a320c88d863b0ece14dc946801b087e067a0cdc7b11e32440c891931b0b56147400d878f1242249c47196130faa4ba49e0401980320124ad14019825a01241258019028b177c28f8f2d26a50246a918aee8033092c024812d00320244490892b11c6221497384370336185c21f8b270bce022429b84c50d6a1aa4a6d87fd041a2c94b0989391a0d013686480ab0a7e190a00cc04900321dac0fc4019825a0124125851f00321ba4946843728d21ec48cb881519061d54302863b0a6e13940a2819e80331e2c49088f723fe249c3ea885d11c619247f5928d009a10dc2fb85e7164e0a6497489a718122ca413283710dee006463e819f11521cd2135c3330f49098e26286e90d52562a125c04926cd0686143923f247102463c5876b278e302a024c76d0122012412581a104c61e2c493892b0faa221413986ad0612185c1354309997a16346ba4289960604f45f4426b90f22eda125c0911ad2012404881a104961db4131878b12562214490887104e609ac30b8b4b07ae0fe41fb820d067e4c6cb0142739606185c5f4426b8eda1e2c4958885124221c447183170871012602483d10eca1ba48a481a084c70244b0841a181222e02024c2db01221db458e836b0496199c0d0905b2b221db43c5892b110a2484438866906d6416c02483d71fae42041fb41a181220682125c091163a0dac3b6812d03421e2c82d892110e2092c09e8cbd03be4cb2125cb1d06d61db43c5891f10ce53644958885124221c4334905b009206144c58bad04ca2d2c1eb932d1fae52141fc83f7075a07ac92b88fb108e191c90b934e83432c741b5876d16be4afc67640918eda04b4048824b0f16249c49587d5110a0a240d082730bbe098c135861706123f6449c851d041a18f2135c12d0122092c14481a104e6098c3b6878b04d62482131c5df0eda1e2c490887104c65812184c95926a509ce0d0876d04961e2c4958885061109ae30b88712c05098e3be93530f624ddc4c841a1812204b412b826b04c6024413582570496578c37482570eda1e2c4958885124221c491a81a11fa109ae048824b04d61d9437482572292095c139426b84960244096881b04d50c2618483430c260dde30b8afc86872bdc5f18bcf043243ca184c76d0f16248443884211fa106860d0866885131ab4144429581320254184428984960244096828902621db43c5892110e2247c7228fd106e60f5c9968421117215b49064289812204b409880910496095c37082738eda1e2c4958885124221c44718e451fa206844e0426b830a48d472285fb04d5098e78282630292051c325844d1d21098e14486e9073e098c3ad93b884c70a24782839f191a1d6c145424b812204b478e85df0ad6185c4b39352828b5434946801b086e3c3a098c5df223502460968787028a04c4048824b04c60a542c882730b8e185c388427384e657542d58343223609821a1c5ab0eda1e2c49387d5124221c41a18c83075d0a561e895e284c702443b68263028a1db4048813104960e3c2d5878b124221c41ef801b052a10842764375a5e2432495a42638b62185c2b9928d1715092e3c382630eda1e2c49088711afe4a341258bf1084215cca8c424b8eda35fc3248feb04be1e2c4958885124221c41e886e925ae057e2e186172a3102463b681450f162484438812d030a057c125837506ee164421e86172c06185c311876d0f161ec404895d126ee1dec23140918c2e1db43c5891f118a249c4798af515f22bc41d280910ef62c0221ec12d0496057c1ba859106ee188c3b681450f1624ac44289270faa24844388c910b1e0d0c30887b1075e18643bd9377179d0dde35683758496057c311876d028a1e2c4958885124e1f5449088f710e2247c230855d0c2e16dc77391ff1172543421e844306e60ddc1ba960312c22bc400c8939278a3f6445a86ef01de14922dbc6170eda1e2c4958885124e1f54a12887915fd15760a28131049611840af86230eda1e2c4958885124e1f5449088711922163c3088619179e48f42ae458f967e574457b44618496057c3b681450f16248447b88710f761b8429e96071dce10dca2484c7282e1bac39e833708c2438a125c13107a2092c0afc1310eda05143c5892110e2057c2c78fd12ba24cb492585b703b64cba2dbcbcf15ee49545f1458f8dca1db43c5892b110a248443883d105124b5c7e844638eda1e2c48f88c5124e23cc5a08b3d074a2d220afc76d0f162484438891f08c6057c7e883732ba24cb492588b90adb076c57b446387a21ba43b6878b1256221449088711c8a3f449f881a184be4b5a0afcccf2ba24122098c1a10262118c356815f08eb11d42e385bb186111d661685b11855)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d415143b3a02e4e7436a42a38d7a44dc84e955c84fb0f3413e94bf20660dec15187bd0b210a8e624827d297e4aec8198d6506f6027c1e683b3057a10c42db822d044e0a8cabc86b885470a8c06d84db285110c63dc86a70b090ece04f8c4904fa40cc3ad837d06f60d54a2a865d0ca252fc95d8d650766006c35c85fd2c0210c472790170d1a1b522fec09f076617f232ed5631b2a45e21d9c27d06aa3124819837b28aa0df43ad809f07661a9c357817f0ca20b0c00d46519b2a466a13ec09f079a1d9413e864f8f7a491a2fec9b50bd510c689b89ce84fb09fc13c82871892027c1e682b704fa4ecc35c8431045a089c95d8e910e1e273a218c3cd0816104c2db8795086240f4369427d84fa401226ece4f16d909f604f83cd18920adc2fe92bb1d221984019827f0f72103435391e304f206c41cd875d02fe40f426e827d2335137604f8661086a13749b4464b9f6a4de4724461f9eea123c7bc432f865e0b4230cc6cf0da2026c33145fd879a1ee4209459186c21a942c2443980be4c9a204c2331c61027e04f86e11c72027a137cf951f26122c71e409f813e1864137893d0b221022137c439013e09ba21cc3cd08724aec6248e910b6a17f230cc09f170117f62c885fc88730fcc1c2809f050e164421c45fd870a027c1f984388bf700cc011814c8b5f462c1d0409f813e16bc1e68591050e48c48c5805f0dca4caa2e8c0c501aa08da2dbc3cd23c6102c2f595fe8b5f0f342d783a10292027c2c892bb1d2216d6372844d265516be143809f0b231e1c18b86b8813f0fcc04f458f8a26280213ed09b084a09f422a458da5b62702221c03d0076397a1d9c4430765162e07382248b0b572c20643b38f720f341d98515262515ce3df93aa858747a41618f631c8d118e2318e47091a390a231c4911ddd0e7e12195131b790d363ad843482ff4a74989409f813e05fc2d59005155d05fe1a6817f073e20621e0cd4f02ba31fa1d2d4cf23410e7e1a6817f079a0e7c95d8a3a873f17c41e686b9050e48c48c5802300be014423f81e188c63eaa0bfc56b03c21dd40bf839f0d4e1abc1d292c107aa0f042b98d8917e6331432686ed05823ae41b98c848ae74ba447088ed0c2e2e3457c922d16810f061e68775073e4aec96083a520e21abc35381e102fe36841e085730b0a2b6c6298c9d0b162f1a2c2d2e911c2185c43d8b328ae715340ae87731e0615cc30b8b4705822bfa2b9c649087e3c244e983690cbd0f0630b860f144229420f0c77502fe0e7c0f08c7119660dcc96083d50d4e0e946a4857317bd07860bf8585073e36843ba839f0d4e0e9496090710b1a057478181e1167e0b0457b41e1879a1dd4960954d1de60fac3b281df03c2076c8a48eaf1cd60f0477c458d98f231445e180250b17319c91645858eea0e7c5438a9725820dcc1ea86a7074a2afc53185738c9a1bb44ff456b8d5e006a0bfc56b02fe183c4ce8d7c82ff0e7c3ba83cd0a9a517c30b8b37169a05743b992c106e60f541d6886902fe578c5d7456b873e36843ba83cd17062b0c63e8d4d197e0574960954d1de607144ce8d588a431ba439b434d8b6a17b41e687b3069a15ac290840f2052040411b80d522aa49a2290c5ed0b6a0d3480287b3079a0fac1f3840303023d3c788856d0a4220622b6cad31b0e085c5c945218ada14847de83b30a2651822b6cae102ba326a2b5c7b3081a104c7cc83e907d640a411b83b301f63ef479d8e490e363f0c33e868f0d1a14047bd88031f690d368028aeb1b1e4b946d09415194d027e04f83cd069a578c00d434d879a2604a63844323c6578c3df86b9069a2874adb434d9e360fac1ea91f50dd60d342a6861716722d3c5d8877306e61924861434d9ada283c6608c7f0c920d341b98eb90a470b045f644eda70a185c90a4443879a478c3df94090bd2571415a9600813f027c9a5438f8f6657f41d9409fa00a1ee41e6809f297e0e3cabb43b3940246cc209438f8362419a161d355090e390204fc3cd0eea027c0d392c107660e6a04fc6a7013e0b0c5b58ba3165e2dec5c48ba7168a1934376876f06e6153422f911085871dd480191dd253a1c6c28a86af0036481c2908fb30c260f7204fc6a70eea1ee40c283cd0c2a13b4801924323ba5534375929d0e36145406680c709f64e94357801b1892261c7489071015639c404f85230ad606c40d984131d4e388c75982b703e2110c819822511de1d741b4875b104a0e3c30584350c42285421b82c311c915ae1cd875d0abb182c9b444ed993236ac6c28d3b19aa358c3b983730c9a117c2a6929b2221027e04f84ed03623d32276cf3303b23a8a221c20d2afa3a9c0fd8225104a235418e861f0b161614307817f1ab910e658e844308711186194871a88871adc2044439ac2210e422184090b560f343dc8e61208e41549388757073613b4b0084611a5a348c2d68d3888c3118486c85af1b0511868598d6088871024221846089db06bc95c44639c92122c7da4461879a411c3ab839b029249c43dc81852b82493415b82af057209e40558f99081a3dec7248ea521fe4e5c7c844438bd22e0221ec43f0a9a274a21cd61104de1022210c05f1cd200cc0a6440997720f7e30b8d7684df09bc5c043af9b5e0e821d2c3cd1a0509be35389bf073e36843dc83a518f6348c6a596191ade117c9e98f0b202e) (ReplayFast.packedGroup 6 0xf3495d8a3b0ae61ad42378765081e0a1c14280831a6635941cd84130efa047408c860704fe2fdc35b84710cbe09f42b986b5081a14cc91780d901ae097c26783c1096e0e3a1e0cd9f11c223b426390f90782183c96c86171735133e4e0924f1b650f066b98d770dda0f02238c01300ba0f3495d8a3b0ae61ad4237840d0a6648bc2d587b30c820834041840f1a660a146b2839b023a046430382870eca104c3be87670256097c0fc851f27e225dc9ab8d8a88df26d400943c1970a33046ad83c1038a3bda209d2c11fbe4c9c1f483eb0de240fa207c083079a4aec009857314761ecc3b283a120661d5c3ad837b25823f7c2d9858507d20faca3592830c81020e02e83cd2576004c2b98033004605341cd875d0eae1d6c43992c11fbe136c1f483eb08de3cdc87c85b48027004c94b8c49079a4aec748805d0f665704388808304fe02ac225840f0eae1dec1cd840d01b211c2206c7b31e52104c206440fa5823f7c1f483eb28d6133c279408380ba40cc3ae87570eb6020a009c71125760f340098279050a103c3ab839b0ac200dc08c87550e1e15722b0c033081e0f343ab839b00260a140a6447181ae133c36144138f663ca423087a8881f004c3888279050a0a1c95d805d079a1d9420780371aca0e6c99386a9207d103e20783cd25764b041f583e90f66004c02e86b70dde17bc225852d098a10ac23782b709e6337c209440fa576004c3888279050a0a1c02e86b70eca11c401b8d650ac64a94207903e88e34b041f5805d006611c42b0817b0b51136e33080351fbe1a0c38984db2b251a0e9608fdf207a1a0a388c7b324551bbe3d98087056a1bbc794840c8d071c4c26d86828e1f0adc37746f78efa1c4c3d146f18e263cda36ac75b0d1e3592361c44b071d1a8e4f58a0f146a16b450e469d9c5e185ca37468f89ae466a341c6610da90e3eac4852d071e13ca340cbb50c2e35ca328ce4527e22e0221ac4b909f109f66d28d7881073f7c237844b099e10d2009c3cd0742004c02e80832315004e02e9033297e0dec00982bd0d5209f22dac44b0869168625384f28027017481987570d6e4a0c009440f862e4d2a04fcd2b26d1004e1aa83cd0742469c819835f00ba4aec3ab86a9081e027c0118cc70bde3f7c2d091dd0026477c26245a18eae573a2aec4590ab9103e81987570eba0f341d094bf00ba027c66385a11276103c8a885a58b4612ac2d445a18eae12f425395f4813f0f342d7405d80ba0ae402e83cd0742409415d86c280bb0f3402e8a7300ba24f402e809f079a4aec4df8a3b0d710aae6608617169d017604f805d0eee0aacaa5936885571a9c02ec05d27220aaa233d1890ca10aae04f805d06f22e54abb94bf0556487c80386808557119c02e809f0f0a0de45ca9577297e0f343b294bd04f245ec2d0943d235224440ba82ab0b4a025404d80bf019a2cb22d2c78522f62b2488e92cf2b12168c80484128b43027c3c28379079a52f43b28b9522f655dc36d879f0db6562495e924505461a8a233c05d297e027c1e68717054a00ac48891a880bb4a5c2d0805d08ce48c435c44678b4a0a1c35c405da576119c04f83cd08ee01741d0839b06fa34ca02ec09f08ce16843b285b500ba0e5413c86890c9d16d634982bc8b43119c1e6858f257616841d0839b210a0df434184f3085634ca2d0c46725761684922834f06aa469c2da8287050a44a427986bd121d16d692283cd206616d434191b48b43119c04f847914020f341a78355234e509c04f846708ee1e041e687650eba1d6c3418d6529fa13cc62485f50d1a168493a44678de2027c1e6921f0d1e0e6c3ae87570d3a119a378d2bb0de21bdc82786b88def027c3ab875d08ce31241e695d71d2116d61e685b50d711bc604f8781079a1bc413c82850dee0e6c3ae8467079a4c3c04f46f78f021d941ca911d1bde051c23346f1813e1e041e683a120661d7423386f10b51169695d809f079a40cc15e875d0eae0dec35c95c904fa566420581491d224cac211900921061692378c1a70b3d1bbe81486c38f66104a13ed5c904fa0aa2351c3790eca17d47cb469d8d1e0e6c3ae875720a51a3e84190090b4d1a0e66393a08d031e149f546698d1250da32fcbb10c223672328c65b0c9f3d549e580368c9749149868f0c8c3f1a3c15e446388c6192a2e8c61f1c6d0ebe80b84f2871f4214865427d8ba2102a04fc27d079a0e3c1d0876520661d6c04f875725760dec2d984d7075e0e3c3b290330eb6027c3ab875d08631b6c83743af879a0e3c1d0827d0eca40cc3ad8051013e1d5c993902506fa1d741aa946d08164aa49129368871f0ae413e42a38136135c748427d813e0f343b2864f054609f404f83cd071e1944a5f8fe1075e10c4ab186b88ca3027c143838f079a456c35c41919ef6064477f45fd88aa10942dbc6db139e198419786d28b23284c0f0438f854609f404f83cd071e40cc1d082bd0eae462c349868f00ae0ecc36d89a287671b74890438f813e1a7c142827904fe0ecc1c7801a8767196c22a842507650e3e1c7827f04f209f435385f1013e393c80b865b07671b6c8cd8cf305a10e3e04f89b5079a0e3a151c27d013e0f341b08355056e3f841d790330742558c3ad94552316008c1d982a30d7249c44da85ec82d305a463580df1d450a8e1a7835f06c21a9c2f8801b1c9e)) (q (ReplayFast.packedGroup 6 0x33e0e3811106f21d940678783054a4ce418b865b0ebe10c49ea859d0e1a1a6a218c317054a1d941bc878720c6196c15287830e1a471c35491b908f63c6c7e543ad89aa199445f426184c216c42e38d2e849314dc35c41db89aa00da067c43102221dfc06781c70b560de43c38765075a008400e801f004619941c4875f03b615a41249368875b10c4088877f019e071c2d583790f0e004c3b283ad07960e7412f936904921e1c54c8acf159634c45368fd312950eb61d681db04f246b2218c111038e16ac3bf816d06f2033c009876508621a8c016802f019a19943af85691222151493e82b326851a8e088877f038e16ac218883c82db0de40a3816d073919163bf83ed21a110c608887410efe033c0e385ab06f21e1c3b2868f264a35fc7ee86a309aa10c413c86651ecd10c63a084d51d221e7434780130efe0de44a99229028e00dc14f931d07760cbc12e860507da16dc32284c7086e19ac47088ed17024b646af42ad823a5382067c11106f21d9406782ad0862248c3c38111038e09e414283ad0b56004c35580bf019208d478c93688d5704440e38279050a1dfc2d583790eca2b24699875928c510c63c381c7019e0ab412f8acb26ae25aa1d6c77f0b5620542e285cf0abe3cb457642ad819e071c2d581110f0e004c8d6879703b64da4935897083b71dfc2d588150d561712067c1c70b5604441bc878700261d943a080cf075a09e40ed8397028e2114488817512460ab40df8389086249f2422c111038e1d043c380cf075a09e40ed8397108a10c44f548458efe16ac41ed2f326d1076e3bf85ab06f21d9482b879d02da076c04c809b0da620f43ac932282db05b4a0982ad03790eb63a0877f0b560de43b29229235a051c3ce83ad122205d414f8eed03b6026c80886d2875b1dfc1d6883d9e7227aa1d6c66303b61d7c01a9012865f0efc70482bc83b7198c01b92ff065d033e3a0877f0b560de4009876503b60eb47e586a3107a09e40678565028e05b47d8912a907b02243a0837900261d9491491ad028e1e743318f67053e0af44a483230d2f041434b4835a0020af2328c3791a5613641ce827920f614ca0e3c1c702220de43b2877f0ca20a9499c83170e1a0eec104865b0d36501400846518222004c328877f106a4da2328c1c70222194435590572a2246a2328c6510e5f1dac3b494b08ca3071c08887891242249c47187d50e5e1a3c3288b811abe391412f8ee7235a10dc3ce92072b2e4194761472f8e5e04dc722472f86f204dc6af924f1a561cba41bc4370a3a40da3ffc5df26a5076e0ed868e838f04441bc81c7054a0c5c83187fe88e32bc430b8bce838f0444009877f038e11c441ac7b10f1e15843c6937725f120ce30b860f17391e3641986170c222f82238d369038f04440e384710d1f5774935824b07da47e48e5447182221e3c49387d51702481c6af8ec32b2e131c28e8e450f1e24844718fe925ce097c21b896c838f04443a081db038d0eb63a083790eca1aac4918f2d1d21076e3bf83790eca49ac125894d122e472c7b387c304f251320e3ce451abe1ccc21b868e8223004c00c81110f1a076c2d587b12a7e52643c5892b110a247c4338765105e04dc3c381c71c16147c2b0837307ae0eb41fc847102ae08341cb81ba903f21cc78c8815073a1d548e886068f1b1c348fa41db8026076c088447187ae52141fb828f066e0af435c84bb212a11c20edc019026e07e4705851f0ac20f5c7ed924b124224ac4388885265a0fdc0ed8833067e3d649ab8bb2822304440098ce48223004c00c811102bf48ec9b44111a932044467a8c751fba2fc440f815e82231e34490891f10ce4da443885f70221201e99688071fad044600c86bb1fa23c749b3920724964cb40ed81108fff1b6c3bd870d2aba344c4d141c78b561ec43c3953f1a6229943ff81c715321db440fc3d7277504463b6924b06e628a41eb932d290a39d49dd81eb0222072440f824690672bdc3078afa826f48844a08136905f1b6c8a4481b94d21854520421d843a08545d44807857e070cadd48038b56169c55742179556085c5b1465d8caa097432e47ff929650b23fed24522b21b323e3c6dd1b691ee697d8560841718d41058d408f23463c0b247738c2e2fb21cdc53d09f24acc48342d5a48a0b5401a839a8e6b130c31d432386460d9a395cd9509e91c463078617170d0b5e16b80368e1f13843204705803213b2378c60509d91bbe2db866105791b0e8bd84550ea60b5a347d2df216240da341c6a72695198684a912509f1197e3ce94c109f116de8d38367020a13e2291c6b50be1104e71484131e8d0d366bb8523198109de3ae834c84e309c400382768b6b0a1cab145858cc20b5e16b868e873719841cd457386520d9a2aec1a50b4d10c62ae82a31e7210c474882790b6d15865ab93868abb0a14955443187420e640a4875d0eae1d6c21845338db60cbe8cd832f0d99136e4cd82c1139110c63b282a30861133e2b2922088e314dc36d84f8842f085c10a8d0c81070354061808288df1edc3c8441389163d22207c0c50551103635985f48783359416b86d485ab11f4986924501b20b521cdc6d70e0a1b321c7c0d501860d9a041c3672aa5004e3d9897d00ba004c04180891e4a582a041c3cd2576020c20782851a6635941cd811d0232181c34e801300ba) (q (ReplayFast.packedGroup 6 0xa1c0d085412696051c0a486e50f62207c4a681b1205a190433d84e10c0a472c3048755040e46820d0c6e5247206841bd837d089a114c10d4543a2e22b222a0c00f09d90e661cc800f09da1944347934a8733003c9a5800f00260e62207d095234e015c15e840f015509d623f82748a47114c33d4275847217c455788191e9e09d47da44dd87a21ba48a4844b801e4d2a217d23b09aa157c33292a4884f2e943cf43ad8a46446a1ccc7b109da0e6409b80730a6e440c94591bf0e364b821ccc7b1102a3c643aa93af12e10d8e801871a864702fc04543179a9e35cc22f8d2686131de435783790eca569c2fd90130cca1d7a177c0510efa020e0418892859f179c97942c792be004c1ce83a10eae1d6c1bd879d0f2e09ac13b8323057903064af89d901820e72156c6d30d9a1c5494c42a9801e3662151d1bd102d09de061889284eb15b410b845f15b909c66d3889284d70aa4ae4826a84374aec01b420b8f5e4a9c8ba419b9fde41c43d2416d9126080c3d341318e061ebc39e84e50d99008685b81d0801f004c3b2800f272209fc1e880190dba2694010870d0d4a0e644af8d0f2292273c6b280a900be50d426986a9285d027e15982c28043003c009939100321b744d283d104fe1e1c010816d0732257c04f81491d220a8c36a813105da1ae422585a104ed04c604f816d00421e1c1778130813f003c1e8895f0eca004c9c880190dba452404f416d935a003a098c013001e4e4400c827f04361f1a010c00f00264e4400c86dd134a16d422684531aca4932007c0210d3e008414386b10262003ca5e87970f3a0de491480130efe19144a9819b0d5a19ec9d394690b6e1e9c3ac8657065e519415983b5038e1a3c302816d0e82051c01b416d8f0e05b42f88aaf04724d0440d8e8709ca13720e3c6df00ae42c405584f1018e47da0cdc0210d5a0084143800f245204c41bc877f12a6066c0a3844d00be1ac4a5e879d0eca071c339877f0ebe15a434792bd289a00da0e3c2872452051c488829f006e40642a28e1483370a1c914877f0eca19cc21c416d8eb2404421785a882630084143800f245252f43ce837900261d946e285b50caa1ab4226877f00be1d7c993943105ae0a7c831832f04ba15a419189370d2d003e0108013003237142da844d08a6359414386550d621b643fe86ad0d76199c3c3838503363a4491c8797028e0b5c120800f24765114098855d0032195435886d90ffa05b47ea82b1294245e427084e70b4e420c0b9810725d5060e01f956882db1df435682bd071e224a098c77d0afa06142ef900921ea06cc449838f0d7a243415e8fd5026205b40c181c71c3e38b47198e251c6a38441878e94838f47ac01d91910fba1f7c40487eb0146399c16f8e531e45060e7408e851cde3a247328e11061e4ac20b6c183105a20c4421816d0fda0b8402280a3015e0b1a0c1c27504e200fc709416d9086235492b8e971d360c7473c413182623d047908f571cfe38ac77d8f5b0c520764a7c41319d1e18cc7c2400f8026006401085b508a637140cd844d1aca48e40a382d71d221e5c14386550db21ab40e3816d24e61b347f28fd5059e1384098800f0f5104c610581af026105b600c818309c213640b641838e261c5435686b10db237148bc8fd5055a030c042818304150ab648380db26c61522105c835037d071e0098019004216d42298dc5033611346b29239028e3a443cb86550d621b643c387650bd606c40d38137288a02e40e3870f0d99071e3cb87150f42082c320419b8026008400c8dc50b6a11342298d65050e195435887870eca16bc1ce87972b4e10e469585330efa13842f8816d8c764da2098c64326d1033e0928ec68173109c05c4021819e1a940678021038e05b40cd8e5d0a7a1b841bc80130eca04c435a8541084217ecad383ad0611066e0b680cf0dc2071c010819b0d6a103418b878506f21d94156922906c615041429303084e5612156c5fb2b4e10841d682ad22821b7a2a0c78506f21d941b1930328f10d8e3b29229287a34ca18bc01d062d066e3b2802106f2071c0b68911053e0eb49b4416d819e1e1c0b6933d0d6a3f2a0b6c0cf0f0e05b42a085f1223600840e3854102da0de43b2801b0a720a3c2e3892711e624844718b811c8a357c97485431df905b6067802102da397429e877f2b3e49ac8d8819a82db150401081c7019e1e1c2f5874106f21dfc0b685c71242238c4bf8b8126d239144e084d52362097c01b9229053e0cbc1df83bb04120d8a2e3c78920c21daca4b8d808a831ad406745398efe3c0481f93d486eb14648e54317805e026c05f94690a72241a16bc66305ad0b56ab59174838f033c010877f0f5e044638187a28043033c00980190042044438186d70f5e2f741428787139e1ad429e854108aa006c16a928f0b9e10340f041118042033c009801913b20e7400c87af0e06428400c878716d21ad42f8842106ea4da2010c021019e004c00c80c184f21ebc38183171f0601363a987a28043033c00980190f5e1d940e3811100420dec1ce80c10d6a1b0c9b4804d256910c6ab680da82231b5c3818111073a05240a38619062f40f486e41c78dae1c0c0e38021006200d41bd8619073a3bb40d982bd234e1ad439c8e6927f5071e36b870302220e740a481b3028e1864776939b05a104463ab875b1379) (ReplayFast.packedGroup 6 0x548c26f878d026e2cd4144873a89bf16ac9a984df15a22f622d7cb1d0b5304dc13944758b564d4c26f8ad108e91686a918ee91795126e1cb910286cb51b486a43538a7a126c72e86e106ca373448384d106a515a6897874f2441158e30a861717c515761b68c548a9f1f7c03e45438f62150a2a2c77f059d150e935877f04ba1e8a2a0c6d71d3909e63bf870d054a1aa413c41118f761dfc088453982662a0229ac7690eda579c9da435f86be0d3c95d80da89bf2994565952314ed133e1b092bb072e133c20544dd9d7a1b8c3df90b9149e14d479487a8899f1c243df92bb24ee3b1490840c9803e032224dc7bf2bdd0d963de83648867146421944678caa49620fec32103f9072e07790e4819303240e5444b87e62b72217c2af15bd109e0f58d92884316c4846440f862a5072204cd952b350f460728f8e87971e14aa543c394f229421e0c1ab0c810eb6a188eb08743193c01b875d08ee16a21cec2bf152504e665a813915350e6e25984b70c750e665f5949516090e5e1158408872708c42f380891e4a4d8c746439182e606fa116c2270459021615d808524ee102a116c22d05550e26ac682cd099d0df60a7951486f7126c4ab434d93ca4642197cf691ef63ef4ab38e4886133da475286331f310bbe25b85ea85ab35c46a6845f1a490b1e0fd8a2684ab4f8412a42ab9b8a0972154c3ef29210a166a083ed2341073e0e791b70b4509f628a87a884f3196c55d427784ba1b42138c7950cf5097638a871301b5086691d821884371db41b987d884331df42af90a10f4e0cd438d92810a3254b20edc14716ee154c5bc41c7ab862f8a0a4cc810c85051e2a7854d170d030610c886e81072ea45c285ad1725004e3d980d501ae0fac934400f81061a9c0608147001e1504796808306f21d9400982a526724fe40bb89110d3e4e4438b83890f3a1e04152832f0c8a1aa435284210b6d003e00980830182051c1bc82a5267205e44889391001e1d9482b92290f3a09e4142871708ce02fc4c7899b139228fc11a8942828f003c060814700264d2c8d187b12492081c8ab4147855203043d88013010642943868ef5001e4f4c0a440c181061a9c2258083018215040a3819f929a067a0a3c541010603043c18379054a4ce43b293d528a21d6430340c181061ec49e9800f00261dec06084ed190621ccb07894d24c61354a5591551126081c30385671a660e740d9861e81831dec66584ec810703040a390050bc6071cad380830d5e26fc3b28379085e4da2041c0c1028e40142f181c70d5e1eb43bb876501060a141cb912f0795020e06087ad27a603040a390050bc6071cad387ad0eee1acc35780130eca020c17783ca810703040a390050bc6071cad387770f5a09ac35786b70842004c35981db00a2020a0edc6db0182051c35989bf002616bc13e80c50ddd071e06086b7028e1acc4df86af00261d944af81c706f2415c914879d174a0f0c13c8285257a150c10d41c78182004c3599213038e0a14060895f028e1eb435b87770d6626fc00987650db6161491d8021257a34cc1e0856304e24a920e3c0c1028e26fc0098985074105b66af86ed1701051e163816d018209dc9c8877906f2254c35986af0eca1adc802825d0bda1d040a381a7077e0a7c15791ad0f3a4af40ed81c684bb030435b87790d660de49c886af0eca415c914879d050a0abc95e917b0a72097415542c781821abc13b86b328120de40b687650a721a3c1578309245109de0b680c100261acc909416d82da4e442c280c10ef20de436d86af0eca1adc80282770bda1d043619469055648a40a381a728360b5a155c2af282634ca13bc0c102da0de43228f3924d63504a0386af0d6e006c0bf877927221b6c3b282772452569433082c284ef03043578279050a0ae42fe82c282db03043d693d301821eb43b2912f01821adc35986db02da501c95e827707260e441e08081058d09de060816d280e1dd43d686b70d661abc009876504ee0a1438342778d8609dc13ec0ab0cbd05b62c280c1200a1adc3ba87ad0d661b6c009876504fa1d743ad906f09b217b40b6924307aa190428e85610f1a4f5c97c427f88aa51a213ec0c1200a1adc2f680c10eea1adc36d86af0eca04dc13e83972b4a569c809840f0ebe13dc363931284fb03043d68775026e004c0b68fbf073a0ae4407869c84eb350427a4149829234140a4827d2866183c6498c012086368a0a4ccc118fe33c45f68d79069a1f6a098c45f156903060a487af0dc2030413f83d1249a4d841ac87570eb60dec4d98131061503060a486e10f5e003c00987650182109c27641c7a2f6071c01b825da5fe5614a3c41c7806a0a7c0e3825c8183003c9a5827502921b843d787650d6a14f46a886ad018221cc88182d5073a08bc142914d0735030629e87af05aa14f43d7801301820aaca2492b506fa008c982864086fb1ebc26f931b01b21c2497042ab8d5a14f437087af0556109427a8c3b0c810aae22a95d3050a137c9cc839c84eb052435a837d09aa0aac009800f04e90df615482ab875a05260a4876509b9086e3ce8ac9006e0b5c96784292b0d052610d825f0a8205240078013269604dc155933b06fa185c5d88bbb160e3f4c5dc437d97da35b46bc8fd31aed0a1e30b8cc0843715040a48399001e4d2c40f81a18bce1ae20a4c399001e)))) (q (q (ReplayFast.packedGroup 6 0x1c8423a86be8b6b031406183f08b43038c755458f89fa24622b7c4872b7915b64438a2e8a17202444885890a16453c1a44541a7c20942267c203248511be8e7860681832ac452580c1038a2a52060ca8515662a7454a80c11495112e240847f018e55121aec77908dd0c5e7508e1909163a7a10bce271e66123c79741eb9db2386c2458ed683c3007c1c0917a82634b9409881eb0f0e4e7c2f98f7b042e006c18b82790d4a1e3c49088e31c9208e47a78aa712d24b9c4e0843704be0784950858f05790c5e3bf801b0be6392435c87af043a3ed424792a71f79085e1d1931105760ae47528f991ed20c442b741eb8d061dfc0ce8131042e16d42f993ad0d723dec38e87af00d208747da8317262244940289025011603f47528fbd1e9e3e642a084ff03d626cc8358f90862f1dfc35c87af043a4eb42f9801b2b5a078210bc77f0bda40149d686b91dbe1ebc10e82171f69052e911814b1a7e4ffa098c2a1054a04c43c3939f0be61ae41598e490efe1ebc00d821d1f6a123c7de872906ba4c2a10ed29d0f4504c62db92e50d6617cc9d682a50b424eb42f98131244611fc7da4217862e133c574845f189d04c69d685f304723d3c10b856d043a04c422545b7854a1ae42dac5ed200916be9b6818d09163c2a2d4c5f1155e053c2d0ca831dbd15bea89895088a31d5422845698be218fa2b2c90f0d35158e018801f051914ee7ba850b1ef907ae0f681eb1e22514479a45399dba3b5c2438ed889b7136c51f436386c64c4a298c6e70caa40b433a8a0a8a5b1dfc373869f05061d8c33d875b24d61ec48a486451a8247c4347853b0f450e2632a828b0711137e3728081006e113415c867a89bb0a1488144d78c2e35b2153c2a70ac9016602c930484f309e438687951185134637583978caa3f92083c0a7020d0dde1cb837717c5049672f812505c63b421dbc595076d133e9de8c2e893713448e544758a3a131c89d44718ef21d84228c7590eba4f5213bc6e925be136413b9036878f136481b86bd239509de05382f30d7a09da19ec3c70679108602c90b088371dbc4e943fda02e37a427b43c7a78600921d9c14d24510e86152933887330f9c96143978c26570a1bfc175298a418a142d26b0efe0a121b2c53f014e0d5c544435d87de14c21a9c0a908a23c3a140c2a502ea4ce41bf875129121e14a09943b1fc6095c14483ed0502343c91b847901b50a0614083a084ff0074017827e8607350406d92e3014e2a220b8c1712a550afe0b881bb04060ee2144c3ef2a41091ea338dc701b5086e04c8e7a833b00c41bf829f1f1501fe878807e82c3015422a415fa1c24b7209ec0db0a5a4ea2097d2cd14cd0246007816102be04bc3b6809100321e2c774892110e204f4144819d1c1504f63b6878b124221c4774813d026e3c740ce8615196d05860978091003205849b4815f0122548c00c86bb025e058414486231c161db43c5891f10ce24844388ee907ae52147eb821b241a1f4c123818701da212441595b4851302442b041618eda1e2c4908871026e3c744038fd082bf0244097801902be1db43c5892110e205843088c1518420f5c998932c82c31db43c5892110e204dc30a8c17100e308a0afc12f0eda024400c8b0d16161e2c4908871100e09ca097c51f0122006409b93668123003c0af80910dd20f3c097816105120dac1ae861525a2097c1a98cb706aa0c0c15f876d1dd21e2c0ef948d12410d761b5876d079e1ba4968825f06a62cfc3d983550f160c0c4908927057e26dc4389483078e1d2c9654289825e4d9a0b0d235025f0244374815f1b2e0a240b0836506ba0d4c1b592d104ca09b43b687bf079e1924774878b251a04bc4908927123e23dc48a88f30faa219c8ff841b29b240e43e590750b42256c7e786eb262a27e43d243658dd239f430b8c5128da2a1c09985391e960e5c6384161851202446cb83cf0dd2057c0b0876d06ba1e2c1a9892717064bb44ad43538eda3b8c2bc928c82c32c8c594946d148a172c0b0428981220f3c3df8fe71b2e1ba473e82731b8e043e4eb8fde8123057c08782890122548c2b1409181220dac9ec8afd0c262bda144d235021f4aec0af86490cce1efc14483532a46137c3c78fe90f1a2484493891f04da099423888e310ba21c4479886713ae28e4b09873b26d60db476d92e7073208643b6841b0ade043c5ef94d9207200945f343538dc214f4267931e85131efc95d815f0c921aec333828908ea1e3c139892111ee275c51c80132396131c26886bf1e52499a144c15f0c924aec144836518160ecc1a983fd177e304c6188c3306e607142a9842087fb199c1fe44218e9254ca1a9c53d09360d4a1d9cc0b0cce0ff4604436598162c2c5848b1116260dcc2104289abb64bf4139415f82be0a241d98b8106ca2cd21cbc5ab26a50d763748e7d06ba4c6c1cb84dc86cb1db41b28ee287670ecc9b487b3079e15a21d9cf39038e1ecc09b8d9700421ba43a183cf1c16147c920876d1dc6097c3c5812b06aa0ecca368921060602a434e83a510e20afc16692cd02663e8c9018b7916ee00dc2ff815d09ae37622d0d46d05890a2658e85a92469071e3df86f72bb5057e2da85af2a46057c14485a082bf548c0e3815f17e1071e36d95230f1a48ec26c943529323f446af905f0e6615e40e345b5a46a16be33392bb0b5e) (ReplayFast.packedGroup 6 0x3c35392352696548c34f8e4482530f3491a40c1826a2ab45b281331855018e94591bf000a44b4094404d8dce1d8c81580070caa19643a989b300c61ab402687a70ce6195434f83350e36035c28c851523e20302026c04d000d030632c875305061b9c14a8531213e0ac4a09927a80c71abc03186b10ec6451412b800f0b51018e373806304ae1d8c3cf40638d62001c33986550d5e1ab437380630bd617c4a3694690a5a0062031c0630d3e1ac4003865708fe19cc32c865505061ab4060816b066e0aec2c8936f0be61dac8cf416b80324b14a1183ed1f1a27d484f871b0a3214548f840c18ec626da031c0070ea61bac3d1400785061b9c3b1828b2b2a1134060821b0f3e0f3c0b5800708ce0bcc0538171003234fca2c803728461dfc06d875f05420fb4091806282e30a0caca800709d6029c3b186e701821e7c358816b0d3e095ca0c821b0d5e09740b882ef0be206d411482bd01b60ccc19887a882e3095c0b8863b1f9505c639f868104ae084c0b8828f88be3ed212ec2832b2a1abc00384eb0c824d2a0b8c6171a9d001e34f828301820c040038fd504ba1d8c37395950f3e095c35786b1057a05c442a8ff50be252b20b8c69f0506030418080071faa0af403a825d02d61d8c37395950f3e086c22684370d5e1ac43568171051e0e2416682cb0b660c0c11495490c8216ac28e80211ce61cfc3c78927113a0dea147c7a7065a47b20b8c25d06ca1a7c14180c10602001c7ea82bd02d61d8c37395950f3e086c35786b10eaa05c41478229057d0a3e180821b051e0afe1e280da851f01d421b9363220616ac28e84e10c0a0dec44e89270f1e13b20b8c3cf1a3a540420287a126c6440c0d984e11e1a0064739873e800f097414180c1060205ac35887630dce1e7c12b821b0d5e001c2f8836502e20acc0d683b907de34720b8c2bd0a864242003c25d05060304180816b0ec61b9caca879f04ae086c226828b0d5e1ac40078007155e0d940b8933300620a3c15e832b1b510a3e0d7863e82e3086c0b882b3057e347406d83b905924ff20b8c2bd02e23cfa003c2830602565434f86b12832086c33383091d4a3da47cc800704863cc40718f7b0fda0cac15987e11c9201ec231926b1a8109760b582832b2a1a7c35887630dce03043cf825728321abc356800f05b6199c7e582ef06123a947b48f99000e090c79880e31ef61fb415987e11c9201ec1a68463030a46cc1be416b8ec61b9c141959501821e7c12b821b0d5e1ac433380d902d60c0412e842f05b2090406b80d9051e0bbc2f88d4124a21902147c28f1f960c22147c0d701b2350431d425d89a644cc786416b82d60a0caca84eb0ec61b9c060879f05e61ac423380d7018e036434f8257079e086c226828b0d5e1ab412e885505660a3c00c83f10d020bac31d823a85d7190c7e58fb91a2a343467e8d17067a3382147c7631a7e516426f877f1cb1097614195950d3e095ca0c84370d5e1ab400782bd051e118c9b785f304261dac3c58921124e22f4479825d1a464ec4690425d8c2e15342d88b71161e2dbc2bd8f69070e4dca109cb750e7d05ae141959509d61d8c373879f08ce035c12b86af0b560bbc24d8641041a0f3c0b583d50f7213b20b5c3cf0f4e1dfc38240c1818205ac3d440c1818205ac786835705620a0caca82bb06aa113435786b10d5a1a7c37382db0ec6097423e82eb0412080ca1180190d02084c31f8641228a13ac12b85f1030a1982109c549288e084c8b782ee85d705ac1a5835513e909760b5835501ae0d2c4fa416b81820d5c15882832b2a0d2c226828b0d5a1a7c373876302d609743aa875d0e0250e472c82090556145480c94df09e90aae155871a84bb0d2c1419595089a0a2c356869f0ec6097438d877f1b8a4f3212ec2832b2a11341458763019a34fc3bf875e82d703040b5834b0d5a1a7c373876304ba0d2c1aa80d707e105ae35882832b2a113450f80c106ae0ac415d834b0d5e1ab434f86e705b61d8c33382eb055611848ef87a7019a1df40b5914905f209d2175c0c106961ab434f86e70ec6035c12ec71b296a45e20b5c2ef1f96118c19740c186ae0ac4141959505760d2c1aa844d05161abc358869f001e1b9c16d87630136138427392450f3e095c17584590712134c367825d0cc603043d387570cba19d48ed8201022e05ac7398aaf0be2161a33ac6750cfe0bbc11486408cff18ec2318fcb13ce31a233acaaf029e17c44f38e2108c62a12060c2bb2526469432082ef268206fc23180c08cc70fbc69f91c888b31ab434f84590a32118222cc2832b2a11343d1834b06aa1ea43aa89f501ae081c22c46618cc239341a68ea88cc3521c1a68ea10cfe3a2a32fc0191a2a32941eb8cd68ca3039c43b430794f602445414247826e1ba43d8874f0f361d2c30392630f4e081c19a82471a82029c83e910302020c1a092c41924fe4fdc05040cf824a033a327c6bb099510c67d3843088d746142358faf0cfe3dca322c10d0c67180477846198f7e100432045ff8582275486945fd84d227b486645fb88d225122f9cb670c2e34622f1cf1b24d63e1c06d4323803a0c8a2e1c10b12a9110e22180788107170c0414383849e0e0a2e5c06b01261414855434581da0b8c898821506890ece1d9933e8b8f0934007828c85cb0b04172884d27bd16de37290fc88eb)) (q (ReplayFast.packedGroup 6 0x3dcc20a83b704b6017c01b413d81fe38dc0818f4303323decae680c3030a064c76780270b32045c88292d481673df409e8f7b016604147b683150dd603fc71b806501f23a2c01d808d02063d0c06e80c30a1e07c47af90a90fc212f40b592d5214603fc08180c701860614ae68599230105ae71b8f43262e0614ae681931d9e009c2be859908d63dd209ec0b31ee604147b6831501fe38dc03280f91d1600ec04681031e86037424b95470fba3df428781f111bd04c608f92a882573cc47a940b3820a3db418a80ff1c6e019407c8e8b007602340818f4301ba02cc7ba850d02563dec24895470fba04b446f412b81663dd428681051eda0c5407f8e3700ca03e4745803b011a040c7a180dd018604ac0988f5f0fc2428c84c81852b9a04d60138ece8263040c0968f428257040c7a1812b025b07c47be412b81663dd428681051eda0c5407f8e3700ca03e4745803b011a040c7a180dd018602fc6f38f5f21ce237c3f087eb10a6428c84c81852b9a02041a28ecf0b2a166c0bb8f5304a2431c1ca933e82533adc76740b3820a3db418a80ff1c6e03e4745803b011a040c7a180dd29ea02cc2cc8f7d2b9a143c0f890a2816753d424e80c70846409c05940c989c23dda059c0ff1c6e040c7a18f7b033215f40828f6d062a019407c8e8b011a03740618f7d0c4e143c0f8887711b207642fb81cf1e4d02a671b8f790ba212548d58f7281033d0c71b95cd03260c147674071a9de1d7a034c0690c5e18ac6ef40699d7618b488a40498ae60a8a012c069240e01249b39369004a01c472287630dca38543cf87b30f5a3c749a5876d00320e241cb83770dd648ca038c00f246a0124048934b0ec200943d6879f0dd20ddc134912f17023b949b3402581020124722809126961dd43cb879d001e48d49b486b70d4e09fc01282131d6a01c2012cd5f0c8e01249b3877106d60094430886b10ea220c45d85550aae02a49848376815301249b3836b26d217dc1e78f1d1fa20f5c980932d209a3b6ca6c83f904da09949df8fba804b191c5b68069240e4da447388f30cda19ac0128269086e2e0413b837681031e5c03493690d3e1ac43578d5f16da135410c847f042617ac7e5828e80d302a402480910d664d2a024c06900921ed49a5808106ee02cc7229523025102a63568e4481030204722806900921ed49a5897f135a1ebc3bf959f246a490412f8d0f296e396a040c0690166012609a934b0092357c3b4878b124e1f544909207001e48d4040837708d239140cd92e51e39020609a800f246a4d2c0248d5f0ed21e2c493920700d24da437480811c8a07d4920873305260cdc12f84371702427c185821b1a1e136416582cd078e02a426a813d019200da040c135269601246af8769240e4da43b189b71e3a05b489f8171233d0126354800f246a01a409a934b0d3e3914a9183770dd20724920825f052a05ac5c08fd106da192468782a50f064da40ef8213026217ac7e5876b1022526ca0982891bfa2484095823b03822454040854b025a01220efc2810bea342a0e4c69f001e48d409a934b1c8a548c8fd837682d71ba40b5416d9c2a04d49a5920700d24da419b833f06ee0e2434f8283213e2e041ce8d5e826b1abc722920700d2003c91a86a7026a3c744c6915b1fa20ddc9428b80826b1d8403487ad0f3e44bc374816d0bf60dda034c0690253003c91a406983920ddc09a8d5f0f2e04a4034804d0d663914399934a80d307241bb879700d201347224069825204d46af81c906ee095c109876f1fa20db41d186470d6a2db422f844108761acc9a5878b26ae395c825892104ca0c7c034829710e2245441c8edb299904a609a8d5f03920ddc12b82130ede3f441b68797009a3914323934904da099409484850d6e4d2c3c5905b0e6624842bc8871122a3b6c2aa8557207201a4035904a825307241bb879703be04a4903804d1c8a3f441b681351abe4d24132826d0c8e0cec12b82130ede0e8c9b48b6d08be10f411489f713e6094c21b83c7170205b401288ef11e223dc485847484a7191c3b7935b13a623842aa855710f61f14174868484532db409a8d5f03920ddc12b82130f2e481c0268e450c8e1dbc7e8836d26d20cf41148b808427094c30986171711077e0e4837704ae04a409a8d5f0f2e013472281df240e07d49a586b716da084c3b793ef26b610fc129c3e116ed084e3cb81351abe07241bb804d1c8a077c90381f526961adc3238fd106da4da41098229878e10dc4e9854b2441084e09a8d5f03920ddc3cb804d1c8a077c90386471fa20db49b48b8102da1c8c48488f7122a1afc2a594ec83eb4da43b4913f0e4e1ccc41b8b8083bf07241bb8797009a39147e8836d26d2135412b8129026a357c35986b506b24d2c5b6847f0bd63f2c3b4905b0e663e7c871843f03ca0f720e4c38502520fcc16d83d283374da491e93c502e313445c041299e3a3b3437583e71fa20f3c1bb8129026a357c3cb93690bee05c45c084d924421d64a1c958d04a614ca0b8c77f06da0e8c35d82c10c9a066c7c485ff0d823b040ef810d11f223f40fa81c920822144410908f297610443f783e3015e0c4c05082e6826b04d41bb87970f3a095c34f86a71c8a4d2c35286a9240e3f2c3c78921124e238c47b87d502d62e0432492e7086e11d437588c282d74da426c9434826b) (q (ReplayFast.packedGroup 6 0x4a4098883f115e22ac3f088d5262e0c740c295cd032615f409a413180223db40808f4301fa38dc0598f790a0202a406e86f52ae602a406190a90fc23e7424193170afa3bfc0c28193026904a67a1808d01663de428080a901ba03e6310910a8023023403580b31ef2140405480dd062a3c1c45588df2b06244c0fd8f711e4e04c477f400b80063dd40358f7d015202cc7bc80f701ea3db47a1800b1eee024c0088f7f062a1c7c0e5401181e638dc0598f791efa02a407c80111ee503e6280955080233ddc20e809301ea3d0c0f880f71eda03cc71b806b01663de428080a901ba031c06280111ed60c3c75587d1039642a433e871d08ca1c6c2bf91791ef612dc00d401180b63ddc07a8f4301ee3db40798e3701663de4008808705e219e42e340879c6e060c7a94011883a024c0f8806b01663de428080a901ba031c06180c51bce1f743f187e711224ab40f7882b116a43ec2328f710a5619f42be85890e3a0cec38d8eff044a1e8436481850021002e00587e7116a02a40598f790a0203e2005c0f31c6e02cc0058f78800702cc7bc8f7d0a02000c0948f77010e3a2c0798e37027a22bc3f0800b89ce002a043cf7d01663de428080870fe622d409e40879efa000c0948f77085602fc0438e3701fa03ec7b68f43062a0c3c7bf8f6b0d9640d47988eb71ea63b3ca88824d2bd905c63f092dc825302cc7bc85010152030c09e88af115a1f8445087eb02523db407b810101fa3a2c7a18e371d6e00ec98b8ecf2a8e0614ae68f7b0b32009a094c0a901663de46f38313062a0c3c7b88f7f1ed605c47458f311ea609340e48f7300c24b7471b80fb033204a47a141c9945e17dc30093211e4d066606380bf0846128c01b847d204e1a54a18417181e638dc7bf80b31ef23f34005d5711ee5000e0598f791efa14040058e8b01e603d409e8e3700ca3d0c0598f790a0202a406e88ab0006244c0c281992b9a3c9c7bd859928a104f605480b31ef203e606e85248007019445788ab0fc218840018078801702cc7bc8f7d0a0202a406e808d00163bfc03381fb1ff9002e0598f791efa1404054800b1e8603ec8ca8e36819338dc043c03b01663de428080a91f41002e04680b31ef23df428080a9018a03242be80f9110e18840328001001638dc07e8f6d010e3ddc1e884cb05b60b8c16f86bb1ea648047b5408780ca38dc043901681f302a40598f7901ba442a064cf7d03e202340598f790a0202a406e8ffd041a02a405980651c6e021c4ed89df0b3218f2054c0b31ef2031c6f3848501523dec24c8493091a38dc7b98f7501fa03cc07d84231f9a3db47458f4308f63dfc38f8631062a3df407c81f1124a03242ce80671dfd03e60598f7901523dec2498f73093238dc02a848d1eea108c24280c708f646ac3488fcd039e1eaa064c0b31ef2140404680dd0f9902a6064848501663de4063813d2ade1a342be80a91efa03f407980fb1eda3a2c7a180f90fd2235418e413d819202cc7bc80dd018e02fc6f38f7f1efa04f47b991ab084647bc58a867d0cd21a442be85991dfe019c0fd817103923db407b81011d163d0cae6862903be3b3c02f943112ea4cca0efc1e3210e4e020e7c0c3018a02fc69f8f368393030c06280bf03923a2c02d8d3f1e6e1eaa0e4c0b31ef23dfc38f83151efa07ec033850301ba023498381fd11b63dc437e86bb1f8a41ac7b5417181663de428180dd01fa03cc7b68e8b062a023485780f8827b3df40598f790a06037424a8e3701fa03cc07d8f6d1d163d0c38f80f90c525032064c48501663de42e88f7501fa03cc07d806b090e3db47458f431ee6023407c87e901923dfc18a86211ef903260648f7c825706b477f40c981fa3db40798e8b01663de407d8f4301f21fcc45a84ff01ba18a40f885290e3a032207ccf3105723d4a064c0b31ef213fc03580f91eee01540798e8b011a03ec7a180fd1eda037415c8f53008a0b8c06487e90145032606e8de703de237c7b8830f1ed61b2c06487c281f301540798e8b011a03ec7a180fd1eda02cc7bc84ff00d6037406380c51bce107415c8f53008a3cc417187e9125a221c0f7830f09963dc47b586bb0e3603267e287a10d3e45ea059c0f901fe3a2c71b813d232202cc7bf80ff02063d0c07c8e8b020a3db406e80c7018a1f743ef87e1110e1fac0648485025a36ec7678f7d02561ca43468a1f248a1c6c20a8f770d76141c265412b9c6e019401d92d50a76017c2d08f6b025619e42e382db014503263ef87eb027a02cc7bf80ff1c6e03e474581051eda03244e28f3105b60b7c7a98e511ed503267bb80c91eea129c7bb80c902e23dd2064c0c91ef61f74448819ba95205de2bf8f7c82e33ddc0598f7f01fe38dc07c8e8b1f9a3dcc9ae816d8cce006a064c0c91eee05b47be40c981f23a2c0818f4301663dfc6dd8ecf0192129495b416d82063d0c09680dd01f23a2c07f8e37027a36ec76787e310561f7403280c3255a05b410f81d902aa3c9a0b6c1051eda04f407f8e3701f23a2c19c834c81933dd409e80c30a761f7444880c90afa3df42858eff02d7069c01340c9a30a52a40648f72827b03fc71b806501f23a2c01d808d02063d0c0828f6d018602fc6f38185033257340c980811ef63b3c01381170afa16647ba853b1efa07c409e95650fba1f8444881ef0b4246142328f711ed6) (ReplayFast.packedGroup 6 0x3b3c86493d3029d02a6068862300063dd427f80090a3a02047a181850002379c11580f71c6e174407580a9029743249828ecf003e016c0c485251ee63bfc457841702fa42a42be84648153379c000818501023d0c00480d1045603dc71b80eb0f7e0fcc0018f7509fe01ac17f87371ea60bd417d80a881ef148484a40d180063dd4035800901023d0c0c28001046e08e40f481ff04060fcc7938f7d1ee2023c068909523260b6c0ac8f6c81a302047a18001030a08dc1008eff047200246f38e3703123b3c4db90c881533db48368f6a808f130c98840038012061400184af2621000e004851d01023d0c0c280011bce38dc00180471d9e015c86486e901a203cc0c880a90856491480b85170f02095c39b879f03fe18dc95782390cb60174a7f40f380ae281c02e903081a300240408f43008e3b3c02b90071c6e12ac0c840a9a2764322023ce3700063dcc0408f43030a06240cb8eff1ef608042cc813d294e00cc2558de70302114424a847f24ba006a001c00901023d0c0c280011bce000c7678189032e3bfc7bd82010b3204f424f818108a2406ca0c40038846061486484ef0e6e035c1008191093e47bc0018593124900260008185008e3dcc0048eff10aa38dc0c480271d9d014e0008185046d00260238f73015238dc004851d0ba202047a18e8b030a014a054c18500022152029c201014a0004029400981023d0c0548f151d9e3a2c0c294511e4e0774100817d0212011c7b98009093e128c0688f7a8013405c7be80091eed03460cb8e3681533a2c0238f7301523b3c28e80811e86061400088551c6e065c7bd85990ba214ec063c20100a502a60238f73030a003c655405380763e843118236808f3a2c07281850002011c2428487092a3dd471b82b901160aec7a980231eda0b8c7988a1f0fe23dfc42c83152a75011e74580531c6e011c05295711f421f7c3f586151e55014e74580c70046014c0548f528193529c77f40a981ca061405482bb1eda3cc43f687f3215222d487b8f7f143e3dd427f88d329e214947bd857d0c4617b2063ce8b030a000404580a9898612bc7bd88d31ee902962808f7c8147053c767408181463bfc0c281871d9e020471b80510002063c0598f7a8147020471b8185014a047c0548f790146030e00088551ee651442be8f1309860ae415d8f7526223d4c7b68e8b05c624ca054c0a5012e020471b81850002130415c912526220aec7a98ecf1d163db40ca808d01c2078c83991311ef63dc43f48f13228e3dd47be853b1efe01ac0f880d081473dec0ca80a31d9d02960408e37030a00040528ecf032a02a47bd40bf800202a6054801f0167130c04540a989863df4767800110aa3dcc0258f2703ae379c94793111ea63a2c07081251eee0aec7b6907322623dc43f4820902f605f498c83b71eea14ec219806b12260c547bf40a5810238dc0c281170147003c0a8408183263b3c0c28027801e053a005c417214e1192001c75b0eae10e2000c0bf0186000c3ab800b1e86000474580f31c6e009c0c2819301023b3c1bc80570295009e0008e8b01e638dc03280f71eda3df40058f4303e202cc7bc862902a6140400180a901ba030c87587dd0fc61f9c41588b524da089441f8f270676244a000cf7d00163d0c0598f790c52140405480dd011a149445688ab11621fac4158027044602840008045007618847a98e37056a3db419c80a4804f009c767800b1e86054c06181d90191009e0598f791efa002c7a186290a0202a406e804303c64f74050400b8006031c06180c519be04047458f6d00160b6c16f8f6b04b20b42005c00b0fda030c06280c719be3a2c07d8e3700760374051400b82be3b3c06180c5018e337c74580fb1c6e3df400180a90fc24c5c0c481971dfe3dec09e8f750016009a0afc1531efa433c79381f70006057c12780c3018a031c66f8e8b011a03ec71b803b02023db40598f791efa140405492dd02d21f7c18787eb1ed60b4416d88fe82bf030c06280c719be3a2c07d8e37007604047b680a901ba3d4c50892dc82a7000c3ae86070006030c8eb413d82421664a5341359e7a3c9a098cf77012607ba094c05f01fb003c0a940f989fa3dda064d57f1e4d00462be94f0800702cc7bc80c71bce3df400186251ef6002c7ba84ab002255bc24085cd2035004625585970b264112005cf7d00163ddc06180c5018e02cc7bc86291e86337c74580fb1c6e04047b6850100220b6c17182df1ea63dac72892011efe1aec18a871f123a1bfc45940118186031406380b31ef218a47a18cdf1d1603ec71b80a902be23fa005c0b31ef218a47a181011eda030c06280c719be3a2c07d8e370a0202a420e800b11fe1fb43f490a9110e52a430d84c8801702a406282db05c60b7c7a98f6b24021aec26581711145000e7be80031eea002c74580111e86009e07d80c88023023403580b31ef2140405480dd01f200440598f790a0202a40138e3701fa3db41878f6b027a22bc45690a911421fac0948f77083a52a493f84c90b123c9c2fb91b71dfd04a67988f53049a5582013c0b31ef2140405480dd2ae600ec03a820d015202cc7bc80c3017e379c85487e1262e551c0c295cd032602047bd8ecf022e009c2be87850b2a53c48ea8f73082a017c43e83b280233dfc0088f6d01fa38dc0808f4300d602a40598f790186))))) (q (q (q (ReplayFast.packedGroup 6 0x379c242849300ad01460228f7300123dec068849700a103460ab80d11e4e034c07e805180a238da07ecf43008a3dcc0048f7b004a188c001807500be06fc3f1882b147a450474540d39efa034479380091ef6000c41d90210fc6034c71b81af004d034e0228f73004a000c0009481262e3de4745863921264f4c9c740d1a3a23df40fd80091ef616040ab80451ee6009431180031e86014471b81bf0082017c06987dd0fc6202441581670b160e8c1f980191a56074a028c05101f9017e020954680a7014c745805f02e23bfa02fc02500123dec0228f730912115c2c1805f0be614dc2628027035e476202fc00902ae115c2d3405380123dec0228f730912115c01280531ef214dc02f80091ef601147b984890006382471b93170fba22447e38f7c80a700247bd80451ee61224012862309fe03940cc85251c6e22bc70490a9295e3bfa022c0091ef6000c0688f7502523de42758e8b02c63ddc0228e3702ee002a022c04501a23dd40948f7900123dec25a805300bf3bfc2c185a70be501160688f7502523de42758e8b00be00247bd80250c46000c24284911c6e014c81282b905763bfc0078f431ea63db40f6804505c63e6c0ec8fed1e4d058e094814d89c23de2094c0d11eea00247bd800309fe12340a688af11561f840948f7709ce3a2c98b8e371c12009c0d78eff1e86160c0f68158829b03447ba80091ef6123427f80250c46058c0a68e3682c703447ba80091ef6009c0d791871e85054e0078930829b03ac292412980123dec24690a90335034609480091ef6009431180030212045c08c8eff1e4e07cc0688e8b09d63de409280b702c6204c45a814d1c6e409431e414d89d63de40048f7b004a188c075849901f104960018485094638dc075815281a3108c25081171dfe046479381f3023a046c08480091ef6009431180031bce02dc0b1880d204220a43f18a3d1e86409471b93170932015e7bc8513124900266f3800900ae06940688f7300be108c094912902361b941fe90590ca63d52068c025032238dc02b8e8b0076037c00180d11ef218d47a18f7d029a3ddc2838419024a3c9c0be8165114505f608c8f77099217dc0e941658fc24642092c1d9024905360128009034a405c2ef802681a30644052c0a51c6d015e0008025032238dc0018de721261ba40a68f53007e015c7bc863509ca05947a18f7d1eee0be417980e703e2141c0498f6d1ed60c3c8514057832238dc02b8f73014b02940cc405780ae0024211849f0252115408c80d11e4d0536012800121261ba400481911c6e379c17e81651efa3de42808199187e3dca004c025032238dc3118f7500123de42e884ff01d6149408988ae80133dd401281910c6a3d0c7be817d1ee605340d38eff0b1200220a6c4eb1d16017c0128f7d0c6a3d0c0019375029a138479395111eee07643008a5082fb009431a8f431efa064471b80e70a763dd4001848b008201e43ee88910a16461477f857d022e069ca68926b02f9069601285e7004d066601281978c460656001955b290106460d98026831f1a7c89440f989ce03e4292418b9ef238dc24c85d10b323dea0c3cf7f062a3db20c1d31701be40720b8c117001e4e3a0b4c30d01b5057e71b800300f90566448880908ca00540b1415389ce58547bb414b81de000c01d919c80ff03bc001807e822b479472941139c6e000c88c40f3872a398a069c6270bae551a004ce37000613ac74584e11eee0024282841d01be034c079846d232207b43ee845d1012221c48281670996044c08a87710c9a1be488740f39c6e037c01d80031205034608b8eff03e6047408d84230006379c33989252036246ca1884fb0a2611fc7bb8f791efa15f42cb86011ca63dec409862511ba187205bc5811ef9020600194810fce22d43f188cf0baa163c2be8080810f3ea42794081a02e3dda02ecf53000638dc39c8f6d05c60d32029c1a51fe9002e248800983aa4c5a001c0811e8600240438e3703223dec0cb8ecf000600040c2820100ba08d2001c0031ef214dc0408f43010e38dc00481910402014a004c0091d16021c71b80031ef202047a18185000218d411b82011efa3bfc05b8485094a12c47ba853b1ee6162400540b781023d0c000818500063de431a82370472021c71b82011dfe0624767805d80ba053a056d2e50301021e0018f7901023d0c0c28001010e02a625f80a38c6a08dc20686bc810f000c7bc84c1010e3dec0018f7901023d0c0c28001224a022c767801f001e062c0608eff0ba608040be89bf1505021e0018f79030a021c76784c12249021e0408f431ef6062c8068efe8013000c7bc80811e86061400080091c6e021c11b86351ef606440cb8ecf0a6e03ca043c0091c6e01940018f7909d63dcc0408f43030a07a40ff820304023c9c7be8f711dfe023c0c48ecf23823db427280e906263ddc20c85070fee49fa004c0031ef202047a18185262212fc00785371ef6053c8068ecf03163bfa001c0031eea13fc004851d01023d0c0c280011bce034431180a3046a03dc0548e370ba202b40a58185000202047a180d1014608d405480ad016e1efc1f98de7001203dc0018f7505b61cdc17f82fb1eda43b404340a3801202047a18185040608041dc815326221adc358800f060e028a0a9c0811e86080477f8009030a38dc0c881890c6e) (ReplayFast.packedGroup 6 0x3de400881dd1e4e065477f8f7d01ca14042c08130824f10ac28b9027202e049c2d14141894601540a0419783323dcc270819683333dd47bd819b03463bfc0048ecf03323df20d1cf7b00123b3c00180010352022c02a91171ee5066e260819683333f248118fc6832f002476781e70021065680a922f2019064610081a91ef6002476780030002379c922808b251e01547a9800f0d3e1a9c7b985cf0aee2ab453a8abd092609a47bc84e314c6444c7fd404380123b3c0218f7b000603840f881e30c4e45fa0c5c42b0a2e409c80b953108b505f671b80df025905c62728e8b01c7037c07181659c6e056615d8f6c827f1294254812d9ef63ddc0048ecf1c6e00f4001812d1ef21264312850100ad04d60048ecf0402081409a8f42825b3dec71b80091d9e00f400184e509c23a2c7b9849700f2060c3ee81dd10123c9c08acfc923b63bfa050c0091d9e00f400185110a263ddc7ba84910afe00560ea80788023028415c80a11ea60024767801502163bfc0088f790086000c00082bb10aa3db40d681a905c63dec7a18631025a3e6a050ce3700123b3c7bc80e50086000c8b6401580223de40048ecf0086000c00a8f7b027e045405081831c6d0286008813f00aa02842518141831e4912050cf791eea13fc00880151ef604fc08a80e500123b3c021800301421fb43f98805116a050429285ad097605642f94115891a04547ba413f802a3dec0088f7901ca0024767804300063ddc05087ed0fe6201445a8141027e38dc0b2848d0b823dd480782bb1f9a3db438f8f7e82cb004400180091d9e010c7bc8f7b1eee04fc71b805501ca02843f988b509fa027429285ad26a23dd421184a322d504fe24c8182802b3de407280091d9e010c001801522da38da00ac0111ef2002476780030002402c42a8f43035a3bfc0f6862f083d00467bc80091d9e010c0018f731e2e3cac71b87ed2152201400a84931ef600442bc8140802b3de47b98f2b0fda201485480031e2e38dc0048ecf008602740b88f7b002a15c4008813f02fa3dd42568165075d05f679587ed111a42a43f4808d00d6105ca789153088e1f043b7826506de42d2008c0091d9e042c0868eff1e4e06b4789945100223dd200acf2b0fda2014072804329ca00540a041719e561fb440280e50aee458400a94e482cf000c0c1416581ca0024767804302a73df40958ff91015053624f901682971a842f5412b80123b3c001857d0b321f3c77f40c7896e15f40048ecf0006031c08a85991efa3bfc0fd944b101640843f587e3262e38dc805812a818f053406381591c6d031e0a9814b018e3d0a0a5c0091d9e078c0a540c78afa3dd40a980e500060024767804300f213fc3ee889108ca00540b28eff03563dd427f8001018d05960018f812042058e1a48f7c82b3139c74581531eea13fc2be80091d9e000402a808b02b23dec2d381a91e863adc86d918682b300247678003201606b47a18eff1d6e07b40ac87e882a714742be8f7500123b3c000848d0ba23dec273900b10aa3a2c7a181ad1d6e3bfc3f6880d270104562429245084a3df40b181530229058e24290170afa491428b842509c2139c7bc8e8b01ca14040988eff0316054e02a8e1c826302340048ecf0006000408581fb0ff2512c186880b000a1fac095ceb71e85045671b8485202e15f40048ecf007a000c79384e109ce3de40c58e8b01ca3bfc0ee8115014104a60048ecf03c6010c0018eff021607b408e857d025220140a08eb7083e1fa431185ad110e3dec25f860d26ca3dd47f886a52a0d04a60048ecf0fda3ada08ec0091d9e4e046dc880a8233002476784e109ca03f47b98e8b0fda1fbc3f5808d01c22034415811d1e4e046478995371dfe15f49c0411d80123b3c001810d147a1834213411ba7023bfa08ccf7500d60024767800300023df429d81f101a6439ca25830d1dfe081484e41178012426476740fd80123b3c27280f39d6e3a2a069c57d0b120204a288efe81a3000404c8f7d00123b3c00191f30a2a3d0c20280ed03e23c9c0eb8601044253a47dd40a580123b3c001957b07ea3a2c11284e702622092040c57f0b1204ac7bd4045808a108c04080550946115434f941881033de402284a1202e3ddc71b80eb00123b3c01e8623000602048079109115d02060228f7908461284040939d1efe506423d80d900021c7438f8f6d014a0ff43ca86e90c820d9c35390d6814b108c02d8e1c8103108c250847b09f63de471b80eb00123b3c01e862300063dec24c8057a2e601e2022c0451ee6188c7bc80571efa14040ca8e37095a06d42f886a70895015e7bc8f43008a00247678f730c46000c7be850103e2065c71b84ad202e107c7d48e8a80a712b40d6918080a35204878858e808b00247678f731ef23dec24985770c46000c02284af202e021a022ce37290202043f388b50b1e0a647bb4009808a3dcc0288eff00123de470480a48013014c7ba851300ae054c0228f7300123dec0288eff004a014c7ba847b1c1238dc24b859d08fa045c6f389250d1203cc007814f034618fc138801a80af14dc0124051808a3dcc0048f7b0006014408c8f2700ae034471b804102be1f7440480b71ca5034606880250012009c0d7863c81a3014408e811b0066014c7ba8de70a2612a44924057823a046c01980531eea01147b980091ef6)) (q (ReplayFast.packedGroup 6 0x2960d68f7a8147025c77f8159013b0004189830f062a3dc47b58f7f0132451a04bc0b5061a010c7bb80471ee610640048ecf00963df428381f10126000c085938122ce202c45080971c6e047474580a11eda020c04e40a18482010c7bb82b51ea609147b582ed0c9e0b4a04ecf7d00863ddc0008313061e0c547b88f6b1efe034428a86230c4e152425f8f7a812f40843f1811681071ce43948186808f011c77f8f7d012e047404140978afa16240514047813a011c71b80a51e4e025c10280a11ef602a42fb91b68143039c03280431eee3df428381f10126000c0008627014205a432840a981523dd40238e3700123b3c0218f7721321f74443936481531664a7a40a59c6e002476780431eee25947be4047813a010c7bb8f7d0a0e00247678ff5035a3dec31380a9008e1914793404780aa011c2428097014a3dd42118e1d1fed02967be8ff5035a3dec313809d00863ddc28381f10126000c000806b05720aec7a98f6d01da029443b8f71062a451c7bf40a98afa15fc051d4f51ee9011e04e80a31ef602cc7938097008e081405493b71c6d02a60218f771efa141c0f880091d9e000c0008065007a039c03c87dd0fc6224444392ad10560c3411080db0a2a144c7bf8f75083a52a4a79861b0df21332023cf7d00123b3c0018eff008e38dc01e80e700f21f74404850b015102ce0518f7b1efa010c7bb80091d9e000c08686011e7a3eec71b881d1fea20340d68eff069202a69c08f750afa53d2051c09d1efa07c400186270146088407080828147209c3f584eb001203cc767409d80123b3c0f18082805300247678f7b0aee08340018eff0376042c98880291d1502268db8f2680bf019424b80e720d2017a041c4eb1d1501fe0048ecf03c60042023c0431eee13ac0948e8a8087010c0418f7c808701fc74580471e86002476781e3002202247b9804b0086000c08c80e31c6d020e0238f4300fe3a2c0048ecf03c6004402181150256202c3f580fc80ff13947bc80471e863df404e8f75008601fc2be812b1026237418e407f89ca3de40238f431efa18a4280809d1eea03bc0218083202e1494256807f1c6d02762728f7901123dcc24384ff008e3d0c07780091d9e000c7be809d03e218a4110852503ae22bc03f8f27215238dc06994f0813b02247b98043000620a441287e10146520471b809d1eea12b480b409d904a028c041800301123dcc41487e1290238dc8548f7d008e3d0c021800929e2034c040850b011f02fc77f408381123dcc2428487202e3dd2023c09d1d1613940218f79008e020c7ba84ab202d020e00180891ee602a471b94810fce22d43ee88910fc203ac03280470086454c0598eff01060804793808f018e07dc7be40c789fe02247b9809b000242ac18680db0a323dfc37a856e8167010c02380b3000602247b980a91c6e52043ee880902c502ce0048ecf0212042c06440a9813a3a2c0218001009e06d4059404781123dcc021800301461f74a408e37036a011a051c57d01123dcc0218891101253c47ba812b1ef9011e04e8e8b008e010a04ec0891ee6010c0048ecf015215f404e81b501463dd40638f7900220394a7884ff090e07748548f27115e22547db40c7836a144431a84bf081a46ca051c0a301ca05c47bc40a3813a000402181b5095a02a42cc8eff1efa145c2be80091d9e031c0ee80a31e4e3de42808130813b02a42be809d011a010c0048ecf0006000471b80df024e0774793812d0a2e10ac2cc80051efa3bfc186810b03f61fe428795df1efd04b671b857d01123dcc00480031eea4b5422187dd112214ec8c241279c6e037c0048ecf01123dcc0258003018e038e96a8182818f02a40048ecf01123dcc0258153008502a6044804300123b3c00080c71e4e077400880a901c6121480b92d481c70004004804301123b3c0638f2703ba00440548e371ee6012c0b340a9836a02a2063c08d00860024767800301063bfc0858f7d03f6031c75f830d022a3dd429d858901c61fe208ac4c7202e05c409f40c78086020c77f8f7d03f60024767810b00ce02340448f730096000c0008f7901ca031c2808f750a2e405c0028485095a0c34834815e818f121c27f83490b12204c44d91848113010c0048ecf0006139c74580c7029a3dd42708f79002203940f181dd1e863c9c8058e370ba2110c3ee80831dfe142c7be4083823e529a021c12700863a2c08a8f7d01123c9c7bd80091d9e000c27284e71ef23dcc24986250aee04b42ea85d90afa16043c380451dfe020c80681d71e8504b6312850109260024767810d0006232c46488cd20f2202445791611f9214940eb8eff01e23d0c8e28f6c824f010c7458f7d1ef600247678f750afe13942738f791ee653c4aac94a4822b3df40218e8b098e04b42728f7881133df408a80431d16131c0938f79025a3dec0048ecf0006139c7b9857709262d940448a4c822b010c74581271ef23dec312850100123b3c2738f730926050429288af101a04520a0c1271ef23dec263812d00123b3c3128501000603bc7a181951dfe160430882c6825b38dc075812c824f010c2728e8a8087049c7a180431ef9049e263812702fa3df2093cf7b00123b3c0018197085605047b98577033212a47f9818b032215f477f81271e4e24048b18e52824f049c9e44199832e145c7bd80091d9e) (q (ReplayFast.packedGroup 6 0x8040218f771eea10740048ecf0006000480682371c6e06ac01e8f7b0016124474580b109d6222ca528f7280573dd401581771ef5013e0048ecf000600f40758056805715f40148f43008e08040048001294e06ac0158123024202b4031404780863ddc7ba8047101622849b285f71efa180479380291e8607fc0e840479eea3bfc0048ecf0216000c0b14029805201fc745804f1ee6011c7be8f790c520834029806700ca01ac77f8e371eea4c440d6863d05763f347b68f7f0e3e28c435986a50d5a28cca0c837f012228b2029cf7d00523de431480ef00863ddc28381f101260024767800300a6079443b4053805201fc745804f1ee6014c77f805f01023f347bf831506363db449b8f6a8103011c014807f1d163de47ba80810ba2123405293108103010c7bb841d0fc242a40148f7901de0024767800323aa0204a218e3680bf00a403f8e8b009e3dcc02d80951efa3de431480ef03e2010c7bb80091d9e000c0008829115e0884112900f03ae0cec0558f271eda0bb417b811f236e102498e860480a700a47be8f790c5203bc0f880091d9e000c0298f6d011e1c7404b8f7f00be2034414829080bf0024767810b009e3dcc0238f7d0006017a04bc30d005201fc745804f1ee600046f3832106363dc47b582ed09de0ffc1b3408f80123b3c085804f1ee6011c014807f1d163df47bc862901de010c7bb8507000614a445788b3101a236c9c08fc9069215f47bd8f7523de506449b851b0cfa3dfc96986fa80a70024767810b009e3dcc0238f7d00523de431480ef00863ddc28381f10126000c2078f7f00a614a4457880d00bf4e041a4857d29163dd2029c0091d9e042c0278f731efa00a47bc862901de07c4001833b044a3f344148f75101a0d22027c02900fe3a2c7be8f790c52010c7bb800300a238dc21b8fa8808f3df40148f790c5203bc0218f770a0e00247678003090a011c7ba804f1ee6012c20c80510a4a38dc45784ad111a528c7bd404f808e3dd4014807f1d163df47bc86290249011e242802900fe3a2c7be8f790c5203bc0218f77083a014c7b9804f1ef615fc8ea90a9008d014e0218f77083a3df40148f790c5203bc283800300a2149471b88af010242a48ea404f890a00a403f8e8b1efa3de431480ef0972044c023c8af01f100a67be81f100863ddc0048ecf0006011c7b9804b011e00a40278485097e129471b8f7501ce01e43f085ca809f00a40478f7d03e2010c7bb80091d9e000c04e80af009e3a2c0708eb7083e1fb43f487eb0c36203495680a3270201947ba8eff1c6e144c095820500a5013e04e8029011e011c7be81f100863ddc0048ecf009e3dd402f85cb0166203404b92d4809f0274014808f00863ddc0238f7308320024767804b1efa141c0f880930006000428980a90afa16640958eff10164084033810b114202f43e4823f01ce3db471b80a1009e0d443fd40b3811e002476780471ee6012c7be81f100863ddc001805f0b9642a43f080b2815f027401480431eee011c7b984191efa141c0578f75138e028a059c0792952020471b40af80863ddc28380a90256271c40540a9a2d210b401995ae8147023c0218f771efa141c0f8809300d6017c873409d80863ddc0238f7308323df40048ecf1e4e18047dd8823115249fa04bce0d01a6046a02fc0e701da0592014c08f00863ddc0238f731efa141c0f8809300123b3c7bd805f1c6e025c793809d0bee028c8db80288147010c7bb8093008e3dcc7be850703e2023c02f8e3700123b3c2bb84190006121425483411ee902760218f770126011c7b98f7d0a0e07c40478f7b00be38dc0048ecf0aee189c001809d119202a424280a30ba902a67bd80091d9e010c7bb8f7d008e3dcc04b8f270126141c0f8808f00be38dc20c80290152235c34c40a9840a010c6f3857d0afe494c7ba851322d21204216925f0c0a4b2204ec0431eee011c7b98f7d0a0e10640a24097821a075c30095b30aa23eea047c0471ee63df40218f7700123b3c000830d012e15f404e8e37014602047ba851322d21204017842d01b6023c7bd80290d4e15dc1028f270c1618046948d5a811f027471b8f7d012e028c000857d01023dd48b4802301160c34289802f01b6010c7bb81ad011e3c9c09482071d163dc4189831913d23db2047c09d1c6e3df404b80a3000215f40408f7522d2008c04581ad1dfe02bc0218f77008e3dcc20c80091d9e000c0eb914b114a49fa040cf7d001215fc06985890102023c7bd40a3895212fc7ba857f1ef5027604b8f7d013a129c7ba857f097a3dea04ec075012e15f402380431bce027496a851309021a343488f7f2aba56a4190831b1ee23f147b5409d808e01d404b857d061a00247678f731efa0834000809d1eea144c8b4802f01b6028c0db800f0181027600180091d9e012c05780790fba0c340218f770a0e00048f0850b0cfa3bfc04e8f6d014602a428a872d0556006a054cf7f0dea020c9b740a380863ddc10291070269025e05780091d9e011c7b9804b00863ddc00180971dfe028c71b80a9016602d47ba92d5002902d618680010a2616648b48481005e46947b8868d06423dfa059ce371ee608340048ecf00063dec0e08577092e2ab2054c0091d9e011c7b9804b00863ddc7be85070006121403c87dd0fc6224446791851eea12947bd862724dd) (ReplayFast.packedGroup 6 0x143ba84cf112500160088057000a080c2da826704690016007801100ae0fec00c80530f6246843d491a300aa1d543a586eb0e121c2c3028607000a3afc26394db038608bc07d80f520fa1b848c684f907a60e6c180873f0036097c72a80470b1a31340998ae680af014c02e805700c6490c1244063a4861ae43d8863b23421d54008860703fe179c11a405780ba468c8d087550c0e494c3d887a90c0a1f0ca6d9243001e014c02b80dd045e040c07d80f50d7212141838e5f1dba3b4c76a8e1b1d5e3b8476c808d0a020c3c0fd85890fe9017600885b50406014c008894d0f6201748f987a10c7608d416785e90d7101761018011046a4c4c02982490f62068431d4057a526015608087b123421ea43aa83290c0a146402a4007800e0f4a02ac94d000a41740ad40538f620134007801107a6578a008c94d0f62014c02a805704563b1411991fd2396036c92191a10f524bac194800f0eaa181c8e78031003e02ac008863b21ae48741469599086a0af2008c05500ae08ac8e587b1129a3b143d4823301b646843aa8607239e007c8e8832925d6490c97291fd0462004431a8537155e022c89a405780aa1ec402e80570f5101764eb805d22063c6402a92e5129a28e493b92430a6e4cdc039405f826e4c6c38d405da20625343968105212e28e409b801280af275c93b405581ae126a029c94d048e26da028d3291b45013e3ba91768097185c6ad404780322c7432f90bf19ad01162a38e30808714f4012402b8f6601ba014c03500460a3200ac0e924ae00fc8804011a89e4f3c303400b81de3ff2004c89307da1e9a001d263066a4682000c0010016000c2508f728007000424280091d9e005471b803d0006153c0048ecf00223dec2bb80151c6e010c7bb8419000200f4242934480230004255800a8003005471b800b00523d0c0218f77012600247678003000200447b9802b0afa3df42838045092e12547bd8f790b32144c31a8eff0a92042c0fd80830e721fe40748f6c808b3df401580091d9e005471b803d0016000c022955f025501160158003001200447678f731ef615dc5568015037a05bc9c980431eee3df428384191c6e00f42228889110e132493f85f710da3c9a015c02b008e3df2015c0451ef2002c015848100223dcc00a8e3700523d0c00084971ef618d40a58548808f002476780151c6e00f4001807d00863ddc283800b005611ec01980111ee610640148f430fba221c264927f0bee012a022c0431eee00447b98419002a38dc00180eb092a05b49af402b80223dcc00a8e370016010c7bb80030a263de47be8495290201442f987dd0c3615b2008c0151c6e002c21180110afa53d423d8f7909f63df40158f7b09321894027402b8016108c008857d08f64e74a0c80291e86379c015813d03564a8c228901a8057002c7be80151c6e15f4a7a8f7901d63dfc27d80091d9e00f40218f770126000c77f81fb00563db418a90a280573df477f81fb002a38dc0758f7f01ae036403280291e86010c7bb809300123b3c001802b0fba1f84404954f0b863dc41d192908057005471b80eb00123b3c01e800300ed004600880151c6e00ac7bc80eb00863ddc0058fcd1efe14240048ecf007a000c0228f7b093201e43f388b50a4a18947be4045802a38dc7bc80eb00123b3c01e800b00063df483f812a802300440158f790016005471b94190be612647bd86a70bd50046015800b008a00ac0148f430086002476791d3008e3a2c27a80110cee0774765804ba7923c9a023c02b1ef2010c7bb800b1f9a3dfc284805b2252188c00a8e3700523d0c982804f04ae12649a686371ef500ae000800b09d63a2ca7a851300863ddc7e68f7f0a120024767802b1dfe16747be8605187e011c2a48623011204340ee8632808f005402e402b801613ac745851300863ddc7e68f7f0a123df400a8e3701be0024767803d000607ec098944b1e4e202c0ee8ff8802b00ac7bd800b008e128c0148f430002015404581a91dfe02dc0048ecf0216010c7bb80151ef213f404980031f9a0aec7bf8f6d062a03c43fc81fb1ef9011e0218015010d00ae00a800b00523d0c02184ad036a402c98884f2802b002c0148f430952005431a81b5081a3fc200ac00b095200547fb8055031d00567bd800b0952144c0148f430086002476780031ee615dc00a8eff040206a48c0931123a63a2c52691b703ba3c9a00acf7b1ee60ae47a980091d9e042c03380431eee1064025809300561f1440580148057010c7bb841900123b3c2bb804b008e1124085800304ca050c0158800808f002476788890057202400acfc91ef9002e01580471eea00a47a180431eee0024767800300163de4029900d1c6e174401e80eb0029014e0058f79005600a47a1804704023dd40218f7700123b3c0008de70c46014c0d480f71d160044072955703ba121479380c30345014e0058f7900863ddc7ba85051c6e1744027400b8056011c7ba80291e86010c7bb80091d9e000c02986230c6a3dec7be805700be06a471b800b09223a2ca5484eb112e3dcc467926e80bf00a47a1820100863ddc0048ecf0006000411a818102f6513c8e981211e4e489c30083c280af00a47a18001008e080402b92e50469015e0148f4300a618d47bd802b008e3dd40d481751c6e124429b85f280a700ac0148f43008e)))) (q (q (ReplayFast.packedGroup 6 0x16e9b8805a813b4b940138097812207e2049c35b1fbd023e15b840a811b1ba490d4089804a000c2b040118f1e022400882790f161cbc044c02501122e643d8926b07321e3c2d58970811300943c587690f1e16ac31180030792183c5019352810f1d8c1d6406b80d61882041c06b18d5020603588de80ef01ac2ad4039807237f2039d0c127c20b62034d0972625002e039800f186601a44f8800b004a253ca038d43157216f40408077086e2de40a78cb514f2085442f90d307ae218c63987d7050a4a7a040c00f004a501c475886518662de465a8a7921a501de9ad86a71aa901ce0418025280e002c21f800f004a185c528897b113e17244a781471c1628ac2bd406981021584007806918662f843538d550bfa32d2034c077200a16ac005843f00e601a43a287470cd623a4460857b010e0db409c4087801e4b9460640778cce003c1d1807700d20dac1b98c1480ef003c03b8c3280d3002c007807300d2021c01286a7137e312c8628c40810f40142d5800b010e19c2034c00b0c262b544df86a700d1021e005861304d22fe435389bf17fa43145f74081931a481203bc077196901a656390c515b1012e19f84690bf621fc7e0400b8016012c00d86b525e9012e35686b126dd002e005804b0d6240bc028c7b10099012e005804b0106006c012800f17aa01443c5892110ba1ba429b8091221a1dfc6f890d3059e29e452892cd16f101466a98617172d012e040804a8017014404080830112002c3588c011b3a3334134836d010d002e04180890d62023ca918d01067e002c6cd877b00d20f240468d90801733245118d010106002c6a9408f97f62f440488be1132600945ea8545025d02365de878a81132f6c66e8caf0106020469b801b067e277468d800b0d3e34d2005c06b06da1da482d86130fa6467c393857507b60f64379800b21c50146041808100a25682025c04b173d014635880511b3a4b940448ad7072616e46c84089991e3d146a9405180a20244649836b180209a4043d3490d521a02028cecd0dd6021c6008ccd04d20db4866934910c21a0447a951f00a1021ea918afb0c2e2f82041c00f04e5020635b856a80ff3a6453f82e11eb900e601c8dce80fb1a3435c40799b76426203bcd530122356c9f28d530122356c1b686a71aaa0eac5f0807306aa0f3c9a4825f090a1ba46144073a00a17a401240558a8e1b8c053805480df1ec43be87750a6e15a2035c02700d625e4307896e80d7184430b89ee80cf053c183805e80c717d42e78dfc80bf373c3cf405b88aa016c844405d9a8248ba008c025004e017402f85bf0b621dac2dd869d12ae355c9468437001e09cca9180110f190176013805d00bf1c448f3405d804e16ec4ab86b103f1015e3d887a70f4619044eb92bb20b901568be84f4808f133c11e40198032490a022c00f187100c61138390804f000c012401f80061a7200cc20724d900462f38262800b3efc7854003801e1ec4001915507aa320c2d5806f002225340238019033e137410692fb000a0ea4a384005800600443d8806f008e00640cf80051906007c92493e2803f011c00887b1000601bc00c8c830b5645541ea800f129a137410692fb24d63c6c8fa871919be178c02291cb10e6009c30181cd20fa4974018801f00aa091c3454055851a033c5fa8af2808f0014007800323ea1c643d891551e3625340238607040e3504881942b1506000c8fa8873004e373c3454047800a0044013800323ea1ec48aa8c831e361dec4a6855f008e3f9c39f80550be250ac0cf91031126081c30484e51ce501562b3855f0006320c3bd8011129a14dc1a991032c1e529c02a40478e9e001400780110f62000c8aa83d523ea1bac0378f1b0ef63bd44a683d32432011c02b8a832856067c8818893284226ea02bd5390ee60a1c02b826909ad015e1b6838d10b642f4a2983de808f2d3c5b18bbb16422ee45d88b07067e09a4172402780061a7c007814f000647d438c87b122aa320c4a681b12206011c0138608808f000c64181b12206179c00d81b3129a1ffc0c280110f6201bc0238005001e405c27284e100ae1d3c301942100320f4c16d873f08260c5c0ec834d1c4d015e00191f50e321ec48aa894d004e181a023c00323ea1c644a6926b1a82011a02ac2a70e01011e00787b10006455478d91f5129a440ca15814e808b0404003c105220500163538003800a4c6c00180052206015c1b1894d2006490c6a0820713c5000e00380052206015c00180d500bd000e003800522062534022894d000a440c78c805d0bce1ffc023805500061d543bf86050c0e494c35c81b705721384271867a8007253400291030006350202ac0052206015c3a9891700a90176002894d09ba0172003d3130496001c02ec00522063c6425e8072800f001478c85e72626001c98d86b8800f00440028f1924c61d543a9874b001e440c3d880070f21015e288851513f5011e09b800522061ec498d852f00aa1d5430380470f52081c0aa4047800a440c297800f1e3235eca8891df00be0ccc02340558006014e38d9262804f081c6a04005800a544400887b1004e523c3aa846e808f398c15e4027800a01540134005800a0d0c023805500a60f2c2f84053800a1ad40294055abba092c935894d06ea50aa029c1370d1d011e09b80050d661a3a002c0110f62) (q (ReplayFast.packedGroup 6 0x46f280eb091e43a46fb87dd0d1a422c98a8e00800f004c354801105760ac4022867d0afa1d846fd80631b7e0004075848f0932001c6fb8dfd1be61a342cc8e011ba6140c00640079d92001c8de404580a21e4c0098045293e014c104820704060adc35482bb00aa1d843b280631ba637946df8de11bba188c0c6803f01ce06e4562945721de075c774405580221d8ca2086bd02e606dc2748dfb08ee36fc24a8e691be9014e93292e280a3004c3c99154808f1aa40094045808a05e40098751074101163a58751008a0c9c19283ba808b004c3a8804502020a948318234808b004c15286a9006e00943c98640806f1d8c3cc827f00631d343a590970ac9004e0188013004900c63a58793064e0ca43d240138ec21d8c01b82b70062004c35c85db00a2011c02240518f26550c31f40318ec21d8c01b82bb056e1ae42be8765006237946df803f0096013e0a78038809712f425b84ab009500c63b08763006e0d3c15d82b1056e1ae43a5874f0bc200c495d843108e6167a025cdf71bf615646fa4049829e017a023c34b12e501163c99001029100de15d80218f3236fc39c86b51bf6004424c8495091e37f46fa8df712c64b1c27a401f9b7e006e6fd848f1bed004e3cd8799052a032a008c0250006255a002c00f0bca006c2ee80110006002c3d88037000a30c4353821d008a117c0078c130f62000c01b8b110042071479740058d4e0044001800b0d6617942ee800505aa35346b885530ede191c00f8cbe800b17942ee80110006002c009801900361ba402b80050c222cfc5bf8b7703b60db4323841a800b1ec42f280370bba087421b80050c220f72002c5e9001e053c2ee83f31db2011c09994e305760ae41598b771d423e547b28001000a544c19d8950803f0db49e89110803317a400f4013801e0fcc35985e5003617743d88011006e1a9c10e801300965414024826900221a9c5f386470006002c2ee938917be1ec42f28037043a17a42d5800f003e00145e1926b050a00640b58a5f1db1006600d8761009e3c2c02883690032231c2fc8f2e800b0e8c0ae8004808f17a472182c3008e14fc20993132486451c2d740498d4e003c1f98c3d177e011419f864727de3e5433582bb0092041421b82c28027003c0098c3108be0112025c7b10bca00dc2ee86a7043a006c2f487610006003c7b282b90052158c9b8901f0a8207ac72182c31dd6011c18b80790825004e16a804b068d004601280091ada501c3538d67001235b43d680370d6e00444df821d002600246b686b7003626fc6a3845f157a3c2c4fe87610006354c142804f00a2006465c8f2f038a2df2028c01b006e3c041598e4305860624ad28ed8809f006c01b838103c2027c1df4013801235b435b8d67003600444df8d4708be1eb401b821d06ba003c935816b14f63b62008c0091ada27f44a78c7700362af46b380091ada1eb401b8d47043a0e949c64009804a004c00181f90012013c0088921001e000c13984690f19013e048800303f2004e3d892190026002400783d280131ec402680030f62013c009800900a23ce42a1853f014e00dc008892b110a1b7427c926b018a09d421289c30f0e014c106822f0f720fe469840538a7e190c2b083f7066e041c25c816080a3002436e804f24d61ec437b91a304ae0fb479c95e3272a150c6a080a70c8213e413a8d11084a016a004c7b1009a016402e87b1009e1ba402b8055006e004c935805100121ec402982cf2a5d0176028804f0dd2015c02a83a680b3013c374805700aa01443c3824880af41dc13f40559e361ec4a8186e924d6000c2f18d41014e42ec13a40519cba013cacf803723620444935800300aa036a027c091000601440fc40378eea00dc0278024806f009401b80132bc6003c1e9802500a200da027c00309d900de01280030eea13b401280030efe025a015c25504d5009e74c807f1d063a4a009c09d0f660134009809d257600943d992192bb6468c20095548027009404e92e50056194c95d80270f661ab490c8013006e0fa4200937a806f00dc8d0402b813a1b943588027006e1d8c3d9800f2576013c043802500561a7c00980570462555411880851f4e0af40db8fad266d015e01292bb006e1e1c02b402b813a1b9401386b1009e00dc012800f010e4aec3c3802b00af17c4979402b84621d8c007869f0572004c0db838300e1009e97280370f661e8c007809d0056016432a85b70a6a161432586ad0dca148c6e28057287e4dbc2ae802706e2071c1304027813a1ab4007943f0e26195401b86e5010e1ecc01380210f12248442e838b2aea0b141168085106635645c181c500ba39ca02bc02b0a6a1e2c49387d50e261bac01b87210a3a015c012405da162085a02cc09d0dca195415684d31b8a00dc0878024809f1ab404e4037813a00943bf877d0ea6009c3d9800f24324aec037822b046608c4200840703a2060402c844d08a6113c0a7808b009e516c01b805d04f60a7415e405d8456017202cc1810dca1e1c33d805900da54741fe8635055e200c4f3851e80df009404e92bb0dca1d4c050806f011e19ea037c7b3013a113c01292bb01421ab43b3802700de440c31f87a90a3a16ac02786eb10ae0cdc3c489270faa1c9497c406f804a1ecc95d80a1014609f41af933700dd028e3d9864081431ecc1f483eb26f5) (ReplayFast.packedGroup 6 0x7ac49f8a5f00160af414280008017108418b82df253238ea003c775200a18d41058005000e00143ba90050c6a082c98985152342179400786af0d4e11541b1853f003a007c79483d2800f4c4c28a8035005e00cc01186a705ae0d8a002d005000a0ae40028283000e18d43748057050a0062003c5e50bba00ac00287b70016001400185dd0eea00842f28011000e0b0c0308ecb0dd21caa003c283000b401400a80050bd21dd43db80cd01ae1e9c034808d0c82186494540058f6e0014374804d00ad00163ba80930f6e013400180070c1e001200cc5e9001e053c2ee8fbf101e006200ac003002a4c4c0148515241500a610d80150eea0c044a7802d25e617a480193132342000c3db8d1f05521ba401491c32a36000427b94e7057900160028088805b0054001853f24164c4a015c6a702fd005601585e90436029c00a802d099e08d2016c5e50bd24c444a780030eea1edc35382bd00020a14320402b8436496a000c001005500a60008072804300042a0401f800220ba00dc0010171005e0009478802b00044db4013800253da006c0012861002e00082fe800f002427686af001607e2000c00d004a006c00880071bda004c6fd80f1002e00543b187610d720acc15c867d0d1a00046f28df706220e7c12184ff091a121c6e580771bfa37d4988900b035a37840f68dd28037004c00a87930e69004e29b8015002e001c6f687630ec2004415c80130d7237946fb82b30cfa00041cf8dc31b9600c4420931109ca105c244889b1bf237f428281ad008e11b200bc53d002a1e4c00b84c3003637dcaef802324c2190200dc015002e130c0088dfb090e37d48059174802f37ec6fe801b002e37da00dc0151f9a12bc6fa84930021005e2468016802b00540218dbf0052007c0108015000e1e4c3cc873d006e37ec00b8495005a3f3400d402d9c0e166401640378e961d3c6ed85a509d200447e684951ba900a600a86b5003e008400a80070f261e6439e87612ade00a46db8dc90be20f042f5402980221e4c3b087310be217ac32081ab1bb6123c6eb401f802a001c3c987990e7a1ad400880292ade007a016ce031c0a123c6e040298f32001c00a86b50d4a055c27492450f261cf47e684f0804316ac01640178d6a004200ac007002e36fc33780290022008400a803b1bf60004188803d0fba00dc6ff8501007100de01e87dd002e00540108dbf1bf600041888065006d00f600b80291b7e001c01d866f0f361e4c3cc876500f600f4024403980ca1e6c3c98799122602046ee81fb23a2374c02f9451007a15f402580388077004401285e71ea100de6f0806b1bfd00b67a88024805336fc00b8dfb091e12540148df5187e37da014c015000e0af2010c0071bd9005600b8dfb055e001c00b8dbf0cde00843b1874b0f261d8435c8485005a3f5401b8ded1bca37ac0149143002a0c3c70087e50d760ccc42c871b0f4e04ec06b911e806f001c15780211b7e005c337802d1faa37946f682dd1bd500b600487630ec21ae46f280071bda0a7c242802d090a379401f8037008200ec6ff8501010501063a587930f4d00ee1da8dd303f637fa01bc0071bda1c7c70087610e9e0c3c6f587c30de100b68a187e7116a00fc3b187610eca50fc6d88269268e02ec29340219b7e005c3498020805300fc3b2871f287e0c543b19347293a09a43f38d6b116a184c78340218d52006c0084017804a14dc3a587930f46005c00387630ec2187c35c4017855e00846fa8dbf00ca001c6f680e90ec61d940008311096630fc00b801126e237dc2708031092200a46fc803b1bfa0b6c282829b069a24b46f0820f042224ba010c0210019005e0038ded01d238043b1874d0e961d844a38df7090a005a010c007002637b46df8df70082122c008949d097a1f746fe88911f8e37fa009c7630ec2129c03e40078026001c006c74b0f261e8a003c02d001a001cab7400d9bee00b4008848f1bf600b4008848b00ea00340228739188e425c010834d006337d42758dca804306140188036801b0adc16d800d0042001c0169169004604143cc80ab07f90086022802d0ec61e6c3b087390d72311c02794aa801b37ec15d8051030a00b400887630ec20ac400680210d71014601680070ec22abca3f404f947644da022c02d0ec61e6413f402d8f361e64022802d056e0a52016c04501321e643a6809b0da6025400e802d066e1d8c3b08765051a37ac6e58de50d6a1aa426d82e11332265489f8996808f37fc2c48dd2808b01143a582cf00490116022804725ca014a023c101006208d2022c0130ec201140048ac4808b1d940a780070ec201142f785c51bc6064c6e840458f2619043c984bd0c7d00de6df8de10f361e4c3cc876503260122018c74b0ea2080c10083bd00a5001e3a587510062011400383ba80270aec6df4007806201440ba80070afa1d940274007800e100c01883e500a205e402280130b32011c01b8e0e80a30114018874b0ea20efa022c031054a004a018c2b10576001c1a780130d52004402280cd01ae11e4018801e808b001c1af80130d52004415d8045000e014c0c28f250d7a01446fd40538ec61e6c3c987610f321d94033404586c2001e00986a500261e4c02280cb071e0ac40038105006246f4a3d40079bf6001c0c280130d52004415d82b100a30adc006c67d1b7e))) (q (ReplayFast.packedGroup 3 0x40142ee85e50bd21dd41df8f0102d63b2c006400ba00a17942ee877523421edc00385e9000a000c007800b0d661abc0ce8ecb2996006c32083b120163b2415e400b801e1dd480285e90bca177400393130016003680285e50bd2001c00885dd0eea4684989956f05864c44002800f0a720ae415d800d004e297a009d3a509e5003677684710025002e0089223001a4e7499f81510585001e80285e9001e053c80293130a2a1dd48d08635000a003c10586a706c6001c07f801f24ee0f4a003c775262600148d080070a2a041493b94aa800f40143ba9313001e00142f485e50bba55bc00386a72006004400187b704de) (q (ReplayFast.packedGroup 2 0x13b2000c6af000e1edc3208003200a1edc3ba800b0bba1a9c00086b326261794ab785e92342001c0088005001e3b2400682c3262203ec191801320b9003680582bd0042532a005d31300161a1c3ad90050bca17743ba956f000e00442f486af033a003415982c30852199436286c7002d0036005875b24d6) (ReplayFast.packedGroup 0 0x4a000401280030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36262 : (runProg 6 (evenMask 217) (s36262,get4 s36262 0) p36262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h84 h92 h93 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3412,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R Z4571 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1635,Z5290,Z1635,Z1635⟩,⟨Z2310,(R (R Z6566 u28 28) u92 92),Z2310,Z2310⟩⟩,⟨⟨(R u84 Z181 84),Z3616,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z902 84),Z4796,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1816,Z5473,Z1816,Z1816⟩,⟨(R Z2634 u52 52),Z6948,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1123,(R Z4932 u78 78),Z1123,Z1123⟩,⟨(R u7 Z1986 7),Z5626,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u63 63),Z7227,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z544,(R Z4098 u78 78),Z544,Z544⟩,⟨(R u121 Z1277 121),(R (R Z5017 u78 78) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5797,Z2196,Z2196⟩,⟨(R u121 Z3058 121),Z7612,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4624,Z780,Z780⟩,⟨(R u1 Z1675 1),Z5344,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2426 u63 63),(R (R Z6754 u28 28) u92 92),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z269 u38 38),Z3663,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z948 84),Z4829,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u116 Z1847 116),Z5496,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2697 116),(R (R Z6994 u28 28) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3859,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R Z4950 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z5667 u106 106),Z2047,Z2047⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7308,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4278,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1340 u92 92),(R Z5036 u78 78),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R Z2237 u111 111),Z5832,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3255 127),(R (R Z7734 u28 28) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,(R Z4734 u78 78),Z811,Z811⟩,⟨Z1728,Z5382,Z1728,Z1728⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z6840 u28 28) u92 92),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z319 71),Z3713,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1032,(R Z4864 u106 106),Z1032,Z1032⟩,⟨(R u116 Z1863 116),(R (R Z5549 u93 93) u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7073,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z3986,Z462,Z462⟩,⟨Z1198,(R (R Z4970 u78 78) u93 93),Z1198,Z1198⟩,⟨(R u102 Z2072 102),Z5702,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2941 57),Z7399,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4384 u93 93) u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1392 u92 92),Z5210,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2253,Z5998,Z2253,Z2253⟩,⟨Z3317,(R (R Z7762 u28 28) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,Z4772,Z869,Z869⟩,⟨Z1779,Z5438,Z1779,Z1779⟩,⟨(R u121 Z2550 121),Z6892,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3775,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z4887,Z1082,Z1082⟩,⟨(R u102 Z1951 102),Z5596,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z7134 u28 28) u92 92) u111 111),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨Z514,(R (R Z4065 u78 78) u93 93),Z514,Z514⟩,⟨(R u84 Z1226 84),(R Z4988 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2123 121),(R Z5770 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7518,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u46 Z661 46),Z4486,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1565,(R Z5269 u106 106),Z1565,Z1565⟩,⟨Z2277,(R (R Z6310 u28 28) u92 92),Z2277,Z2277⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),(R Z4579 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,(R Z5317 u106 106),Z1652,Z1652⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z6630,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u84 Z187 84),Z3632,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z908,Z4804,Z908,Z908⟩,⟨Z1820,Z5478,Z1820,Z1820⟩,⟨(R u116 Z2642 116),(R Z6956 u111 111),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨Z1127,(R Z4937 u78 78),Z1127,Z1127⟩,⟨(R u7 Z1993 7),Z5633,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z2859 127),(R (R Z7249 u28 28) u92 92),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z548,(R Z4103 u78 78),Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5022 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z5802,Z2207,Z2207⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7643 u28 28) u92 92),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z791,Z4640,Z791,Z791⟩,⟨(R u65 Z1695 65),Z5349,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,(R (R Z6783 u28 28) u92 92),Z2463,Z2463⟩⟩,⟨⟨(R u102 Z292 102),Z3670,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z969,Z4835,Z969,Z969⟩,⟨Z1851,(R (R Z5511 u93 93) u106 106),Z1851,Z1851⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7000 u28 28) u92 92),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z436,Z3863,Z436,Z436⟩,⟨(R u71 Z1165 71),(R (R Z4956 u78 78) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2054 u38 38),Z5672,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z2910 116),Z7325,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z577,(R Z4331 u106 106),Z577,Z577⟩,⟨Z1361,(R Z5040 u78 78),Z1361,Z1361⟩,⟨(R Z2241 u111 111),Z5839,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7743 u28 28) u92 92),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z825 1),(R Z4738 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1737 u38 38),Z5390,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2512 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z324 71),Z3725,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1050,Z4869,Z1050,Z1050⟩,⟨(R Z1893 u38 38),(R Z5560 u93 93),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2758,Z7084,Z2758,Z2758⟩⟩,⟨⟨Z480,(R Z4010 u106 106),Z480,Z480⟩,⟨(R Z1207 u20 20),(R (R Z4974 u78 78) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2081,(R Z5756 u106 106),Z2081,Z2081⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7446 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z621,(R Z4416 u93 93),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5217,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,Z6014,Z2257,Z2257⟩,⟨Z3323,Z7799,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4777,Z882,Z882⟩,⟨Z1789,Z5446,Z1789,Z1789⟩,⟨Z2570,Z6906,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z340 7),Z3782,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,Z4896,Z1103,Z1103⟩,⟨(R u102 Z1962 102),(R Z5611 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7149 u111 111),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z519,(R Z4074 u78 78),Z519,Z519⟩,⟨Z1235,(R Z4994 u78 78),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R Z5775 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3020 57),(R (R Z7527 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z705,(R Z4555 u106 106),Z705,Z705⟩,⟨(R u127 Z1588 127),(R Z5273 u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2287,Z6422,Z2287,Z2287⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3428,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z764,Z4590,Z764,Z764⟩,⟨(R Z1657 u92 92),Z5324,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6716,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z928,Z4810,Z928,Z928⟩,⟨Z1827,Z5485,Z1827,Z1827⟩,⟨(R u116 Z2647 116),Z6978,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3832,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R (R Z4942 u78 78) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5644,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2864,(R (R Z7253 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨Z555,(R Z4216 u106 106),Z555,Z555⟩,⟨Z1319,(R Z5026 u78 78),Z1319,Z1319⟩,⟨Z2213,Z5817,Z2213,Z2213⟩,⟨(R Z3120 u92 92),(R (R Z7648 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,Z4661,Z803,Z803⟩,⟨(R u65 Z1703 65),(R Z5373 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6798,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z306 7),Z3692,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4841,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1855,(R Z5525 u93 93),Z1855,Z1855⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7045,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,⟨(R u71 Z1172 71),(R Z4960 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2059 102),Z5678,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z2917 116),(R (R Z7356 u28 28) u92 92),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z585,Z4340,Z585,Z585⟩,⟨Z1378,(R Z5045 u78 78),Z1378,Z1378⟩,⟨Z2245,Z5860,Z2245,Z2245⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7748 u28 28) u92 92),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3534,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4743 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1751 102),(R (R Z5421 u93 93) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u57 Z2525 57),Z6858,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3732,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1070 u93 93),Z4873,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1899 102),(R Z5567 u93 93),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2769 u125 125),Z7107,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z490 u106 106),Z4018,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1215 84),(R Z4979 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2093 57),(R Z5761 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2953 121),(R (R (R Z7450 u28 28) u92 92) u111 111),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4435,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u126 Z1544 126),(R Z5227 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2261,Z6154,Z2261,Z2261⟩,⟨Z3328,Z7836,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z886 u20 20),Z4786,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1793,(R Z5464 u106 106),Z1793,Z1793⟩,⟨(R (R Z2585 u54 54) u58 58),Z6920,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z344 7),Z3787,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R (R Z4923 u78 78) u93 93),Z1108,Z1108⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5615 u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2829,(R Z7167 u111 111),Z2829,Z2829⟩⟩,⟨⟨Z525,(R (R Z4084 u78 78) u106 106),Z525,Z525⟩,⟨(R u57 Z1245 57),(R Z4998 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2145,(R Z5780 u106 106),Z2145,Z2145⟩,⟨(R u57 Z3033 57),(R (R Z7588 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4560 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1600 u93 93),Z5278,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2292 u106 106),Z6514,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4610,Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5337 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u46 (R Z2370 u38 38) 46),(R (R Z6721 u28 28) u92 92),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),(R Z4817 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1836,Z5491,Z1836,Z1836⟩,⟨Z2659,Z6988,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z418 65),Z3840,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1143 7),(R Z4946 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5663 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2869 127),(R Z7275 u111 111),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z564,Z4244,Z564,Z564⟩,⟨(R Z1336 u92 92),(R Z5031 u78 78),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨(R u126 Z3204 126),(R (R Z7693 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z35,Z35⟩,⟨(R Z807 u78 78),Z4694,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1714,(R Z5377 u106 106),Z1714,Z1714⟩,⟨Z2500,Z6818,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z315 7),Z3703,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z4860 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1859,(R (R Z5545 u93 93) u106 106),Z1859,Z1859⟩,⟨(R u116 Z2713 116),Z7059,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z456,Z3939,Z456,Z456⟩,⟨Z1184,(R Z4964 u78 78),Z1184,Z1184⟩,⟨(R u102 Z2068 102),Z5689,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u116 Z2923 116),Z7366,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z594,Z4359,Z594,Z594⟩,⟨(R Z1388 u92 92),(R Z5052 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2249,Z5974,Z2249,Z2249⟩,⟨(R u126 Z3303 126),(R (R Z7753 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R Z4747 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,(R Z5433 u106 106),Z1767,Z1767⟩,⟨(R u121 Z2542 121),Z6865,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z332 71),Z3754,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1075 u93 93),Z4878,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1905 102),(R Z5588 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2803 126),(R (R Z7130 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z497,(R Z4056 u78 78),Z497,Z497⟩,⟨(R u84 Z1221 84),(R Z4984 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2100 57),(R Z5765 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),Z7508,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z654,(R Z4474 u106 106),Z654,Z654⟩,⟨Z1555,Z5249,Z1555,Z1555⟩,⟨Z2268,Z6210,Z2268,Z2268⟩,Z3339⟩⟩,⟨⟨⟨Z163,Z3611,Z163,Z163⟩,⟨(R u84 Z892 84),Z4791,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,(R Z5468 u106 106),Z1808,Z1808⟩,⟨(R u116 Z2602 116),Z6935,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3805,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1116,(R Z4928 u78 78),Z1116,Z1116⟩,⟨(R (R u102 Z1976 102) u110 110),Z5620,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2838,(R (R Z7192 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨Z538,(R Z4091 u78 78),Z538,Z538⟩,⟨(R u121 Z1265 121),(R (R Z5013 u78 78) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2154 46),(R Z5786 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3048 121),(R (R Z7592 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4564 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5285,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2299 46),(R (R Z6546 u28 28) u92 92),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R Z4572 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z5292,Z1640,Z1640⟩,⟨Z2339,Z6602,Z2339,Z2339⟩⟩,⟨⟨(R u84 Z183 84),Z3617,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z903 84),Z4797,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1817,Z5474,Z1817,Z1817⟩,⟨(R Z2635 u52 52),(R (R Z6949 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1124,(R Z4933 u78 78),Z1124,Z1124⟩,⟨(R u7 Z1987 7),Z5629,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2853 127),(R (R Z7228 u28 28) u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z545,(R Z4099 u78 78),Z545,Z545⟩,⟨(R Z1282 u93 93),(R (R Z5018 u78 78) u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2198,Z5798,Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z7617,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4625,Z782,Z782⟩,⟨(R u65 Z1689 65),Z5345,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,Z6757,Z2454,Z2454⟩⟩,⟨⟨(R Z270 u38 38),Z3665,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z950 84),Z4832,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1848,Z5500,Z1848,Z1848⟩,⟨(R u116 Z2698 116),(R (R Z6996 u28 28) u92 92),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z428 65),Z3860,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R (R Z4952 u78 78) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2049,(R Z5668 u106 106),Z2049,Z2049⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7309,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z573,Z4306,Z573,Z573⟩,⟨Z1341,(R Z5037 u78 78),Z1341,Z1341⟩,⟨(R Z2238 u111 111),Z5833,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7736 u28 28) u92 92),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R Z4735 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1732,Z5383,Z1732,Z1732⟩,⟨(R Z2506 u110 110),(R (R Z6841 u28 28) u92 92),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u71 Z320 71),Z3715,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1038,(R Z4865 u106 106),Z1038,Z1038⟩,⟨(R u116 Z1864 116),(R Z5552 u93 93),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7074,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z464,Z3988,Z464,Z464⟩,⟨Z1202,(R (R Z4971 u78 78) u93 93),Z1202,Z1202⟩,⟨Z2073,(R Z5753 u106 106),Z2073,Z2073⟩,⟨(R u57 Z2945 57),(R (R Z7413 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,(R Z4392 u93 93),Z599,Z599⟩,⟨Z1393,(R Z5212 u106 106),Z1393,Z1393⟩,⟨Z2254,Z6002,Z2254,Z2254⟩,⟨Z3318,(R (R (R Z7763 u28 28) u92 92) u111 111),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z88,Z88⟩,⟨Z871,(R Z4774 u106 106),Z871,Z871⟩,⟨Z1782,Z5440,Z1782,Z1782⟩,⟨(R u121 Z2551 121),(R Z6898 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3776,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z4889,Z1088,Z1088⟩,⟨(R u102 Z1953 102),(R Z5608 u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2813 126),(R (R Z7136 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z515,(R (R Z4068 u78 78) u93 93),Z515,Z515⟩,⟨(R u84 Z1227 84),(R Z4989 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2125 121),(R Z5771 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7523 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z663,Z4504,Z663,Z663⟩,⟨(R Z1578 u63 63),(R Z5270 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2278,Z6334,Z2278,Z2278⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3424,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z754 u111 111),(R Z4580 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1653 u92 92),Z5318,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R (R Z2347 u111 111) u125 125),Z6638,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩⟩,⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z909,Z4806,Z909,Z909⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R u116 Z2644 116),(R (R Z6961 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1128,(R (R Z4938 u78 78) u93 93),Z1128,Z1128⟩,⟨(R u7 Z1995 7),Z5634,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2860 127),(R (R Z7250 u28 28) u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z550,(R Z4107 u78 78),Z550,Z550⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5023 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2208,Z5807,Z2208,Z2208⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7644 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,Z4644,Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z5353 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u46 Z2465 46),Z6794,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R Z294 u78 78),Z3689,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z997 84),Z4836,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1852 116),(R Z5518 u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2704 116),Z7002,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z440,Z3864,Z440,Z440⟩,⟨(R u71 Z1167 71),(R Z4957 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z5673,Z2055,Z2055⟩,⟨(R u116 Z2911 116),Z7336,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z579,(R Z4332 u106 106),Z579,Z579⟩,⟨(R Z1363 u28 28),(R Z5042 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7744 u28 28) u92 92),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z828 1),(R Z4739 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1739 102),Z5392,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u57 Z2515 57),(R (R (R Z6845 u28 28) u92 92) u111 111),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3726,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,Z4870,Z1053,Z1053⟩,⟨(R Z1894 u38 38),(R Z5563 u93 93),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2761,(R (R Z7085 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R Z487 u78 78),(R Z4011 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u84 Z1209 84),(R (R Z4975 u78 78) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z5757 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2949 121),(R (R Z7447 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z638,(R Z4432 u106 106),Z638,Z638⟩,⟨(R (R Z1472 u30 30) u61 61),Z5218,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2258,(R (R Z6062 u28 28) u92 92),Z2258,Z2258⟩,⟨Z3325,(R Z7800 u111 111),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3577,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z883,Z4779,Z883,Z883⟩,⟨Z1790,Z5447,Z1790,Z1790⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6907 u28 28) u92 92),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z3783,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1104,Z4901,Z1104,Z1104⟩,⟨(R u102 Z1963 102),(R Z5612 u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2825,(R Z7155 u111 111),Z2825,Z2825⟩⟩,⟨⟨Z520,(R (R Z4081 u78 78) u106 106),Z520,Z520⟩,⟨(R u57 Z1239 57),(R Z4995 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2140,(R Z5776 u106 106),Z2140,Z2140⟩,⟨(R u57 Z3021 57),(R (R Z7568 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4556 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),(R Z5274 u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2289 u106 106),(R (R Z6454 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z768,Z4594,Z768,Z768⟩,⟨(R Z1658 u92 92),(R (R Z5330 u93 93) u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6717,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z932,Z4811,Z932,Z932⟩,⟨Z1829,Z5486,Z1829,Z1829⟩,⟨(R u116 Z2649 116),(R (R Z6982 u28 28) u92 92),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3833,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1137 7),(R Z4943 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z5647,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2865 127),(R (R (R Z7254 u28 28) u92 92) u111 111),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z557,Z4224,Z557,Z557⟩,⟨Z1320,(R Z5027 u78 78),Z1320,Z1320⟩,⟨Z2217,Z5818,Z2217,Z2217⟩,⟨(R u126 Z3200 126),(R (R Z7689 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z4665,Z804,Z804⟩,⟨(R u65 Z1704 65),(R Z5374 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,Z6799,Z2497,Z2497⟩⟩,⟨⟨(R u7 Z308 7),Z3694,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4842,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1856 116),(R (R Z5542 u93 93) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7050 u111 111),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z452,Z3881,Z452,Z452⟩,⟨(R u71 Z1174 71),(R Z4961 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2061,Z5680,Z2061,Z2061⟩,⟨Z2920,(R (R Z7357 u28 28) u92 92),Z2920,Z2920⟩⟩,⟨⟨Z587,Z4346,Z587,Z587⟩,⟨Z1379,(R Z5048 u78 78),Z1379,Z1379⟩,⟨Z2246,Z5864,Z2246,Z2246⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7749 u28 28) u92 92),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4744 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),(R Z5425 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2535 121),Z6859,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3742,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,Z4874,Z1072,Z1072⟩,⟨(R u102 Z1900 102),(R Z5568 u93 93),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2770 u125 125),(R (R Z7108 u28 28) u92 92),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4022,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1217,(R (R Z4981 u78 78) u106 106),Z1217,Z1217⟩,⟨(R u57 Z2095 57),(R Z5762 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2955 121),(R (R Z7491 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4440,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5237 u106 106),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2262,(R (R Z6194 u28 28) u92 92),Z2262,Z2262⟩,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z887 u20 20),Z4787,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1796,(R Z5465 u106 106),Z1796,Z1796⟩,⟨(R u116 Z2589 116),(R (R Z6922 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3789,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,(R Z4924 u78 78),Z1110,Z1110⟩,⟨(R (R u102 Z1972 102) u110 110),Z5617,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2831,(R (R Z7178 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z526,(R Z4086 u78 78),Z526,Z526⟩,⟨(R u57 Z1248 57),(R Z4999 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2147 46),(R Z5781 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3034 57),(R (R Z7589 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4561 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5279,Z1606,Z1606⟩,⟨Z2293,(R (R Z6534 u28 28) u92 92),Z2293,Z2293⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z775,Z4614,Z775,Z775⟩,⟨(R u1 Z1668 1),Z5340,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2402,(R (R Z6738 u28 28) u92 92),Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z943,(R Z4818 u93 93),Z943,Z943⟩,⟨(R Z1844 u52 52),Z5492,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2665,(R Z6989 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z421 65),Z3841,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1145 7),(R Z4947 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5664 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2874,Z7295,Z2874,Z2874⟩⟩,⟨⟨(R Z569 u28 28),Z4248,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1337 u92 92),(R Z5032 u78 78),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2225,Z5823,Z2225,Z2225⟩,⟨(R u126 Z3206 126),Z7705,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u78 78),Z4711,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1715,(R Z5378 u106 106),Z1715,Z1715⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6819 u28 28) u92 92),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z316 7),Z3706,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4861 u106 106),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1860 116),(R (R Z5546 u93 93) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2719,(R Z7065 u111 111),Z2719,Z2719⟩⟩,⟨⟨Z457,Z3947,Z457,Z457⟩,⟨Z1191,(R (R Z4966 u78 78) u93 93),Z1191,Z1191⟩,⟨(R u102 Z2069 102),Z5690,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2924,Z7370,Z2924,Z2924⟩⟩,⟨⟨(R Z595 u92 92),Z4360,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1389 u92 92),(R Z5054 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2250,Z5978,Z2250,Z2250⟩,⟨(R u126 Z3304 126),(R (R Z7755 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),(R Z4748 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R u121 Z2544 121),Z6874,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z333 71),Z3756,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1076,Z4883,Z1076,Z1076⟩,⟨Z1909,Z5589,Z1909,Z1909⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z7131 u28 28) u92 92),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z500,(R Z4058 u78 78),Z500,Z500⟩,⟨Z1222,(R Z4985 u78 78),Z1222,Z1222⟩,⟨(R u57 Z2102 57),(R Z5766 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),(R Z7509 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u46 Z656 46),Z4477,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1556,Z5250,Z1556,Z1556⟩,⟨Z2273,Z6214,Z2273,Z2273⟩,Z3341⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3613,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z894 84),Z4793,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1813,(R Z5469 u106 106),Z1813,Z1813⟩,⟨Z2611,(R (R Z6936 u28 28) u92 92),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z365 71),Z3806,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1118,(R Z4929 u78 78),Z1118,Z1118⟩,⟨Z1977,Z5622,Z1977,Z1977⟩,⟨(R Z2846 u63 63),Z7203,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z540,(R Z4092 u78 78),Z540,Z540⟩,⟨(R u121 Z1270 121),(R (R Z5014 u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2160 u58 58),Z5789,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7593 u28 28) u92 92),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4566 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5286,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u46 Z2300 46),(R (R Z6550 u28 28) u92 92),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z4576 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,Z5294,Z1641,Z1641⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z6610,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u84 Z184 84),Z3619,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z904 84),Z4801,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,⟨(R Z2637 u52 52),Z6954,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1125,(R Z4934 u78 78),Z1125,Z1125⟩,⟨(R u7 Z1990 7),Z5630,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2855,(R (R Z7238 u28 28) u92 92),Z2855,Z2855⟩⟩,⟨⟨Z546,(R Z4100 u78 78),Z546,Z546⟩,⟨Z1288,(R (R Z5019 u78 78) u106 106),Z1288,Z1288⟩,⟨Z2202,Z5799,Z2202,Z2202⟩,⟨(R u121 Z3060 121),(R (R Z7633 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3469,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,Z4628,Z783,Z783⟩,⟨(R u65 Z1692 65),Z5346,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6765,Z2459,Z2459⟩⟩,⟨⟨(R Z271 u38 38),Z3666,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z952 84),Z4833,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1849,Z5504,Z1849,Z1849⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6997 u28 28) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z4953 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2052 u38 38),(R Z5669 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7313,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z574,(R Z4316 u93 93),Z574,Z574⟩,⟨Z1355,(R Z5038 u78 78),Z1355,Z1355⟩,⟨Z2239,Z5835,Z2239,Z2239⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7737 u28 28) u92 92),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z4736 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1734 u38 38),Z5384,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2507,(R (R Z6842 u28 28) u92 92),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z321 71),Z3716,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R Z4866 u106 106),Z1044,Z1044⟩,⟨Z1866,(R Z5553 u93 93),Z1866,Z1866⟩,⟨Z2746,(R Z7079 u111 111),Z2746,Z2746⟩⟩,⟨⟨Z465,Z3990,Z465,Z465⟩,⟨(R Z1203 u20 20),(R (R Z4972 u78 78) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,(R Z5754 u106 106),Z2074,Z2074⟩,⟨(R u57 Z2946 57),(R (R Z7444 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z609,(R Z4396 u93 93),Z609,Z609⟩,⟨Z1461,Z5213,Z1461,Z1461⟩,⟨Z2255,Z6006,Z2255,Z2255⟩,⟨Z3319,(R (R Z7765 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z873,Z4775,Z873,Z873⟩,⟨Z1787,(R Z5444 u106 106),Z1787,Z1787⟩,⟨Z2556,Z6903,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z338 7),Z3778,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4891,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),(R Z5609 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7141,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z517,(R Z4069 u78 78),Z517,Z517⟩,⟨Z1228,(R (R Z4992 u78 78) u106 106),Z1228,Z1228⟩,⟨(R u121 Z2126 121),(R Z5772 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7524 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4553 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1584,(R Z5271 u106 106),Z1584,Z1584⟩,⟨Z2285,(R (R Z6362 u28 28) u92 92),Z2285,Z2285⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3425,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z4582 u106 106),Z758,Z758⟩,⟨(R Z1654 u92 92),Z5319,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6650,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3635,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z4807,Z915,Z915⟩,⟨Z1823,Z5481,Z1823,Z1823⟩,⟨(R u116 Z2645 116),Z6965,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R Z4939 u78 78),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z5636,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2862 127),(R (R Z7251 u28 28) u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z551,(R Z4114 u78 78),Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5024 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2210,Z5809,Z2210,Z2210⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7645 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3488,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z801,Z4649,Z801,Z801⟩,⟨(R u65 Z1700 65),Z5354,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u46 Z2467 46),Z6795,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u7 Z304 7),Z3690,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),(R Z4839 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1853,(R (R Z5522 u93 93) u106 106),Z1853,Z1853⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7005,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,⟨(R u71 Z1169 71),(R Z4958 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2057 102),Z5676,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2914,(R (R Z7353 u28 28) u92 92),Z2914,Z2914⟩⟩,⟨⟨Z581,Z4334,Z581,Z581⟩,⟨(R Z1364 u28 28),(R Z5043 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2243,Z5847,Z2243,Z2243⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z7745 u28 28) u92 92) u111 111),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R (R Z4741 u78 78) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1744 102),Z5406,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u57 Z2518 57),(R (R Z6847 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3727,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1056,Z4871,Z1056,Z1056⟩,⟨Z1897,(R Z5564 u93 93),Z1897,Z1897⟩,⟨(R Z2766 u125 125),(R Z7092 u111 111),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4012 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1210,(R (R Z4976 u78 78) u93 93),Z1210,Z1210⟩,⟨(R u57 Z2086 57),(R Z5758 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2951 121),(R (R Z7448 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4433,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u126 Z1539 126),Z5219,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2259,Z6074,Z2259,Z2259⟩,⟨Z3326,Z7808,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,Z4782,Z884,Z884⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6910,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),Z3784,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,(R Z4921 u78 78),Z1105,Z1105⟩,⟨(R u102 Z1966 102),(R Z5613 u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2826,(R Z7160 u111 111),Z2826,Z2826⟩⟩,⟨⟨Z522,(R (R Z4082 u78 78) u106 106),Z522,Z522⟩,⟨(R u57 Z1242 57),(R Z4996 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2141 46),(R Z5777 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3022 57),(R (R Z7578 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4558 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1597 127),(R Z5275 u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2290 u106 106),(R (R Z6494 u28 28) u92 92),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3433,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z770,Z4596,Z770,Z770⟩,⟨Z1659,(R Z5332 u93 93),Z1659,Z1659⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6719,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,(R Z4814 u93 93),Z935,Z935⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨Z2651,Z6985,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z402 1),Z3835,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),(R Z4944 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z5648,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2866 127),(R (R Z7256 u28 28) u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z559,Z4236,Z559,Z559⟩,⟨Z1322,(R Z5029 u78 78),Z1322,Z1322⟩,⟨Z2219,Z5819,Z2219,Z2219⟩,⟨(R u126 Z3201 126),(R (R Z7690 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z805 u78 78),Z4668,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1706,(R Z5375 u106 106),Z1706,Z1706⟩,⟨Z2498,(R Z6803 u111 111),Z2498,Z2498⟩⟩,⟨⟨(R u7 Z312 7),Z3696,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1008 84),Z4847,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1857,(R (R Z5543 u93 93) u106 106),Z1857,Z1857⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7056,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z453,Z3895,Z453,Z453⟩,⟨(R u71 Z1175 71),(R Z4962 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2064,Z5682,Z2064,Z2064⟩,⟨(R u116 Z2921 116),(R (R Z7358 u28 28) u92 92),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z590,Z4350,Z590,Z590⟩,⟨Z1384,(R Z5049 u78 78),Z1384,Z1384⟩,⟨Z2247,Z5954,Z2247,Z2247⟩,⟨(R u126 Z3301 126),(R (R Z7750 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),(R Z4745 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u106 106),(R Z5428 u93 93),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2538 121),(R Z6860 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3750,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1073 u93 93),Z4876,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1902 102),(R Z5569 u93 93),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2771 u125 125),(R (R Z7118 u28 28) u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4026,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u84 Z1219 84),(R Z4982 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2097 57),(R Z5763 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2956 121),(R (R Z7502 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4458,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1553,Z5244,Z1553,Z1553⟩,⟨Z2264,Z6202,Z2264,Z2264⟩,Z3335⟩⟩,⟨⟨⟨Z141,Z3594,Z141,Z141⟩,⟨(R Z888 u20 20),(R Z4789 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1799,(R Z5466 u106 106),Z1799,Z1799⟩,⟨(R u116 Z2590 116),Z6923,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3801,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1112,(R Z4925 u78 78),Z1112,Z1112⟩,⟨(R (R u102 Z1974 102) u110 110),Z5618,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2832,Z7181,Z2832,Z2832⟩⟩,⟨⟨Z529,(R Z4088 u78 78),Z529,Z529⟩,⟨(R u57 Z1250 57),(R Z5000 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u46 Z2149 46),(R Z5783 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7590 u28 28) u92 92),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4562 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5280,Z1614,Z1614⟩,⟨(R Z2294 u106 106),(R (R Z6538 u28 28) u92 92),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z777,Z4616,Z777,Z777⟩,⟨(R u1 Z1672 1),(R Z5342 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,(R Z6745 u111 111),Z2423,Z2423⟩⟩,⟨⟨Z247,Z3656,Z247,Z247⟩,⟨(R u84 Z944 84),Z4826,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1845,Z5494,Z1845,Z1845⟩,⟨(R u116 Z2695 116),(R (R Z6992 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3854,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R Z4948 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5665 u106 106),Z2030,Z2030⟩,⟨Z2878,(R (R Z7297 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R Z570 u28 28),(R Z4274 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1338 u92 92),(R Z5033 u78 78),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2230,Z5826,Z2230,Z2230⟩,⟨(R u126 Z3208 126),Z7712,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z4712,Z809,Z809⟩,⟨Z1720,(R Z5379 u106 106),Z1720,Z1720⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z6829 u28 28) u92 92),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u7 Z317 7),Z3708,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4862 u106 106),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u116 Z1861 116),(R (R Z5547 u93 93) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2735,Z7070,Z2735,Z2735⟩⟩,⟨⟨Z459,(R Z3974 u78 78),Z459,Z459⟩,⟨Z1196,(R (R Z4967 u78 78) u93 93),Z1196,Z1196⟩,⟨(R u102 Z2070 102),Z5691,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2928,Z7377,Z2928,Z2928⟩⟩,⟨⟨(R Z596 u92 92),Z4362,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1390 u92 92),Z5193,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2251,Z5986,Z2251,Z2251⟩,⟨(R u126 Z3305 126),(R (R Z7759 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R Z4749 u78 78),Z859,Z859⟩,⟨Z1771,Z5435,Z1771,Z1771⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z334,Z3757,Z334,Z334⟩,⟨Z1077,Z4884,Z1077,Z1077⟩,⟨Z1914,Z5590,Z1914,Z1914⟩,⟨(R u126 Z2807 126),(R (R Z7132 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z503,(R Z4060 u78 78),Z503,Z503⟩,⟨Z1223,(R Z4986 u78 78),Z1223,Z1223⟩,⟨Z2105,(R Z5768 u106 106),Z2105,Z2105⟩,⟨(R u121 Z2963 121),(R (R Z7512 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4481,Z657,Z657⟩,⟨Z1558,Z5255,Z1558,Z1558⟩,⟨Z2274,(R (R Z6254 u28 28) u92 92),Z2274,Z2274⟩,Z3351⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3614,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z899,Z4794,Z899,Z899⟩,⟨Z1814,(R Z5470 u106 106),Z1814,Z1814⟩,⟨Z2613,Z6937,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z3809,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,(R Z4930 u78 78),Z1119,Z1119⟩,⟨(R u7 Z1981 7),Z5623,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z7204,Z2848,Z2848⟩⟩,⟨⟨Z541,(R Z4094 u78 78),Z541,Z541⟩,⟨(R u121 Z1271 121),(R (R Z5015 u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5793,Z2189,Z2189⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R (R Z7594 u28 28) u92 92) u111 111),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4568 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u46 Z2302 46),(R (R Z6554 u28 28) u92 92),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3417,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4578 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,Z5314,Z1646,Z1646⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z6614,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩⟩,⟨⟨(R u84 Z186 84),Z3620,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z905 84),(R Z4803 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨(R u116 Z2640 116),Z6955,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨Z1126,(R Z4935 u78 78),Z1126,Z1126⟩,⟨(R u7 Z1992 7),Z5632,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2856 127),Z7241,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z547,(R Z4102 u78 78),Z547,Z547⟩,⟨Z1296,(R Z5021 u78 78),Z1296,Z1296⟩,⟨Z2204,Z5800,Z2204,Z2204⟩,⟨Z3071,Z7639,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z790,Z4630,Z790,Z790⟩,⟨(R u65 Z1694 65),Z5347,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,(R (R Z6769 u28 28) u92 92),Z2461,Z2461⟩⟩,⟨⟨(R u102 Z289 102),Z3668,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z958,Z4834,Z958,Z958⟩,⟨(R u116 Z1850 116),Z5506,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R (R Z6998 u28 28) u92 92) u111 111),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u65 Z431 65),Z3862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R Z4954 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2053 u38 38),(R Z5670 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7322 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z576,(R Z4329 u106 106),Z576,Z576⟩,⟨Z1358,(R Z5039 u78 78),Z1358,Z1358⟩,⟨(R Z2240 u111 111),Z5838,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7741 u28 28) u92 92),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R Z4737 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u38 38),Z5388,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2509 57),(R (R Z6843 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z322 71),Z3722,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z4868,Z1046,Z1046⟩,⟨Z1871,(R Z5559 u93 93),Z1871,Z1871⟩,⟨Z2757,Z7083,Z2757,Z2757⟩⟩,⟨⟨Z469,(R Z4009 u106 106),Z469,Z469⟩,⟨(R Z1205 u20 20),(R (R Z4973 u78 78) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,(R Z5755 u106 106),Z2076,Z2076⟩,⟨(R u57 Z2947 57),(R (R Z7445 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z620,(R Z4412 u93 93),Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5216,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z6010,Z2256,Z2256⟩,⟨Z3321,Z7798,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z4776,Z881,Z881⟩,⟨Z1788,Z5445,Z1788,Z1788⟩,⟨Z2560,Z6905,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z339 7),Z3780,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4892,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R Z5610 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2816 126),Z7147,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z518,(R Z4072 u78 78),Z518,Z518⟩,⟨Z1232,(R Z4993 u78 78),Z1232,Z1232⟩,⟨(R u121 Z2128 121),(R Z5774 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,(R (R Z7526 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u46 Z670 46),(R Z4554 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u127 Z1586 127),(R Z5272 u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2286,(R (R Z6410 u28 28) u92 92),Z2286,Z2286⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3427,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z759,(R Z4584 u106 106),Z759,Z759⟩,⟨(R Z1655 u92 92),Z5321,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6674,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3641,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z4808,Z917,Z917⟩,⟨Z1825,Z5482,Z1825,Z1825⟩,⟨(R u116 Z2646 116),(R (R Z6972 u28 28) u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z396 1),Z3830,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),(R Z4940 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z5640,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2863,(R (R Z7252 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨Z553,(R Z4116 u78 78),Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5025 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,Z5814,Z2212,Z2212⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7647 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3489,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z802,Z4654,Z802,Z802⟩,⟨(R u65 Z1701 65),Z5361,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2469 46),(R (R Z6796 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u7 Z305 7),Z3691,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4840,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1854 116),(R Z5524 u93 93),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7043 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z446,Z3868,Z446,Z446⟩,⟨(R u71 Z1171 71),(R Z4959 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z2058 102),Z5677,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z2916 116),(R (R Z7355 u28 28) u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z583,Z4338,Z583,Z583⟩,⟨(R Z1365 u28 28),(R Z5044 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2244,Z5850,Z2244,Z2244⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7747 u28 28) u92 92),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4742 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1750 102),Z5410,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u57 Z2524 57),Z6856,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3729,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1062,Z4872,Z1062,Z1062⟩,⟨(R u102 Z1898 102),(R Z5566 u93 93),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2767 u125 125),(R (R Z7097 u28 28) u92 92),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4014,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1213 84),(R (R Z4977 u78 78) u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2089 57),(R Z5759 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2952 121),(R (R Z7449 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4434,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u126 Z1541 126),(R (R Z5225 u93 93) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2260,(R (R Z6130 u28 28) u92 92),Z2260,Z2260⟩,⟨Z3327,Z7823,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u20 20),Z4784,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1792,Z5451,Z1792,Z1792⟩,⟨(R (R Z2584 u52 52) u58 58),Z6918,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z3786,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1107,(R Z4922 u78 78),Z1107,Z1107⟩,⟨(R u102 Z1969 102),(R Z5614 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2828,(R Z7164 u111 111),Z2828,Z2828⟩⟩,⟨⟨Z523,(R (R Z4083 u78 78) u106 106),Z523,Z523⟩,⟨(R u57 Z1244 57),(R Z4997 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2143 46),(R Z5779 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4559 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1598 127),Z5277,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2291 u106 106),Z6506,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z771,Z4602,Z771,Z771⟩,⟨(R u1 Z1663 1),(R Z5333 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6720,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z4816 u93 93) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1833,Z5489,Z1833,Z1833⟩,⟨Z2655,Z6987,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z415 65),Z3839,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1141 7),(R Z4945 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z2868 127),Z7265,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z561,Z4240,Z561,Z561⟩,⟨Z1331,(R Z5030 u78 78),Z1331,Z1331⟩,⟨Z2223,Z5820,Z2223,Z2223⟩,⟨(R u126 Z3203 126),(R (R Z7692 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z806 u78 78),Z4683,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1712,(R Z5376 u106 106),Z1712,Z1712⟩,⟨Z2499,(R (R Z6808 u28 28) u92 92),Z2499,Z2499⟩⟩,⟨⟨(R u7 Z314 7),Z3699,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4859 u106 106),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1858 116),(R (R Z5544 u93 93) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z7058 u28 28) u92 92),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z455,Z3915,Z455,Z455⟩,⟨Z1182,(R Z4963 u78 78),Z1182,Z1182⟩,⟨(R u102 Z2067 102),Z5685,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u116 Z2922 116),(R (R (R Z7359 u28 28) u92 92) u111 111),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R Z593 u92 92),Z4358,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1386,(R Z5051 u78 78),Z1386,Z1386⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨(R u126 Z3302 126),(R (R (R Z7751 u28 28) u92 92) u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),(R Z4746 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z5431,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z6864,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3752,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1074 u93 93),Z4877,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1903 102),(R Z5582 u93 93),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2800 126),(R (R Z7129 u28 28) u92 92),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z493,Z4042,Z493,Z493⟩,⟨(R u84 Z1220 84),(R Z4983 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2099 57),(R Z5764 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2957 121),Z7507,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z653,Z4460,Z653,Z653⟩,⟨Z1554,(R Z5248 u106 106),Z1554,Z1554⟩,⟨Z2267,Z6206,Z2267,Z2267⟩,Z3337⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3596,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z890 u20 20),Z4790,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1805,(R Z5467 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2598 116),Z6934,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3803,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,(R (R Z4927 u78 78) u106 106),Z1114,Z1114⟩,⟨(R (R u102 Z1975 102) u110 110),Z5619,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2837,Z7187,Z2837,Z2837⟩⟩,⟨⟨Z535,(R Z4090 u78 78),Z535,Z535⟩,⟨(R u57 Z1251 57),(R (R Z5012 u78 78) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R Z5784 u106 106),Z2151,Z2151⟩,⟨(R u121 Z3047 121),(R (R Z7591 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4563 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5283,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2295,(R (R Z6542 u28 28) u92 92),Z2295,Z2295⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z4622,Z779,Z779⟩,⟨(R u1 Z1674 1),Z5343,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2425 u63 63),Z6750,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z268,Z3661,Z268,Z268⟩,⟨(R u84 Z945 84),(R Z4828 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1846,Z5495,Z1846,Z1846⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6993 u28 28) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3858,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R Z4949 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2036,(R Z5666 u106 106),Z2036,Z2036⟩,⟨Z2888,Z7298,Z2888,Z2888⟩⟩,⟨⟨(R Z571 u28 28),(R Z4276 u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1339,(R Z5034 u78 78),Z1339,Z1339⟩,⟨(R Z2236 u111 111),Z5830,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7714,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u78 78),Z4716,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1726,(R Z5380 u106 106),Z1726,Z1726⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R Z6839 u28 28) u92 92),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩⟩,⟨⟨(R u71 Z318 71),Z3712,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1023,(R Z4863 u106 106),Z1023,Z1023⟩,⟨Z1862,(R (R Z5548 u93 93) u106 106),Z1862,Z1862⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7072 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z461,(R Z3976 u78 78),Z461,Z461⟩,⟨Z1197,(R (R (R Z4969 u78 78) u93 93) u106 106),Z1197,Z1197⟩,⟨(R u102 Z2071 102),Z5699,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2939 57),Z7379,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4372 u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1391 u92 92),(R Z5198 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2252,(R (R Z5990 u28 28) u92 92),Z2252,Z2252⟩,⟨(R u126 Z3306 126),(R (R (R Z7760 u28 28) u92 92) u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z4768,Z864,Z864⟩,⟨Z1773,Z5437,Z1773,Z1773⟩,⟨(R u121 Z2548 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3763,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z4885,Z1079,Z1079⟩,⟨Z1923,Z5595,Z1923,Z1923⟩,⟨(R u126 Z2809 126),(R (R Z7133 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z512,(R Z4061 u78 78),Z512,Z512⟩,⟨(R u84 Z1225 84),(R Z4987 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2121 121),(R Z5769 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7515,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u46 Z659 46),Z4485,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1559,(R Z5268 u106 106),Z1559,Z1559⟩,⟨Z2275,Z6266,Z2275,Z2275⟩,Z3352⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3615,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z901 84),Z4795,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1815,(R Z5471 u106 106),Z1815,Z1815⟩,⟨Z2632,Z6947,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z367 71),Z3818,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1121,(R Z4931 u78 78),Z1121,Z1121⟩,⟨(R u7 Z1984 7),Z5625,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2849 u63 63),(R (R Z7217 u28 28) u92 92),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z543,(R Z4096 u78 78),Z543,Z543⟩,⟨(R u121 Z1276 121),(R (R Z5016 u78 78) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,Z5796,Z2194,Z2194⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7596 u28 28) u92 92),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4570 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1634,Z5289,Z1634,Z1634⟩,⟨(R u46 Z2304 46),(R (R (R Z6558 u28 28) u92 92) u111 111),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36262 ok36262)
