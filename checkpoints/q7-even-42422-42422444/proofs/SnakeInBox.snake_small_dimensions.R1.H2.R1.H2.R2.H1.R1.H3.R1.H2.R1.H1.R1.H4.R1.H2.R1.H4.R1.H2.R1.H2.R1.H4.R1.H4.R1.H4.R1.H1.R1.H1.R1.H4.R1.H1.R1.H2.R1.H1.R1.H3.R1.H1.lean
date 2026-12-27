import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s23100 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1917034) (lf 155653) (lf 155653)) (lf 11611234467) (lf 6376071191) (lf 8523800631)) (node (node (lf 1187981) (lf 9150539929242110165056) (lf 1187981) (lf 1187981)) (lf 8855301943827497320592) (lf 9371954918371161129118) (lf 3195163)) (node (node (lf 14563877013) (lf 134706147819630) (lf 14563877013) (lf 14563877013)) (lf 140200686117047) (lf 135805726941351) (lf 3506533)) (node (node (lf 2617548835) (lf 6494019608349008805910) (lf 2617548835) (lf 2617548835)) (lf 5436383245) (lf 132507192090831) (lf 1277980))) (node (node (node (lf 4630585349) (lf 131956025983066) (lf 4630585349) (lf 4630585349)) (lf 97318390292645) (lf 123709622493337) (lf 1121531563521933528)) (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 135802505339063) (lf 15101305041) (lf 3178801)) (node (node (lf 1946329101) (lf 7969876220142187741192) (lf 1946329101) (lf 1946329101)) (lf 12953526449) (lf 132506789404901) (lf 3457393)) (node (node (lf 15369347237) (lf 972878685991010346) (lf 15369347237) (lf 15369347237)) (lf 14027448523) (lf 8855513644349823500462) (lf 139648446742556))) (node (node (node (lf 145136608681988) (lf 136355146301546) (lf 145136608681988) (lf 145136608681988)) (lf 7449600047) (lf 121510733373595) (lf 140203773386943)) (node (node (lf 954846693886673028) (lf 136355548954736) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115288719513) (lf 1876069) (lf 3342667)) (node (node (lf 1302679) (lf 7969660049559096819724) (lf 1302679) (lf 1302679)) (lf 1613893) (lf 1630363545429098538) (lf 3383707)) (node (node (lf 1035927981531652258) (lf 999913478834339920) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 131956429430990) (lf 132507191877809) (lf 119858310889516))) (node (node (node (lf 647199) (lf 8265096208204882935862) (lf 647199) (lf 647199)) (lf 11216124835161333661712) (lf 6510338139) (lf 3227913)) (node (node (lf 100066162565266) (lf 9372026979807314968678) (lf 100066162565266) (lf 100066162565266)) (lf 11946770586) (lf 9003074085041038983332) (lf 3424599)) (node (node (lf 12953297049) (lf 882806691967041556) (lf 12953297049) (lf 12953297049)) (lf 15436726471) (lf 15906726061) (lf 139648178307096)) (node (lf 15637717129) (lf 981901281160872082) (lf 2023635) (lf 139650191573046)))) (node (node (node (node (lf 548883) (lf 119860995244116) (lf 548883) (lf 548883)) (lf 1053937981860438178) (lf 12618104422856315682838) (lf 16712130791)) (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (lf 12282388643) (lf 53332690018385) (lf 3326235)) (node (node (lf 7969822186296669536392) (lf 1103512765085892696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292319) (lf 9076870068535266394278) (lf 3359083)) (node (node (lf 11476967587) (lf 999900282413105174) (lf 11476967587) (lf 11476967587)) (lf 182524299477004) (lf 132507192058031) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 1062944631225090188) (lf 123159866671256) (lf 1121530463204868280)) (node (node (lf 14161240211) (lf 139653010145376) (lf 14161240211) (lf 14161240211)) (lf 105015642841255) (lf 6913040483) (lf 3326257)) (node (node (lf 121506572230797) (lf 5534689831825006821388) (lf 121506572230797) (lf 121506572230797)) (lf 5033746499) (lf 16175145191) (lf 3424627)) (node (node (lf 56628540203047) (lf 7969930285327948841008) (lf 56628540203047) (lf 56628540203047)) (lf 13893198023) (lf 1974385) (lf 116559775957036))) (node (node (node (lf 10268844169) (lf 139654620758136) (lf 10268844169) (lf 10268844169)) (lf 16040468655) (lf 999920078253867162) (lf 140203706269886)) (node (node (lf 30238650343447) (lf 8486511196778003169364) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297241) (lf 1603336999258325028) (lf 3457357)) (node (node (lf 12819095707) (lf 6051207673089068548108) (lf 12819095707) (lf 12819095707)) (lf 125908377182403) (lf 131407546245291) (lf 3506559)) (node (node (lf 15637733541) (lf 1071975470918910040) (lf 15637733541) (lf 15637733541)) (lf 131956429430928) (lf 1085498367650955440) (lf 136350985551916))) (node (node (node (lf 1433745) (lf 9371954895824997842998) (lf 1433745) (lf 1433745)) (lf 16174686383) (lf 69825498701855) (lf 3162383)) (node (node (lf 48929945346057) (lf 1103463281961631756) (lf 48929945346057) (lf 48929945346057)) (lf 368669) (lf 57731273252903) (lf 3473755)) (node (node (lf 15101075613) (lf 7674728321559367811092) (lf 15101075613) (lf 15101075613)) (lf 12175328519692063694914) (lf 1080994218402152620) (lf 126454038577176)) (node (lf 15637880969) (lf 1531272257522515988) (lf 1728691) (lf 123158187999296)))) (node (node (node (node (lf 1335429) (lf 128657088397396) (lf 1335429) (lf 1335429)) (lf 26941055131661) (lf 5973385241) (lf 16577781943)) (node (node (lf 1204243) (lf 139652204838996) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 193520556769360) (lf 3227943)) (node (node (lf 10671595675) (lf 6493884492663606050824) (lf 10671595675) (lf 10671595675)) (lf 140200551833775) (lf 9076870067985174806694) (lf 3506539)) (node (node (lf 15235113123) (lf 7674755344256643710998) (lf 15235113123) (lf 15235113123)) (lf 6376005711) (lf 131407411994831) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 1117015867454554264) (lf 2089087)) (node (node (lf 10182728842672787832836) (lf 139653278580836) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 135801968320663) (lf 15772459235) (lf 3326271)) (node (node (lf 1302559) (lf 6272559594774731063308) (lf 1302559) (lf 1302559)) (lf 14161584323) (lf 16712016101) (lf 3424633)) (node (node (lf 1324114369164197927) (lf 936856486981271620) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 16040714439) (lf 62129454063665) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 12819226791) (lf 15101305051) (lf 3260675)) (node (node (lf 10256632915856673923090) (lf 9150593986731289870426) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 16711622809) (lf 130307766132933) (lf 3342673)) (node (node (lf 14966841503) (lf 882806691430170636) (lf 14966841503) (lf 14966841503)) (lf 125357547602052) (lf 131407411765419) (lf 1245208)) (node (node (lf 12416508041) (lf 7969930296323065118788) (lf 12416508041) (lf 12416508041)) (lf 5704933443) (lf 811091) (lf 116560447045686))) (node (node (node (lf 1695919) (lf 119859653066816) (lf 1695919) (lf 1695919)) (lf 16174686381) (lf 140202833862875) (lf 3293455)) (node (node (lf 10268893333) (lf 1103489670777962516) (lf 10268893333) (lf 10268893333)) (lf 69823350956063) (lf 128108608643239) (lf 3440993)) (node (node (lf 15101075601) (lf 8560199058696801173524) (lf 15101075601) (lf 15101075601)) (lf 119860593516738) (lf 69826572574823) (lf 8855392002071987912728)) (node (lf 1044936279761125512) (lf 121510599237829) (lf 2007253) (lf 131954281152576)))) (node (node (node (node (lf 1597603) (lf 123159932829786) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 66526963769429) (lf 206716307161176)) (node (node (lf 10134659219) (lf 128657491050586) (lf 10134659219) (lf 10134659219)) (lf 101717107957927) (lf 123710025179345) (lf 3162411)) (node (node (lf 14698143899) (lf 6493992579054663139336) (lf 14698143899) (lf 14698143899)) (lf 4362592305) (lf 66528037642343) (lf 3309935)) (node (node (lf 11611185315) (lf 972878684917268506) (lf 11611185315) (lf 11611185315)) (lf 7449731147) (lf 140203773452495) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 4228243499) (lf 1558297154224275482) (lf 1720444884563509310)) (node (node (lf 117108257235077) (lf 139653412798566) (lf 117108257235077) (lf 117108257235077)) (lf 9076626847213796245654) (lf 15504007363) (lf 3227975)) (node (node (lf 4228112407) (lf 7231790286609372577804) (lf 4228112407) (lf 4228112407)) (lf 15235342531) (lf 61030076801099) (lf 3187075)) (node (node (lf 12282355879) (lf 1044943977549987910) (lf 12282355879) (lf 12282355879)) (lf 7584096337) (lf 132507192107241) (lf 139649520484396))) (node (node (node (lf 94568470151309) (lf 131953610063926) (lf 94568470151309) (lf 94568470151309)) (lf 62126769446957) (lf 15101304989) (lf 3514795)) (node (node (lf 819742003801809042) (lf 9372063005305799114848) (lf 819742003801809042) (lf 819742003801809042)) (lf 12819194011) (lf 9003074085041039229124) (lf 3473749)) (node (node (lf 12953313433) (lf 828744804740546580) (lf 12953313433) (lf 12953313433)) (lf 127007486173379) (lf 1062978719843958954) (lf 126454038577176)) (node (node (lf 11879620745) (lf 8560289168072744091736) (lf 11879620745) (lf 11879620745)) (lf 14295916739) (lf 2007267) (lf 126456051843126))) (node (node (node (lf 3288473609) (lf 128655746220096) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 140202699612319) (lf 3277079)) (node (node (lf 101715094462601) (lf 134702926594110) (lf 101715094462601) (lf 101715094462601)) (lf 12953575599) (lf 131407143526599) (lf 3375461)) (node (node (lf 1008911880251736208) (lf 6272631657866327261206) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 1053962173398212802) (lf 110621361578709332567638062) (lf 8855446045267516456984)) (node (lf 1342097980676988962) (lf 9002984002601856041108) (lf 991351) (lf 1785946))))) (node (node (node (node (node (lf 286725) (lf 1966192) (lf 286725) (lf 286725)) (lf 15772000427) (lf 5973270551) (lf 974951)) (node (node (lf 11879456909) (lf 9150593972437638709312) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 1144037465621381278) (lf 3244315)) (node (node (lf 12416393353) (lf 1103500669249847366) (lf 12416393353) (lf 12416393353)) (lf 140200686117039) (lf 131407143297191) (lf 3457383)) (node (node (lf 2885984291) (lf 7674638250666331865110) (lf 2885984291) (lf 2885984291)) (lf 182524299526212) (lf 132507192090799) (lf 116558702215196))) (node (node (node (lf 2483200005) (lf 136354072559706) (lf 2483200005) (lf 2483200005)) (lf 792728653582860428) (lf 136903762026649) (lf 1121531563521933496)) (node (node (lf 12013723795) (lf 128657893703776) (lf 12013723795) (lf 12013723795)) (lf 101717107859607) (lf 15101272273) (lf 3211569)) (node (node (lf 10537361557) (lf 7969903241739952013320) (lf 10537361557) (lf 10537361557)) (lf 106115624272048) (lf 136904835916005) (lf 3482023)) (node (node (lf 15369281669) (lf 972878686393663536) (lf 15369281669) (lf 15369281669)) (lf 14027448519) (lf 9372026984762365821102) (lf 100067101294636))) (node (node (node (lf 145137145552900) (lf 139653681234026) (lf 145137145552900) (lf 145137145552900)) (lf 11879702699) (lf 122610245066907) (lf 140204243271902)) (node (node (lf 954848892909928580) (lf 139654083887216) (lf 954848892909928580) (lf 954848892909928580)) (lf 136902151184567) (lf 57731139018789) (lf 3375437)) (node (node (lf 1564831) (lf 8191020978444014092300) (lf 1564831) (lf 1564831)) (lf 55531042021443) (lf 1630361895557480490) (lf 3408255)) (node (node (lf 11879637157) (lf 1071971072872398928) (lf 11879637157) (lf 11879637157)) (lf 123159329751184) (lf 1085498367919587536) (lf 123156845821996))) (node (node (node (lf 647215) (lf 8486457137089800208438) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 69825498701915) (lf 3260681)) (node (node (lf 1253401) (lf 9372063008604333998182) (lf 1253401) (lf 1253401)) (lf 104465551409306) (lf 1892455) (lf 3359067)) (node (node (lf 15100780697) (lf 936849887495585812) (lf 15100780697) (lf 15100780697)) (lf 126457663250626) (lf 16175177957) (lf 116558433779736)) (node (lf 12416589961) (lf 1744981) (lf 2023603) (lf 1572928)))) (node (node (node (node (lf 548899) (lf 123159530176596) (lf 548899) (lf 548899)) (lf 1417261) (lf 1777753) (lf 16712130743)) (node (node (lf 1450129) (lf 128657088397396) (lf 1450129) (lf 1450129)) (lf 12282388627) (lf 1585320401457315920) (lf 3195173)) (node (node (lf 1269787) (lf 5460866824533992112136) (lf 1269787) (lf 1269787)) (lf 17114325175) (lf 8781695141208057757862) (lf 3391851)) (node (node (lf 12013838499) (lf 1071957876451164182) (lf 12013838499) (lf 12013838499)) (lf 1695823) (lf 140203907735759) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 128657893703776) (lf 11074084997) (lf 11074084997)) (lf 1062946280693858444) (lf 1117015867454554264) (lf 2007277)) (node (node (lf 7748434236364146507923) (lf 126459138850916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 7181475939) (lf 3359031)) (node (node (lf 14832345229) (lf 5682263784414951669772) (lf 14832345229) (lf 14832345229)) (lf 6644359235) (lf 16712016103) (lf 3252619)) (node (node (lf 1324087980348203042) (lf 972881985465417790) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14966972619) (lf 62129856913489) (lf 119858310889516))) (node (node (node (lf 83572548509828) (lf 105565330604086) (lf 83572548509828) (lf 83572548509828)) (lf 11745452199) (lf 999920078253801626) (lf 3187075)) (node (node (lf 2080579607) (lf 8855446078252865290324) (lf 2080579607) (lf 2080579607)) (lf 12953526425) (lf 1603338648727093284) (lf 3490125)) (node (node (lf 14966579355) (lf 6272568601973985820684) (lf 14966579355) (lf 14966579355)) (lf 125908377182341) (lf 130307900137643) (lf 85772107743256)) (node (node (lf 12416589991) (lf 1044957171689521246) (lf 12416589991) (lf 12416589991)) (lf 1728595) (lf 1085497268139327664) (lf 139649520484396))) (node (node (node (lf 1695889) (lf 9371981917422762115126) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 6376087631) (lf 3211535)) (node (node (lf 48929945329673) (lf 1103473178103300116) (lf 48929945329673) (lf 48929945329673)) (lf 1564735) (lf 61029808136231) (lf 3490139)) (node (node (lf 12953264273) (lf 7969876226739257507860) (lf 12953264273) (lf 12953264273)) (lf 120410416439491) (lf 1957999) (lf 136349643374616)) (node (lf 828759099600830600) (lf 1531270608053633044) (lf 1108019663920054450) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 131955623329876) (lf 1597573) (lf 1597573)) (lf 3020251173) (lf 8120967257) (lf 2039929)) (node (node (lf 1543675923) (lf 123159932829786) (lf 1543675923) (lf 1543675923)) (lf 34638307680295) (lf 123710025212121) (lf 3260711)) (node (node (lf 10537361555) (lf 828743704423596040) (lf 10537361555) (lf 10537361555)) (lf 140200551833759) (lf 1908841) (lf 3162479)) (node (node (lf 8338730055520019054755) (lf 8191264178321450680342) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449747535) (lf 131407411994799) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 128658162139236) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 1794139) (lf 69826438225983)) (node (node (lf 117108257235091) (lf 128658296356966) (lf 117108257235091) (lf 117108257235091)) (lf 7010591510958326464662) (lf 15369789635) (lf 3350935)) (node (node (lf 2080595991) (lf 6493920523659648335884) (lf 2080595991) (lf 2080595991)) (lf 15235326147) (lf 16712081641) (lf 3449251)) (node (node (lf 10847144912193109418018) (lf 972885284000301124) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 16040845519) (lf 1657386792662138960) (lf 128654404042796))) (node (node (node (lf 774704907479523460) (lf 125356540198966) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040452263) (lf 14832853205) (lf 3293443)) (node (node (lf 100615582834835) (lf 9371981937213971415130) (lf 100615582834835) (lf 100615582834835)) (lf 1116998273120780440) (lf 130307766132901) (lf 3375445)) (node (node (lf 10671595673) (lf 909828289194442764) (lf 10671595673) (lf 10671595673)) (lf 125358554259588) (lf 129207851638955) (lf 116558433779736)) (node (node (lf 15637880999) (lf 8560262136579375169606) (lf 15637880999) (lf 15637880999)) (lf 5704933395) (lf 679987) (lf 119858981978166))) (node (node (node (lf 113261375897744) (lf 123158187999296) (lf 113261375897744) (lf 113261375897744)) (lf 106114751766673) (lf 140202833862863) (lf 3326223)) (node (node (lf 10268893321) (lf 1103500665894404116) (lf 10268893321) (lf 10268893321)) (lf 11732417495893667069982) (lf 131407277777063) (lf 3473761)) (node (node (lf 864778000343957648) (lf 7969930269934786052116) (lf 864778000343957648) (lf 864778000343957648)) (lf 128656686538946) (lf 69826438324327) (lf 9150539907251877609496)) (node (lf 1044936280432230536) (lf 119311307415701) (lf 2023543) (lf 136352327729216)))) (node (node (node (node (lf 106663500726404) (lf 125358956118106) (lf 106663500726404) (lf 106663500726404)) (lf 26941055082509) (lf 66526426865689) (lf 206716307046488)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 101717107957911) (lf 15101321433) (lf 3195179)) (node (node (lf 14698111123) (lf 6494019600652427411464) (lf 14698111123) (lf 14698111123)) (lf 106115691389105) (lf 66528037642341) (lf 3342703)) (node (node (lf 15369281699) (lf 8191237164420267802660) (lf 15369281699) (lf 15369281699)) (lf 6375989319) (lf 140203773452463) (lf 128653330300956))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 1558295504352788506) (lf 1720444884026638398)) (node (node (lf 117108525670533) (lf 131957099724906) (lf 117108525670533) (lf 117108525670533)) (lf 9076653869361651826838) (lf 15504007331) (lf 3293511)) (node (node (lf 6375596055) (lf 7305577262904345001996) (lf 6375596055) (lf 6375596055)) (lf 14161633475) (lf 61030076604459) (lf 3219847)) (node (node (lf 15503581351) (lf 936859785516154954) (lf 15503581351) (lf 15503581351)) (lf 12396716473473078771728) (lf 132507192107185) (lf 100067101294636))) (node (node (node (lf 94568470126724) (lf 136351656640566) (lf 94568470126724) (lf 94568470126724)) (lf 11215908654132681342992) (lf 14832803997) (lf 3383707)) (node (node (lf 86871620378770) (lf 9371981942711529554020) (lf 86871620378770) (lf 86871620378770)) (lf 12752142506) (lf 9003074085041039229092) (lf 3490133)) (node (node (lf 15100797081) (lf 6272631656766815633428) (lf 15100797081) (lf 15100797081)) (lf 13826056386) (lf 1071985919098699946) (lf 128653061865496)) (node (lf 15637815461) (lf 14295916691) (lf 2007251) (lf 128655075131446))) (node (node (node (lf 5435957257) (lf 131954281152576) (lf 5435957257) (lf 5435957257)) (lf 16174817457) (lf 1144037465621479630) (lf 3293463)) (node (node (lf 119309428007063) (lf 134704134553680) (lf 119309428007063) (lf 119309428007063)) (lf 12953575583) (lf 131407143526567) (lf 3391845)) (node (node (lf 1008911880251703440) (lf 6493992586751244533782) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 5436432453) (lf 110621361578709332299202606) (lf 94568469331996)) (node (lf 10994736874783114616866) (lf 9003002017000365523092) (lf 8121147447) (lf 1835104))))) (node (node (node (node (node (lf 548869) (lf 2031736) (lf 548869) (lf 548869)) (lf 15772016811) (lf 6375923735) (lf 974903)) (node (node (lf 14026940557) (lf 123159530176596) (lf 14026940557) (lf 14026940557)) (lf 3691405347) (lf 1144036915530023070) (lf 3277083)) (node (node (lf 14563877001) (lf 1103503967784779846) (lf 14563877001) (lf 14563877001)) (lf 140200686117023) (lf 135805189808295) (lf 3309929)) (node (node (lf 2886000675) (lf 891813891356016662) (lf 2886000675) (lf 2886000675)) (lf 182524299526156) (lf 140203907735783) (lf 119857237147676))) (node (node (node (lf 4630814725) (lf 139652607492186) (lf 4630814725) (lf 4630814725)) (lf 1062946280693907620) (lf 136904298930329) (lf 1121531563521802424)) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (lf 135802102669479) (lf 1013431976714764496) (lf 3244337)) (node (node (lf 10537361549) (lf 7969930263337716285448) (lf 10537361549) (lf 10537361549)) (lf 1597507) (lf 15638257893) (lf 3506545)) (node (node (lf 1026915284114751620) (lf 7969876242132420296752) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966989007) (lf 9372026984762097385646) (lf 105564659515436))) (node (node (node (lf 145137145610249) (lf 136355548954736) (lf 145137145610249) (lf 145137145610249)) (lf 11879702695) (lf 122610245001371) (lf 140204243271870)) (node (node (lf 954848893111279748) (lf 8486484175180238897236) (lf 954848893111279748) (lf 954848893111279748)) (lf 12416639129) (lf 1603338648727339076) (lf 3391821)) (node (node (lf 1826975) (lf 8559955859918876213260) (lf 1826975) (lf 1826975)) (lf 6778691653) (lf 13355938164155175485482) (lf 3441023)) (node (node (lf 12416508069) (lf 999917876880851032) (lf 12416508069) (lf 12416508069)) (lf 131955422773392) (lf 1085498367919587504) (lf 125355869110316))) (node (node (node (lf 1216014783430770704) (lf 9371900852629469298742) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 132503030849709) (lf 8523620447) (lf 3293449)) (node (node (lf 13745439023113) (lf 9372063014101892137072) (lf 13745439023113) (lf 13745439023113)) (lf 532525) (lf 61029942616135) (lf 3391835)) (node (node (lf 12953297041) (lf 972878684514615316) (lf 12953297041) (lf 12953297041)) (lf 1663051) (lf 16175177901) (lf 123155503644696)) (node (lf 15637881009) (lf 46734814781461) (lf 1859795) (lf 116561118134336)))) (node (node (node (node (lf 1161964990027153412) (lf 125358553464916) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 26941055131685) (lf 6510288981) (lf 17114783975)) (node (node (lf 1712273) (lf 131955623329876) (lf 1712273) (lf 1712273)) (lf 1466531) (lf 193520556818520) (lf 3162407)) (node (node (lf 1270031589472165906) (lf 6051162634893771505672) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 17114325167) (lf 9076843046387410583718) (lf 3441003)) (node (node (lf 11476983971) (lf 7969849206241004863510) (lf 11476983971) (lf 11476983971)) (lf 5436465227) (lf 140203907735727) (lf 128653330300956))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 136354006204568) (lf 1941725)) (node (node (lf 1220629) (lf 131956697071716) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 7181492323) (lf 3244351)) (node (node (lf 121506572181645) (lf 6051198665889813790732) (lf 121506572181645) (lf 121506572181645)) (lf 13356277955) (lf 136905372803301) (lf 3375481)) (node (node (lf 1324114368627269666) (lf 999903583229689918) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 16040714443) (lf 62129856913457) (lf 123156845821996))) (node (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (lf 12819226795) (lf 990912328639266970) (lf 3227907)) (node (node (lf 3691192343) (lf 9150593983432754987092) (lf 3691192343) (lf 3691192343)) (lf 16711688377) (lf 130307497681093) (lf 3178833)) (node (node (lf 12819095703) (lf 6493929530858903093260) (lf 12819095703) (lf 12819095703)) (lf 125358554259650) (lf 131407411962059) (lf 94568200896536)) (node (node (lf 11879637129) (lf 1071978769453793374) (lf 11879637129) (lf 11879637129)) (lf 696403) (lf 974947) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 9371999931821271629878) (lf 1433759) (lf 1433759)) (lf 12953460909) (lf 8523604059) (lf 3244303)) (node (node (lf 10330573011789929414664) (lf 1103478675661520916) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35738356211759) (lf 108203214782563847118798886) (lf 3318163)) (node (node (lf 15100747921) (lf 7674755343157132083220) (lf 15100747921) (lf 15100747921)) (lf 129207314800843) (lf 62129856929895) (lf 8412670144302153367576)) (node (lf 1044936280432230564) (lf 1531272257522401300) (lf 2040053) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 24741897609229) (lf 6510288921) (lf 1693419988264484952)) (node (node (lf 1812111379) (lf 125358956118106) (lf 1812111379) (lf 1812111379)) (lf 34638307581975) (lf 123710025212113) (lf 3309863)) (node (node (lf 120407060603027) (lf 828744803935240200) (lf 120407060603027) (lf 120407060603027)) (lf 9371810785588483047582) (lf 62129454243941) (lf 3244399)) (node (node (lf 1351717) (lf 8781587010278994346006) (lf 1351717) (lf 1351717)) (lf 5302214727) (lf 140203773485263) (lf 123155772080156))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 52232909840411) (lf 1720444884563640414)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 9076653869361651925158) (lf 15369789603) (lf 3162439)) (node (node (lf 4228112411) (lf 828743704692031500) (lf 4228112411) (lf 4228112411)) (lf 13624729795) (lf 1117024664621465828) (lf 3473785)) (node (node (lf 12282290339) (lf 972886383511928902) (lf 12282290339) (lf 12282290339)) (lf 8781650092566125297862) (lf 1657386792662138928) (lf 131952938975276))) (node (node (node (lf 85771571798148) (lf 126456051843126) (lf 85771571798148) (lf 85771571798148)) (lf 16040583343) (lf 14832853149) (lf 3318163)) (node (node (lf 100615985504407) (lf 9372063002007264231514) (lf 100615985504407) (lf 100615985504407)) (lf 12819259563) (lf 128108474179749) (lf 3391829)) (node (node (lf 12953313437) (lf 936849886958714892) (lf 12953313437) (lf 12953313437)) (lf 1630279) (lf 1071986469458690250) (lf 123155503644696)) (node (node (lf 15637733513) (lf 8191327260602071187536) (lf 15637733513) (lf 15637733513)) (lf 745555) (lf 1666396739890462770) (lf 123157516910646))) (node (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 140202833862815) (lf 3277077)) (node (node (lf 12416393367) (lf 1103490770423824406) (lf 12416393367) (lf 12416393367)) (lf 11732696719070564040734) (lf 135805324288199) (lf 3490145)) (node (node (lf 1008893188419813520) (lf 8560226080294565445652) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 128657491869899) (lf 110621361578709332567834670) (lf 8412724187497681911832)) (node (lf 1044936280432214152) (lf 9003002018649834406084) (lf 8523817079) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 126458467762266) (lf 1089541) (lf 1089541)) (lf 3288702989) (lf 66526963769369) (lf 136905775325369)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 105015777091751) (lf 15101321425) (lf 3244331)) (node (node (lf 981871590655615122) (lf 972878683709308936) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953575609) (lf 1621357445551800420) (lf 3375473)) (node (node (lf 125905692565667) (lf 999900283486847014) (lf 125905692565667) (lf 125905692565667)) (lf 7449731143) (lf 9372026984762366017742) (lf 131951865233436))) (node (node (node (lf 1188963496839159812) (lf 139653412798566) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 4228243495) (lf 122610379350219) (lf 140204310388927)) (node (node (lf 702645114753925252) (lf 136355146301546) (lf 702645114753925252) (lf 702645114753925252)) (lf 9076653868811560468630) (lf 15772442819) (lf 3342663)) (node (node (lf 6375858207) (lf 7453151215494289850380) (lf 6375858207) (lf 6375858207)) (lf 15235375299) (lf 58830516477995) (lf 3416479)) (node (node (lf 15503646887) (lf 972888582535184458) (lf 15503646887) (lf 15503646887)) (lf 132506252353743) (lf 132507192074449) (lf 105564659515436))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 11216124826914795126800) (lf 1008927827197329564) (lf 3178761)) (node (node (lf 100065759912082) (lf 9372026978707803340900) (lf 100065759912082) (lf 100065759912082)) (lf 12752142490) (lf 9003056068993060733092) (lf 3359063)) (node (node (lf 15101075615) (lf 6493992585651732906004) (lf 15101075615) (lf 15101075615)) (lf 126457663250626) (lf 16175177963) (lf 131951596797976)) (node (lf 12416491657) (lf 14698569923) (lf 2007219) (lf 131953610063926))) (node (node (node (lf 5436219409) (lf 136352327729216) (lf 5436219409) (lf 5436219409)) (lf 16174686353) (lf 1008928926708908190) (lf 3424537)) (node (node (lf 10268876937) (lf 134705074077790) (lf 10268876937) (lf 10268876937)) (lf 17114341567) (lf 127008828350631) (lf 3424613)) (node (node (lf 1008911880117485712) (lf 7674593214670058078230) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 5436432397) (lf 132507192090855) (lf 100066027552796)) (node (lf 1342130966160039970) (lf 9003002018649834291348) (lf 8523800679) (lf 1867876))))) (node (node (node (node (node (lf 286739) (lf 2080894) (lf 286739) (lf 286739)) (lf 15771984035) (lf 12618104422856315781142) (lf 17114800375)) (node (node (lf 1187977) (lf 125358553464916) (lf 1187977) (lf 1187977)) (lf 1499315) (lf 1843297) (lf 3293467)) (node (node (lf 14564139161) (lf 1103509466550960216) (lf 14564139161) (lf 14564139161)) (lf 12819292335) (lf 9076870068535266394310) (lf 3342697)) (node (node (lf 11208532131) (lf 972878684648833046) (lf 11208532131) (lf 11208532131)) (lf 182523896823820) (lf 132507192058063) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 125359358771296) (lf 9463472261) (lf 9463472261)) (lf 1062946280693907596) (lf 136354476007636) (lf 9187586568371679461560)) (node (node (lf 12013756563) (lf 136354475212896) (lf 12013756563) (lf 12013756563)) (lf 135802102669463) (lf 1859683) (lf 3309873)) (node (node (lf 14832345243) (lf 8560262102494514708488) (lf 14832345243) (lf 14832345243)) (lf 4765294659) (lf 136905372803303) (lf 3391859)) (node (node (lf 1368103) (lf 7969903263730184568880) (lf 1368103) (lf 1368103)) (lf 16040730831) (lf 9372022478413690945710) (lf 1409068))) (node (node (node (lf 10268778629) (lf 139654083887216) (lf 10268778629) (lf 10268778629)) (lf 12819243183) (lf 999920078253867210) (lf 140204243140798)) (node (node (lf 1237015) (lf 8412724220483030745172) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 1603338648727339044) (lf 3440973)) (node (node (lf 10671579287) (lf 8781316788803793485836) (lf 10671579287) (lf 10671579287)) (lf 55531042021381) (lf 131407546245323) (lf 3473791)) (node (node (lf 11208532105) (lf 1044953873154637912) (lf 11208532105) (lf 11208532105)) (lf 1080987069898670224) (lf 1085498367919390896) (lf 126455380754476))) (node (node (node (lf 1302673) (lf 8412697182392592056374) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 6510338079) (lf 3326217)) (node (node (lf 48929945346069) (lf 1103463281693196296) (lf 48929945346069) (lf 48929945346069)) (lf 532509) (lf 61029942616103) (lf 3440987)) (node (node (lf 15100780689) (lf 7453367392674450538516) (lf 15100780689) (lf 15100780689)) (lf 7181393995) (lf 15906676909) (lf 125354526933016)) (node (lf 15637815433) (lf 1531272257522516036) (lf 1859763) (lf 119859653066816)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 3288703019) (lf 8120901717) (lf 17114783927)) (node (node (lf 14027202705) (lf 136353669906516) (lf 14027202705) (lf 14027202705)) (lf 1466515) (lf 193520556818512) (lf 3211559)) (node (node (lf 1270064574955216914) (lf 6272523563778688778248) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 17114325151) (lf 9076870068535266164902) (lf 3457387)) (node (node (lf 12013887651) (lf 7674737329858134196246) (lf 12013887651) (lf 12013887651)) (lf 5436465223) (lf 140203773485287) (lf 131951865233436))) (node (node (node (lf 10000375941) (lf 136354475212896) (lf 10000375941) (lf 10000375941)) (lf 3288719403) (lf 136354476007576) (lf 16376496348)) (node (node (lf 46731190542357) (lf 136354743648356) (lf 46731190542357) (lf 46731190542357)) (lf 135802505322647) (lf 15504023779) (lf 3309887)) (node (node (lf 990878240020267148) (lf 6124985642184786214924) (lf 990878240020267148) (lf 990878240020267148)) (lf 13624713411) (lf 16175145189) (lf 3408249)) (node (node (lf 1324114369164140578) (lf 909834889216999492) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 14966972615) (lf 62129856716849) (lf 125355869110316))) (node (node (node (lf 95118293082253) (lf 119858981978166) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 999919527894007962) (lf 3252619)) (node (node (lf 3691175955) (lf 9371981933915436531796) (lf 3691175955) (lf 3691175955)) (lf 136902151184537) (lf 125909316706469) (lf 3244369)) (node (node (lf 14966579351) (lf 7231862344203410636812) (lf 14966579351) (lf 14966579351)) (lf 116561454579844) (lf 131407411962027) (lf 105563317338136)) (node (node (lf 15637815463) (lf 1071984267011932264) (lf 15637815463) (lf 15637815463)) (lf 6107603027) (lf 974931) (lf 1490998))) (node (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (lf 11879686289) (lf 123710025195727) (lf 3260687)) (node (node (lf 1261056275853262868) (lf 134702523645972) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 69823350956087) (lf 128108608643271) (lf 3408225)) (node (node (lf 15101075609) (lf 7969903248337021779988) (lf 15101075609) (lf 15101075609)) (lf 129207314768067) (lf 69826572574827) (lf 8486457120597125791768)) (node (lf 1044931881714614408) (lf 119311307530437) (lf 2007269) (lf 128655746220096)))) (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 3020251149) (lf 8120901657) (lf 206716307161192)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 11437512784544503578662) (lf 15101321437) (lf 3326247)) (node (node (lf 14698127515) (lf 6272631650169745866760) (lf 14698127515) (lf 14698127515)) (lf 1581121) (lf 66527500755045) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 8560262110191096102934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6375989323) (lf 140203773485231) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 136354743648356) (lf 13221666949) (lf 13221666949)) (lf 3154468903) (lf 1558297154224275530) (lf 1720444884563640382)) (node (node (lf 117108525703317) (lf 136354877866086) (lf 117108525703317) (lf 117108525703317)) (lf 9076653869361651925142) (lf 15772475619) (lf 3211591)) (node (node (lf 6375596059) (lf 7010429357724455305228) (lf 6375596059) (lf 6375596059)) (lf 14161600707) (lf 1925227) (lf 3506553)) (node (node (lf 15503515811) (lf 999907981276201030) (lf 15503515811) (lf 15503515811)) (lf 1712209) (lf 1657386792259289136) (lf 136350985551916))) (node (node (node (lf 94567664820356) (lf 128655075131446) (lf 94567664820356) (lf 94567664820356)) (lf 1450033) (lf 15101305045) (lf 3482023)) (node (node (lf 100615985488019) (lf 9371981940512506298464) (lf 100615985488019) (lf 100615985488019)) (lf 12819259547) (lf 130307497435301) (lf 3424597)) (node (node (lf 15100797085) (lf 1044936278015803404) (lf 15100797085) (lf 15100797085)) (lf 1468229558850871362) (lf 1071986469458690218) (lf 125354526933016)) (node (node (lf 12416589989) (lf 8560289163674697580624) (lf 12416589989) (lf 12416589989)) (lf 14698586323) (lf 2023669) (lf 125356540198966))) (node (node (node (lf 1140957193) (lf 126456722931776) (lf 1140957193) (lf 1140957193)) (lf 132503030833297) (lf 140202699612367) (lf 3162391)) (node (node (lf 14563877015) (lf 1103500667102363686) (lf 14563877015) (lf 14563877015)) (lf 12953575607) (lf 128108608413863) (lf 3514795)) (node (node (lf 1008911880251736216) (lf 8560262109091584475156) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 128657491845314) (lf 110620845065368920025317422) (lf 8486511163792654336024)) (node (lf 1400875) (lf 9003002018649834406036) (lf 8121147495) (lf 1736788)))) (node (node (node (node (lf 2483101701) (lf 128657491050586) (lf 2483101701) (lf 2483101701)) (lf 3020201997) (lf 136904298930389) (lf 136904835801273)) (node (node (lf 14161191059) (lf 125359358771296) (lf 14161191059) (lf 14161191059)) (lf 105015777091735) (lf 15101305049) (lf 3309867)) (node (node (lf 1286173) (lf 1044936277747367944) (lf 1286173) (lf 1286173)) (lf 12953575601) (lf 1621361844068098150) (lf 3408241)) (node (node (lf 11611185285) (lf 1044936279760633894) (lf 11611185285) (lf 11611185285)) (lf 7449862223) (lf 9372026984762366017710) (lf 136349911810076))) (node (node (node (lf 1188963496839159812) (lf 131957099724906) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 7449468967) (lf 122610379350171) (lf 140204310257855)) (node (node (lf 954848893111279762) (lf 139653681234026) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953526455) (lf 15772442787) (lf 3195211)) (node (node (lf 1302683) (lf 7674512144379207122956) (lf 1302683) (lf 1302683)) (lf 8338874188302428700867) (lf 1630363545429098570) (lf 3359103)) (node (node (lf 127005875298467) (lf 972891881070067792) (lf 127005875298467) (lf 127005875298467)) (lf 132506252353681) (lf 132507192074417) (lf 116559775957036))) (node (node (node (lf 647185) (lf 8043735279319965663286) (lf 647185) (lf 647185)) (lf 11216124835161333678096) (lf 1826911) (lf 3211529)) (node (node (lf 100066162573463) (lf 9372063007504822370404) (lf 100066162573463) (lf 100066162573463)) (lf 12752076954) (lf 9003074083391570215076) (lf 3408215)) (node (node (lf 10537345169) (lf 6494019607249497178132) (lf 10537345169) (lf 10537345169)) (lf 15436669122) (lf 15906726117) (lf 136349643374616)) (node (lf 15637880997) (lf 14698569875) (lf 2023651) (lf 136351656640566))) (node (node (node (lf 9731940489) (lf 8265096213702441074752) (lf 9731940489) (lf 9731940489)) (lf 132504104607889) (lf 1144037465621479582) (lf 3162395)) (node (node (lf 12416393365) (lf 134705745166440) (lf 12416393365) (lf 12416393365)) (lf 106115691372719) (lf 135805726941383) (lf 3457381)) (node (node (lf 1335331) (lf 7969741119849947774998) (lf 1335331) (lf 1335331)) (lf 5033730061) (lf 140203907735787) (lf 105563585773596)) (node (lf 11745468587) (lf 6376071239) (lf 1040503) (lf 1884262))))))
set_option maxRecDepth 524288 in
private def p23100 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d612a85a4801b19d40064ae9830a2ba2576c14d01bd2bae320848495d31a640fe4ae78056012a555c4a913e92a1612a8a77876201ca536c22f14ee07ea532c64104aa0c523a0c6e3086d1cf619683508e77021402b433186660cc42f5403f807e29b453a47398dea122a399c08d07850aee347868d03f90ace15985e305751cae0d88a8506ad1ca6014804a8e4708c4555471b871e0d5a0bec03502f91c661dc83828e271ccc39446e18e661b8233ec7330cf91bf639986fc8d8b1cf4362464d8e561932387c73914c91bde39c87128deb1bdc37a46eb8dee1baa36dc6f70db51b2e37b86ca8e131c8c38747038e461c0a364c7230d911bfe39186fe8e0f1d0438446b38d661c6a382c6b30e0d1b4635986d08ddb1bb438c468b8dda1c12328c73b0d150036328800c8c9b19340064ae5826a08e41794a75812e29d2511c49b1445189e2f686269413023450444db8bde136a310c5ed0c410fde2f883f689b317bc26c44e18bde138226ec5ef09b9137e2f784de87fb17c41fe43f98be20fe21fac5f107e90fee2f883fa8c4717b431146258bda1892520c6091481286619a8a1895c700b45064ae1828203d406c44bd897a006a56fc09901b92b762ae85ca95b7050406f4a7f828203cc06c469b94fe1a6a54ec135052a2a7252fc02714bd0d7600b835c95b316f456bc4a3078d2b5624f862e95a7051424d817495a3126c0bb4a638936051424146af8ac2089a356c57f0c911a5637686ae8d2308f409a82f30d22298a343c6870d291a46348872b0d592b3e2f086468d831acc360467f8e7219fa329c00d0ca61a52566c14b15852b2e0a080729593093c2d3466f810e012a032c66f00c92b1e0478ac5874601ca561c08f15830e94039426784ce01ca38bc26900e519d638b8674957f1ad432e4abd8d021ada55dc2c505692a961948aa48cab19540324ab9846e298a35fc73b0d7d2ade12180728cd3019433487390cba0104001872684ef09dc0394ab5811605d2559c24500e5001e14a80068d3b198434e4ab180f20e543274aaf871a2ab61948356955701e41cd84e90c9d29ae53580648ce719cc0324aa98c660bd2553c0650cd21ce432e8040954b14ec1b44a658cd20192393ca650359175639e87270ba92a0633086a4807b007c01e4a6f804200fa003ca810dda1a540d58007000629ba540c6650cf62a0232ac65503611a7e376869e9547053c06d46bd8d661af2550c6af0d0f1bb4343466b8cd60192538c06514e20432366c06507761b343344a9f8492170a54ec09701a12a6e1ea84610871194e376865294af0f3c20d8a568cb3196436d4a998792123254bc5f50c2d1b9639e86e48e631ccc39846718ce2019236ac73d0da92a5629485ca95270afc1914a918bfe119431c4a8f8a2e27d239fc7410e7e294a546c3a700e5014e03f80528d331ce434c4a8b830a13ac0d94a898e561a42330c72b0cc129ee04684a302f529de34d8a7f04b92986530825c8d73279c37c468d8e761a6a32aca7b0d21014e01380528c971a3434a864b0caa197435d8a768cdb19b4032464f80ca19a4336864b0c9e197435c8a7794ee0102543c72b0d712a1634a86ed0d752a0e0c281ac81fb00a407e4a81807a00040684a7f8e761a8a53ec3a100e529e653c806494f71cac3364a798cde13d406846a78caa1a9a53bc00506ad19de39c86768e4300f403287210cb91a1638b868494eb04cc0684a738e721a32340c73b0d011ad639c86b494e31a0439d866a94d729ac33846798cf21c5c3494a6f81a200f4536c6770e721972535c1ab14d3195434a4a678e861c2e39e870a94cb1a5403286550ce1298e0c281aa94c3019435087218e7219a232bc6570e41297e03f804a94bb17d431b8a5b93d218524f6c5f513d929662c2864494af0fa452ac6db0c32196632c87368cb7196c39f4a538bea18e232dc65b0e5a1862528c08d02f1293e30585ed05861892526c5ed0a66188a520c5ed1481292e2fa86189493180431c46ab8e821aaa394c7290ba91b5e39986d6948f181c3224a458da61b8e3a086e294871b8c3a0872c9483149c3104a3f8baa1b9c3998728947b1b4c36ec7410db928ee16e82df051a082251cc27f04d601ca51bc5b90c5d28d60c88a33849e0822518c605082a03342034a2f84960822516c48b07931cc439986f087830f0403583c8852f1804177829694570f341f34a29801e005c1a7418b831606241704a2785ba0b840c48a25849a0822511c3af1425288617e82dc94070cd45014a1f87520cd41bc4a1d80ce01ac23e4a1b80d601bc0ba40fd810e03f402544f58e2e19e2277c35d09de13d42f54a1987520d6a50bc5c30b96092450ac3b300e5284e0a2847c8c4f18243134a1188c6123a507c087028203cc0ba4a0d810e0414025417d81fe03120bbc17d00ce05da314c5ed0c51282e2f686070c49282624e83a5078d281e04582808d9b1ce43664a0584921692501c3a906e11286250862e892b12543174a01865e27ea4ffc3a308ff0cb41ae447b88fe01bc23d49fd8112012a4fdc3a106e127e61d1835a93ef17ec20e861893eb185c26389f38e5e1bee39e86fa93e30d9c21d49ef8a0627724f6c61713d718dc4f4c72d13cf1d0439f49e58bf2105c30c49e3815204724f0c5fb0c31277e1ec83db003527760c6824b0381276e23083d5086d) (q (ReplayFast.packedGroup 6 0x289a45bc5150a3622da658c8af1807300c455407f830208f40d5402780fe009a657c3d7089112ee25d801a94b717d452d8634945f0634517488387561114240488188b2323243fc88110fe103c4414881881a104c4404cad829a0c522cfc187038116762ce80710b3d32ae10182248d9b08cc03e85b10d9923362088415082e2332654c02d0095313e2fb84a9189e185a634c4eb18d1329e1e783e6982b196c31a4b2f89322cba34fc445023907e60fc869f18290f861f085ea994b10840b94ca385ca0972650c11d05b9327e2a58208993b17941fd4c9b895e136264cc12500a9325e2b882ef181d32562fc8618992706143934a83846e2a0a648c73f152d323e32886a2991b15943174c8b8c0e1882644c58f0c89321e25784da8d7f1afc347450f847a001a285c50f0bbe142a642cc4f0c35320e2fa8634990306046374c7f88a618ba63bc2c718ed2afe0058003157d31f6303862298f7158c26c41a98c160b0c311403d807a19740d4870e95032a0412e4c7985d60af239cc6390e721d2263bc60b0c4531d622a862e98e70a1c15e4c71895e14322a9c5510aa6141a637c2310e4d192e32581ac98db0a1c16e4c6b830231a611f81ac98cf004c00c89df07f131961d8836298c701ac03486410b4d3186197837098bf183c3224c5d886a043a554c13d04822aa262dc0f101b531662228a02836708dc0d94c57806e0d4262ac3ad0a9a0cf41b94c538e121ba2628c7570f1202bc4064c4f8e5e1bec2624c4d8b0a312e3068642989317dc30a4c4789561312622c60f0602191a621c14317b917462318c430ba2173c29f8a670c69310e2318bcd187913262fa861487cb17441f284c898830b343114c3f8d961c025cfc4db09b200e45cf4ba389562e8c29f4c3d88c610da61dc56d095a14fa61cc323186f095c2da4c358846189252cc60d14b130ce3048622986303344c44c2f93ce18da616c6db07cd30ae1b389da985309ec2e54c278ad618da612c4ab098d308e1b3853e98430d9c21b4a3d8c0a033420880af080e28f41f44c1f87ae113260ec7490dea123a5a0c3951681306e36d873713c130660198056982f17ac0c882e09787276c20984610dca2f0a60ac22f0ce1304e1cb870e982308f409e866c981f17f431b4c0d8116302e0a180729813022c603c14500e530161d88360916b146c45a4c038a32145c456473f8e7e1cb2600c4ab13e92ffe1e7843897fb21f43e4c2e50f911f1643a82e50f892fee4f9861697f312ac2644bf793ba07ba5fac37d06f624e25f9cb5d0a812fc62da8bef8cae1cd25f6c94101d224a25f5c08d010224fa5f4c20d03f12f9e29d8a6c97cb00d40604be38a0607025f0c49d07852f7e29d857897bb093403940978126025c495469d8d3a07e25edc03900352f6625c86110bd51a6e117825b0d3607e20fdc22f030608340fd4bd7873a13941ab4bd58b5e097a5e9c147014203825d3c3a9174d2f462a08bcf85d607dc16d4bcd8dd61d2437487090ade14fc5e5c5cd0c692f2617b828705b52f1e1d98a04978b10943144bc38dde12325e0c4a9098d2efe1e6840d07d12ef62068bbb88ca2a445dcc48d176f1bd43a44bb5859a18a25d9c4570c5d031622b83f4817f031400780be976315bc31b4baf849a0c525d6c3d707e92eae2ae862e97530b3c3124ba7866a0d8a5d2c5670c5d2e8e2628ba18dfa1c321a9c5630b950d361a6801306a52e7e197834e973b18842ef84da96cf14b45b34b9b88a60f5c1fb4b998daa1bec26285d107cd2e5e1e686d507cd2e561eb83fa972717bc3174b91822e04ba5c7c27b0b892e3636b83e697171c242a14b8984060b825c3c4b10aa92e162ee862e97070bac16e4b8188aa2dea5bfc7070d852df6377848a96f7045c2244b798ac218ba5bbc72f0c312dd637786f10daa1cc41f485cf0c312dce25a84b300352dc61eb844696df1784223427784ca09da5b6c5d70c5d059e2c6807282af059c0ab807296d702dc1fb4b698406155a5b3c4b109b52d9610182da96c71b243744b6184ea171a5afc18904112d76398870c96b709b4191438587720e125acc63f05b92d5e54d8b558dce2d4e398861896a30e945a7c3bf00e52d36255854296970f3c21d4b49950e19b25a3c3990e1d2d160408072968700cc02a4b4186522afe1ab8abf00812cfe1d7813f1666110c0b3847c967b05140468ac09677008459cc07900812cde25b8554804f009c02a4a7f814229fa59ac0f301b52cce22189e2966316ac272857695ff157c57f4a6d841a060c5364a6b847a04d4535429b81ba0a6c4fc44bf8b820f1a25ec4bf09792cbe219847c89ff0e9424144f989f213fc2f54b2d89c60d82595c5f10c5d2a7622d862e85370a6c153833986720cdc2f54a71847229c233cc295153a19e40d54b2986620d3a593c12b0c5d2c962c5864296470cb44fc4b21829a01ca58fc49d02f52ba611b8ae8963b03d40b94b1b8b2a190a58cc4b109b12c5e03883c2962b04d40864b13862a0a1c1704b1185f601ca587c24702a22b0a581c15116052c362c0807296171acc34b4b0981320382583c01706b519d61d98674960b08c427385ad0aed2c0e12a8a1496030ebc1b04aff8962156257ec3af06b519d6320867495f703d406f4af987460f0a57bc32d06b52bd626b862e95e70cb41a74af180320d42577c5ed0c5d) (ReplayFast.packedGroup 6 0xedc61443eb99da09946c58a95032233bc67a81f706ca0fac3bf8455022e04bc5c6816301810fae6768265152a064467a81f706ca0fac6cac2e50f650fae17287af0ef60d145a68455022e04bc3868449015a1b5c1e583ea9b17338468f837300320824121824f0b8e0f0c2288aee9a3f0e841d685330b8533b613287a585ce0ba43d24a95802a005c676419199de369c00d819103120d3c26f427780620152132cd311b2a099468f8aef08820b7c17082871b162a546a5827700e6089c04285330b952a561328a950629362e033806f06e6004c02a8d8a9a3f347c6988dad1a3a342a6d6cd1f1a62365454a8d0a9a3f365469882651a3e33641878dbb1b7231346db8dad0f2136ee2288b6d04ee2d141134db99a3e365468e8c4d05ce36dc6a4c7f30fd21fac3f6841918930d1428b8d49189136d628b8c489a3f347c6988d95152a342268fcd1f1a6236546dc87871b3e17bc3c8840f1b6936e66988d95152a344a68fcd311b2a2a542438db71a3d0996034807104ca0dcc113801300a92a5613a8d41044a089c018805500d2021454a4db784e2363a68fcd311a3e34c46848d311ac2365469884191a2636d63c4879309560d146d8851304e2089411385cb033e36ce04280549b6313144f984c88db71b6c1f64daf997a30fe61f83869b5b1e246cd878a9b2b36541388d4106e636ae19e852f173d36a60fa80270455369e19e832f1b4b14bc26c4da1895e148426d4d9f88a218ba6a0c3a11a810f961f283e69b2b36546cf8d1d85fa3474323844119a1367e6ca87fd0fee34c46cf878d10860d146d0884115de1144415840d1056210c3c683651b221bbc232848c9b470e841b94da1868a17d4207836516ee364636286d51b21367e13a81f706ca2d3438687110dfa1b2c1a28cbd070e0654026822a9b3b145c30b4d9b868a313a6ccc30b0c1e191a6a9c5271aa5365e13885ca9b2b34c468a4d93868a28aa5d0c789068a2e826c8c3ed02420e1a5ecc28717b12e363f587ef068a2d341e6887f17190cd619a83a906e534c622a81171a61363e0d082249a370cbc68d4d8d823a2c4a66cccd90c8d290e5218b4a9b1709c41134a95952a2d826c4c9df07ea0fdc1978d87816a006a6c2c51b100527de3b089f70fc133c600d80bd19e1360e28982710b911d9e44f841d0ecd360624683c90c2935fe2b7846d14b535ee009832f1af535f615f82b29af70fd41fd8423013602f25bec6e516f935e6138822a9aef21146ae882e9aeb1804177863682a7054c0394b8b906e21245c5882e9ae7050c16e4d718db61c026b7c33d065e13626b6c1910312136a6b5c5f5083235a65aa8d4c9acf1e2c17387ec9a4b34943a24d65828e028408e4d0785fa341a6b1c51b0b6935863c882e70fe5357e0858c6d85ee31b266bccd70e19357641185d110912e2e5c58d4c9ab71cbc30d4d5985d6042c16e4d578a4612bc6a94d198a62346264dc523193535562fe85710c69354e30485069aa31f8c17787ce931703344c54d4f8ade15cc41d4d4d879e30f26a1c3cf187a17d46a14d4b8c0e2c92522c3cf169629141f34ba189562e842624b6d96da2c9252ec57314b935265cc872e9a8f0c2c6364d458bc60b726a1ca430c2d2e2e2558b8b0dd135061d685c69a7f29541f64d3d88320fb269dc3c90c352e865d085428e7f1cfc30c4545895a15cc2a24d398312137a69bc5f90c2934d6136822a996b32d445d4d338a4a136a698c4490bb618ba697c56f14b934b63c782e70fe134ae54888429a531c243a386369a4f1e4c17387f49a4b1cc454b4d238ae2303a690c13f00e5347e3c382e70fd134765b686469a37068426f4b5d96ba312268cc1a109c1345e28d879c9a2b1e04689c2e70fc5344639786149a1f093c2e44d0d8fd60b9c3c44d0b8f060b9c3f24d098f1a0b9c3f74d078c92191c3068cc09a0b181c3234d0385a210a2680c13f02f12e365c6870c99ff093c2d14cfd859605d267dc5f50bf61f8254aca950b4d33e620c8804853703ec14d4a71826a29c2627c517189d2f5603e8bd485eb08e417a4b31873a2cc259ac141166919e611e86789957158465545d18ade1742673c13718b922d628b88b4981b091c6064a3d879a28f2552c39515492a2e11d8a8a99ab11546734c5b88a63352441c14b11051a7e0a5869e986b050462d42cf859e30d25e0c51517812f8e1298be294cb05445324b678ac62d9a5c3c55f170d2cce0a58b32946b153c51a4cf78aca157467a8cf700d6016402b8ce500260dda67bc5650aba33d41ba837319ca004c02d4cf599c233bc02b4cf386ea0dcc1eb8cf1865e0fea5bdc37506e60cec5bd4cef8022004c676c20900e20dca675c62d0c8619242f082d9089133a6275864a99cf045c2254ce58c5a338e08b84490bd20b82670c06900d6082400c837299bf0ecc66ec24f00e5336e1dc848a99b3178c16d4cd78e62185a66ac117195d334e3228cd18bc62882667c5230c46142428383af15ee071426e4ccd850e0ad2665c2d10c5133262958c7c998f2d544ed4abf8602317a0d7cabf035d3316258855f09b5330e042805899830eb412785510b41192e55f864a89030ecc0a88641090106ce0c281b2997f00d40614cbd868a2fe265dc2e90f6d32e622b83f68c07180c2fc85ff11c532de65a88b90ada22fa65ac5710ade22ca659c2e10442))) (q (ReplayFast.packedGroup 6 0x158c5bf862b0676295c3d384ab002e01bc3f98169023a28ec18f85c90a260d146d88cbb17411fce52b84ab0026005c1878dcd1a9a047c0b183cf17b21fcc06083150bea04bc16d810b050628fc5a54a578f5e20dc40d85f505ca1fac0b4816f18a2295c3ab4b7f86ea0e84252840b06ca290e41c87b9104a0d145bf4217900206443648377067a0dd41d68a1f042e354c2b28071003208242b183a106ca201c6a68d6b148515163d585450f6135366e6854519d71fb417287b0842f20041b281910d92159467b856306ee0cbc0098019034a085c6754b8b97b20c5416d899b8bc6253e2948506842f353410b882f0f6e208c5c58463068a084c4cd42179ad20d1410f8b4d0426085c4a74d6b8a2637126b4c7ad1bae1eaa6a6cdd5106d33ae1b28849107220c43dc8825068a10645bfc3cf07ce087c36c8b4d0dfe084c65e46c983222dfc67586c91ad237443c6c78d0f6605a46d64d39896a34e26a1c5f51a9a118c20c8d430dd61b9428987490dde33be31a8cef091535a60c886c906ca210c40f88411ad620aa364c6c903222dfe68f83748a8b0f3c25685730bfa1b1c2a2870d0e861c4c6b486369487201c3fe8a430df22b3e1a28c4694871b8c3838ace8d93064438886c88ef70e841ba46c99ba21b24675819106ca0dd41bb806b07420eb400b80130b86015c2898ddb1bba1dec3f9c7910f6e0b940b487f28ef71dec22c8163094a0304205812f0992042c521477b96fe1dea6eec78502d237326edc79302d236326e8c19106ea33861388d408a8b12b41e786e50e1617545a58ce10a8936ae6e887e8971b15cc2fe86348d931b240c88dab06ed1b260c88b8d0d912dde2ea8b769bb30d145cc4ced837a33b26ebc3cf095617d46a684630dce1ba437587130e121d241418b4d179e294a6eac81b1ad6209a364c6c903220d946c68dcd0fc637446b587c89ba30b943d64dcd8fce372617287aa96272c4c51d4d8d8f720b943fa4d839a820dd26b4c2eb05060b6a364cd8d03220d941ba83a1075a35a441b8823105e0f3c67c86c89ad31fec20c8d6909560d146c18db09ad310642fa8d69103536360c88365107220944248831079e1064364c34507ce1b6437f86c90e1232f41c38b4d032a01340fb822899c307dc67047119b4e1c441bc4d13815e1d82685c3ad0b8533ae0c88b8d1a253386085828305c12e365c68374861f04741874acf8d8e20746a68828861f363416f4191832218b45678ceb061e2dec67082fd1a153706202894299d706442b28dc1159e33963d482e90f052b3e4008191159e37246e64b7b8c5a33945bd83ad19d53736316830f19c20bf43158dcd189a158c2b283651ba20daa6e9c2e50fe537466e782e5043e1dfc5a681f719c9373e17287ea86d70dac3db4ce18aca192466c83ad0b1a33840394dcd8c0e34146a5864306e6315419d844905ae17aa6e4c191159e0ba46e44dcb85fa33626e4c5651b921edc68282fd0f4937262b28563189a0daa567c1910aca3704567878d0aca30a26e3c68b0d751b6e36d87009b8b09ec2e44daf850e2f2417b860b058628bc15a4acf832215946e0856306ca2b3c3c48345043e2d3410b82131b5d087e1a2821e959f2b3c0c84dc388ca18d26e0c62d031e33926dfc2e90f1536f630582c3056936ee2b1878985d21e22567c5650f4d0c3e08c830f159e1122547c4a90bee2a3a6dcc27b06452a7e54f85ca9b6f14bc2e54dad85ca1fba6c8c2e50f4d149e29386229a3b093c16d471784fa1c5a61fc60b0a660b1c31142658c0e190a0c8c265032230fc6c88d1d1b3b1dec172877e9b2311545b68b7a987f099461f819099df0edc2b585c2987f34743d243eb8bee36721b5c7af1b361ec20c8c19119c60dac3c1836b04ca0faa52ec3b70ad6171a02dc03100b50dae0c88ce304ca0dac19a83650f261dec3c68c3f0bde369c1b9807107420eb452e878b0ae61b1c3848747181e0bac51d84410c5d30fe1b2878d16ff1e241a284ab05ca1dfc5d0851304f62e3c2e5856b076e14fc5bf838297431e241a284ab1742131410b8c3e99c71154671436b84ca0dac6144b8d84f6350254ac52d0b8529762908da10a16070c2e4436b832209941b58da706e629741d683a10b8614b465d4a5d85d2369c1b983ad07421ee45c984510882170c3d682df0a26148420c82eb14ba1ec2388c3a1075a1b2e29785c28d8f12b42b9853e86d7064419a826506ca1b1c365844105be0b8417585e7050e0dac25582e919761ee43d186010e2215ac2b98d530f611b2e363826515de32ea363c19104ca0d94365845108820b7c17587a506d612ac1a282e90f721eb42fa86c708320e0c6c88db1076e1d0c2898c270b851b2e0c8826506ca1e9431785dd05b60dac25582eb068a0ba43dc85f50d8e0e0c1db86cb0e2318dc533853e8d9715ac18f85c68d8f17d436386c30dfa279c26286370a2615ac5c7436b85d21eba0c7ca9519de33d45178b7b022e01c4037836b003611240978a3b031e17840608c3501fe058415c8314832306443fb43eb85d21ea20c8c265152a06440fb836507d634c43c68d310ef61e241a28b4d043f1c3438886fd0d9632f410f838687d70fac1328a9503222e326c5c3ad00e52e360fb8365171933b63088ccc971b2e34614c2e90f652e3617487af068a2d3438687110dfa1b2c62383830a26) (q (ReplayFast.packedGroup 6 0x34346168d371ab310543a84d378d8e116c6868c2d1a5f200c5e68800904b11942308824979b36fc3fc46c788b6371405b8d371b8a02dc22d8d591b8a02dc6708d771a561b1c697810b0a260b741758bcc985b20644158831105a0d9c6164d378bd23562697c5e50d8e13740858a269a57104c6ef4bcd9aee35fc69b872f0e5a1b944f38d2b179a34bc6158824979b2a4442349f18f6a0b943f846c79b8a17a42f283cb19c227c46ae8413179a34dc28986c6979b27c46f482eb02460b724f8c819105620c441689f106ce11b45e649f1903227c44154dc588b60ff46e2842e9bd735cc6e54dc582c237126f4c72d13ce1cbc3728a9b152220926e2c45b19c20fec2f285e91b8a042c1e583fd081637a4363c6c709b93576422884110460d9c6ae46c783461b1a6f4cde91aef210441183671aed37a62898de71ab535fe40c882b106220bc6bf882c9bcf1b946f382e50fde27c43f34de78f6627c43d54de59bb60b726f1c45f19a137866ed801b022628926eecd47022637726efc4170ec937766a38da50222036a6edc28d051e006a6ebca3b00d205ea6eac45b0f51374616e85e31b6133466688d688f531ea41fa4dcb825e02040bd4dbf877236fa6e2c0b708b604bc512815f0022015a6dfc36716f936ee0a58cc69b630bf451d82df1b4f093c3224da5850e0c2c3078cf1057936762f485e105ba052c6bdc47d1ad70ecc3224a3585b628d42f54d6985fa191a6acc42f07e9354e1eb8c5b022e353622683ab198e120a6a5c5631b49352619783729a7315bc6414d278bde0a3425a85ea981f0d9c2e8433b88b60cea5bec46116fa276a44dc3b9113522ee1dc88ba97a312b42b98bd1181d347e30881bd095e14942844d0d8ac62bba683c5e107de188267bcbf1152d33d6286850919c70ec41ad4ce188b6335e2b18b92998f01b40a88a3a985b0f542368bcd086d0cee211833a978714ac6194b8b88aa33d409746278a56189a5bfc28706160b6a19ec33d09b12db622a818f19c52a562988c7c90db1b8437347e99a0e372a3bdc5f50bf621b2363c19b13bd06460c88800867702dc1fe430f8ad617120c8c191061e0cec22b841f094a0e843bd837307ae0cbc062433b8fd20c3c1ba837700260cec00c83a1075a295c68f8565034a01c419e8a1f1aa629140e08d4b152a0d9436388070ff2118c1b58cea8fd306441eb8453089204641878c5b1af60dcc1d083ad14ae2fec211806b02e91b1e41887e90faa20a417786c6861f0c3c4024701839a142a187cc2d03220dd41bb83ad00320cec197830f189a2c9432485e305fa1c0422b8b7f07f6048c512856516d91c061bb8013002e00641ba85f106ca1c042558b8b08b63624317840b0aca33ac28b8db50e5e36ac37d86e50e16131c5a6821313b61eaa5c5c06f06ca047417081f7169a359c386873107d51c062f883650e02116c3178563104e2f0c40d4701865e0cf400b806f023a1fcc2b282e11a82088426f8d0c861f30b41bb832f0676004c00b801903220c3c6708b8b06ea01c41bb8019075a0e8451f833d002e01bc50f8365023a28ec4cd82eb0e021b1c589cdbf0f611c063dc82e90f250c3e6168377065e0cec00c837500de01c40c885f1162630b41bb832f0676004c00c81910be20c3c3808b8b88b636243d4c3fb016e10ba380c377067a0cec00b8375075a01bc0388a1f06ca047469387a919ae359a187c701185a0ddc197833d002600640c8830f08b636242058b8b19ee206c41383c988c612341e48cc699ef15946d24b8b8aca369441c430f985a0dd41bb80170e0201bc038830f06ee0cbc19e8375075a0e84686856509be08842e34701985a0ddc19e833b0026005c00c8375075a01bc0388a1f032217c41b28b4b04121f1467b845b1b12102c6c68701171633aa67bc06f00e20c3a678ca2f05b5266e4cd8a2585c2289416e4ce188ae05a40b78cf09627115c5bf83fb024618bc2b282091625335e5ec83151a8a253a5bfc06f08ae2dfa663c5f508261862652c5e705b5315e54c8618985b064462d87810322114c2f8862f0aca30a617487a693e727cc30a4bfb88a60f5c1fa8b9b065e315a5d0c4b50336136a290c563095e148426c4b7f80d60e8465284a496c317c42b28c7e96bb35645294b4b8ac6369a54ac533059a09ec0f646c78ae61b1c5338c0e94af158c54a4a458bda0a1c30585ea948734e41044a3f8aca2d823f5c31505b51ea62fa851719ae1b1a171c28705c51e365fd8c468e23104c66347018d8e145c5ae46c985ca1ea20c8c1910fed0dae3638a671719085e6d687b28323085c36481910e021c441b547018322352c1ba46c983220bf452186488a8b30b4380436b83221b243bd821706ea0ddc03880190a8a082459285e3189a0d941b58a3f0c5a1294170840b02160b943f5878d0fcd28fe3f9845916d915160c8854506e91b2651f86c894870eb41ba4a3f83221c462b187108fe71e946ce46c9842e31340c88375075a352c32482fd0d911e361a28a448d930dd46a4854505ca0daa2a2c56519c1085e40081910d92085c3c6837506ee0e8450f833d075a354c2b28071003208241b285650ac618b4252840b148635342a281691b76087c17486c70f151e3636482170aca1fcc614878c8fe70d940c886c90aca0dd41d6837700e2006410483a10c5a085c252840b19ee) (ReplayFast.packedGroup 6 0x118c6a9875b0dc21054378848c939b118c1668a910b3a353c4e64a91859a2f0a3dbc6b918490b3e16785e10f6d290618e82dc93e31fe4408c36b17fe045c268c4551a9a17a41eb8a2502c213423e2cbbd10211ec65e5854086d70dac375c0b10f890dae5ff8c3b1b3a1bac663846305ca085c4f8836706d6276c3d886e514821bbc205848c8dd71fd410b84ab06ce17fc1ea89db0dce1ba437587130e121d241418543179e2a426cec0571b9930ee5ff80571b3a36c41728c3b0f6536c65ff80571b9236763f38c3b0fdd34a62ff8c348c771c7c3a185b5063218ea663c2e50f7130d65dc86348f6f02dc21183f68ef734a40c7c4ab0a81015e5ff8455022e35342f085e907ae0f7c51282e10ef600445178057031e331c3db82c9186a0ae260bcc171449063e22a8117031e112a6a6c455022e35345c0477b88aa045c3bd4d43948e0ecc682477b8ef62892629c461153621b64368406983f314c29f4bff9aee34bc08b8dba944f289c5ff4a4388b6045c60f4a3b85a231f24c9c1171bd51d9641887d50eaa0334236899289a3004400a8a4288771d843f0882514610a1620a876281ff10443b240ed80de05ea058c43b1a86045c22a80ed050a331c05880ff0f6e17a469b844c81ff134407f40b181da0a140588455022e331c076848300e20eac51d844d02c20c742f084290c49350e08b8d2f1aed34e61dc849093d727ac30c4d278bf22d5a67bc06f078510ee21d80b11b7635da667c4af199d33be2b5845f04c93076038824f17192ebe08883b308f92e3623e864896f721b44ed49838dde1d0c4c145d187560dd221dc5d1087521162b78cf68ba314c407687fb0ff2201c400846306ce17441b58803108a1ffa522c4290c51290e0608056944f1b9c36b8ca6930717fc2328cee908b158c30485211b42211431147258dea1c92446c3b9111925f602b860b806604ba07fc117016211540768983050e182c5228a2507be00444be805701fe188a424c56f1ae9211601c84af069e0cb40e2850c907f178c311483b945e0a7416d47b785c22ebc16e451184b216d2268c1171306115405880ed050e29142688a2507be0b2428844d1822e260c07680b1050e182c5228a43144a0f7c26880110c4a289c08080c08ef7004400a897c8cb714c46204511802225f2058c43b022e02c43db85111a5e374a288c43b022e03b469380b1108a20bc1dc884110920a1422f851118da1f7c6ab87490dea1f6c245451197fa02c6076843b022e349c4c184550162144469785f90fca106432d845f13e20ee46ce848b0a261bbc1e686d507d20f9c056834100ae04bc01884dc8cb7045c22a8449089617a45bd8a428a2302c4076843b022e349c142845f183a31b43fb84190a221dec32d87e1077217ec516465b8bea196c69c477b98da1dec6a14511822e260c22a88470bea196c41f8a53171a320c17585111075307622f8d8d042e27c41dc8c1d1a711d160358482816303b43ed843b022e36ac69780b10e8a1cc463689e10fa902c6076843b1a4e20b44158285016220c26abc56f0c0218d2288c2df05ba15ac51785e90bc6144419a844c9a870ee45164d2f85fa3742693c45519ad34361d5837294870b8416e824d14852db61dc85f916a61bc42484285822e11545b6844a8163117c69c400d850a00340584c3b981e3632616c4af09b92d562b184e0887720140768c3b0ff61f6c61687f9079e34343d388010f9e0d9c2fd82e50fc62d5421d4d0d900e20041b385d11006158c6a1443b886e36fc21d4d0793c21f4252ac5fb14aa329a516ca2d0c3130ee6bb8c19857e3062513c983144e289426f80110c5a015a616c0ed0fed015e097808100ad30665e48a2f18da044c08882f70566058406d4bf387722df62b785b29487290c1048b09802200641a749d5805a07ba4e0c52f034613824cac41908361d924c7cbf30c2d1f9636487e49307179c25a8a2492fb03046f5483d8bee20f23edc7db119b1034209888e8ee71f6c2068413119a1dca3edc885081e229a3d4c0db0565123e25a819b09bd03b622d87db01da0d241a585ef091e181c31784d11a0e349c6f0448f81da116c3ed8d0d078225f41a5834908f630b440188250772123c6ac89d507de3784693861d1381123e22d80b708461ea41fb810b079617841678de70dde123a3edc0ed08b625f466b87db0ff525f622d83d718b6045c22683ab1a911f6e3638d2e8f53116c05b815f183204ba363c413100903b636387a908b6335c1e0833b1bba181c5be83d718b6045c23b847907ea0fec693845f089a36c4584840b015a0d9419a8dd7061a19040398d5700ea07043fd89f10772122c37786f10e1619f460687db18760334076898f132a25f44c1839d046a33a261dc75b18761d623edc7db18761f625bec6c708b61ea419d8ddd19ae1fec6dd8d5916f936ee30382fd1ad2291c1d98dbb08f92df640183b91b9a11845be848b06ce1bc43708d529b8b0dd45e6c3ab075a09923d4c45b179a0f5c3d44d9d8c2a1cdc37a848b077227c25e6c45b1b3a2f343d44d538eb61f6c6a983d5146136fe0858de29b3b116c20583fd016e35fe695882f082a1d7a5e6c45b0d8e335c6bf8dab13e22f3410b4d7f8bc20bf46ce8d689aef1e9c17287e29abb0b943d14d5388c2207a363c45b1aa61b1a69bc3ab09051b1e363833b08b6)))) (q (q (ReplayFast.packedGroup 6 0x171240dc14701b520460a380a101b11fbe197801a8d6315e435986b08fcf09d411545398bd2179c29c429380ce0a4a17ac2550b4d025604a8b1515420bd23f0c7a3016a044c05580f71bd51f7e42688510832216a3e4c5cb0f9217123ebc611051217aa3eac2b90f8b02942f5428985121f123e9c06900d6169a3e4c3a707851f16145801a8f730e941e147b3932a1d8c20e88848f6317d44f547ad8bea30523d5c40d0fed1e8e22d89df003602d41fb47658bd20ad2142c40d05091206240814f05651d6e22c8aee813f027404f85ea81db01ac076475788b6041c1fb415f85160ad20a9c15f02a51d0630b8a9710791cc66928c828df3158437c87118bde31d237cc203096215842ac8557075a346c1b846eb85f22c42374c5610dcf116431746e19702335436fc3dd06e50c6618c89ec8823223c208876a8daf103c44546c7801a18660b48d768c0b045c22645d580d2019c18a453d894a11cc0ab4539867e376a293c32d06bd13461de8b4e887712ac29f443983e62b9c0f644078bfe101a1e4c0cd130d0dae1238314852701ac242428d884a2ea2141c30d0b1a1912058c30d1b4e0b6a02bc45b07ed003602b80b1113e02c402b883301620a3400685e3050617a436b80570dd21b7c209881b107217d4232861907aa1cbc39686e50e1617544f389db0a7a14e43d8400d8162003414686f90dae015c209881b0bf2134423083d5087220e2006c05701620a4c36b800d082620e4232881b0bea20341e68438852702c402b800d022e0b741758839177a2032146c6eb00af1fec02b828d0526104c45e4293851a015c42087b305260b943f78527103d0a4e1e4836b051a0f243d985e305260b9436f87ee85271ecc08b8d2f1b590a361e485e9051a1ba42f186df104a18142fc80570d8e315a146c3c9050e1814146843b0bf212ac141829308260f545bb443b8f56104c398428d879210ec2f481171a9a2e0423b8455089a1b9c05b86051a560f2421d85e9022e2e0423b8455089a1b9c05b847908be181414685e70bba02c46eb83350c8218bc2b4899b19d62a646da460580ae0f24141828709561b842f486e90c091b7e17e8d2f1ad22ebc32246058fbe1814411846107aa175436f8a310e211ba608b8d2f1a991b9e22d8cf2897712e425d44078dba279c1ea846d080e18e40638c7887930f243fd4439887218621e4c3c900ae1b1a21cc72f0e5a1b944f38b5d0871149e0b085f90c3210cc397872d0dca1b7454d8d5f1aa513462fc87408793149c0b086e70dae0f2429386e70dae13443748c6c89a3149c37386d70bf213443a087e089a31b5c2fc85270dce118426887418e822882268c76113ee0f5426847558daa260a3a0c10b16ad149e29382168e7f17d439f45278dce149c36b46e982161ba2398c7a308c22a644f045278bf2149a373c6e70df21fe238ec2bf1b711b9e3fc86d70dce045c16e82e1022e07dc02b88cd05d611542fa87c50c321cbc396870b13ce2d34529836508be112a389c41317751c460b0875e84270c2c30782128df3045c16e85f107ae316c6a6863f182d1ba62098d268dcf003440346d780ae201221dc00d06d717a46a6400d81620034413836b001a02c421d8d2f0216045c36b86e70e6210ea373c4190dce349c43346e78bf62d5c40d46d781620034406443b801a02c43d780b1001a373a1b5c00d00ae02c441b434780fa1a6a149c2e50fcd07e62c28c4d0b8a2c3c2e140cf845e07e2006c0cf079a1be469781170e6200341a3840f0bf22f4c08582fd00ae20ac40c87d5095605842158755019a27944c6836b0e5e117c2ea8cd9052628bc4bf434780ae20ba067c80b001b1be4388800d0e6234bc08b810b0bf2033a1a1c1f70ad61502067c41916ae1f4c1e684190dd22782006c7110df21cc469781170216015c08f882310821f7c67c83cd08c22a6c25586050876289c1b586e706860d1c06786d70e2600345df47118df234bc08b810b0e3a1c42398c2fd0c1e377416082128e3b20241ea84610bf2104c54d836b0dce031c3988da51a0d1c4602b88148df336ac3f287e30dc236542fc86f905ca149c3d546f98832045c6a382e50f4627841e686e98e5e1b541a283e68dc31f8c02b87c88a4f0d9c38844d194621b74396443b8c0a033462943838c12149a1b5c86d08710b3e5b1838281831d0437c405780ae03040588826843f30bc38e40578182015c4154213850e33c4666405780ae03043708dbb08f620c440c836b032236bc1ea846d04260d9c167843b0ec9084e3d6880b06ce0d1421b821f0dce2d3437e821317f10dae6d788190f5a20b4374846d0ade084c1b584d08dd320b423684d10e861bec5488bc110511b860608daa89a31f544188d571059015e08b80571a5e13421b5ca67031d0b3e22d82ce867714cc62040c186d62ffc058833b10720304232881b02c236bc41987d70eae0f5451886df0dca0d9c61e40c186d617fc5ff8d4d0bc217a41eb83df02c2045c512801105ba0bac1708a41018218945c5840b19aa117c374433b86d636bc5ff881108f627c419d875b02c236bc370475b9b5e0cec2ff8463139a0b3413d8533064618a4175840b0dd32ee431c443b97a6037400a828f14490cee421843b09561ee41b389db0dce1ba437e87090a86084c5fc8cbd06820cec40b443b87aa0d9c5bd843a8dc3) (q (ReplayFast.packedGroup 6 0xb9412f4bdf83a624d25e9c39d18aa251a57dc13115f525ee5e9892a929b31a449d41e983d224d24a4c5ab0b5a24fc4998247158d231e13e85cb011207d210ac41b083a231a108c211042a08344a64211929208444bd4b2587aa25724b4cbf512d125b6482896d06fe24fa482c38112070dec49e48f584662a9a45cc4731649030e01b80c2915723d44828902907f08ec5ef44958afa32f21f8c2e102920b6a1e6c5ed1ba20f342ae849507e11d5668987928a9f179c2a782e08c6b065465544938aba20ac2c185c487e30e944118482879b17b42ae862f0b860f3431085e30b0237441f88451106e12121f8c55d079a18842f185c30b02374441b8482879b15741e6849315dd0f362ae83f11632170c2be856b0b96117c6e8847b18fe102c6e8855d107e0f342fe86350e861b5445588850eaa28aa455c5fd18690f3644483cd068a22aa41fc27104f636323aac345113d0fc61f884931c250fc63aa8e1307e210a23aac55d0b8616042e58dd1084a108c241834d198a20dc0eb883e879b228445c8889079a1d541f34e15973e0d32709c55d15dd38460de81f287d30f3420783e89c1f01f434d4c1f84e206924aec367183e10da48cc21504222572488c2710b89243e2f185e70a0d24364878919121a083448849198422085448c4e0d841a24ca705c92d098624e2704c48308a2113255ec51318ed246e0de850d0bce0ad248bcabd19cd243e48789170436246a4f9c9f3188d381e00d811b1bc938162b38b929c07080c655822901060152700c4a50c5a170a6ffc08715cd300e45a8c029bfb11145094dfb822e31b26fcca3f001937de2b58b689beb080c5e4484d8bb218ac426476f919210743b747778832106c3bb47798832106c3bc4df381b200540e04df18b1a1712482c403080224126f7c61105791ede3db8bb09bdb158425b85569ba315742bf85c31ba217124c7c4ad0ada14644c74d43828a04fc6684b5d85fa350c6828b5d148d37ae1668b5a9bd3013c1154de78be22a726f1c30116b5378617e83229bbf2e646884af180222bc26eec1a11baf159c26d4dd3810e05d25d4cba904c92d5e1d98b568d97158c3654837829620da699c0790b6234ca63fc5f118fd37461328b0f148d320e2318c829b9f114422c811c94ab106452a40c1879e12ac1a284c506ce03026e5c03707e930861ea8c208a8315bc2a0469f8ac2080c16f82db0bce029c34f8558907b12dc41e4dc988b60fea59bc57d166d36fe1278b768ecb17843b2472b89d208f43954ce9873a33a26ddc59d0b420ecc3234db587460d826d8c52f198936be15f81bd03d936b65a78646976b14cc5da4da7811a12926d2c41f0c412fbe5f785b68b4709542d14da1802a02f2595c457165536761d58c609b2b0ccc1a84d5f80ce01bc1e24d57874235226a0c00f1a81354e0a780de9a9b00e400d834919e11a6e0c1820d0d35350600b83509a6708bc12f4d278ac21d6a692c4af0a46136a691c1411b95206e050881a9a37021c0bd470589ce31ac34b87050a392d265a4835700161c9a61cc563187130be2af8c2e9a3312bc6994d0794be07aa67fc565044933e6228847108912aae2fb8aaa950301e4540804099ef196464a4cf180720692667c5870a1133361f8862e998f115457746b98ae21ae2661c56f0f1a10ec1bd85b2997b12dc2844caf9a8216042aa4c9d84da32aa61cc27b0a5e171235ccbc10d721bec175871f187131e616f813f16ed1ae669186b917812f5654882cd0a6206a44ee81ec8dff12ac37f870917aa131a5dfc40f177e292a62bcde50142006a0ffc20503fe0032629c13f011a29f2620c24b00e530f61d08cc300aa004c0188cab06e51ee604484990f7130ee2a88cfe985f12c42ab4c178afe171260ac453195d2ffe25b8b6896b3178c2f0811716b22e024c9c45513252dae22d8b6a97f3106462b4bef97de185a5eac18f032a07dc1124bcf8afe2e1a5e5c56504ea17125e1c05504552efe5cb872e977b159c64e84de97772da41018ca496d315845b44bb9846a2f5241ec55d1079181622a8604975f159c68c48d18ace23425d6c45317592ea63048cce84e71b9c006426384e6098c0394b8b8c0e190c12a8d0496f71834295862096ef023454640b18c8a093c05882df014e04725b1c4211971059e2c5816696bb0c8c5abc24918112d3e182830300e524764b2891d01ca261a524c46314912c46034806b0b452a86036806f0b452a6e2b18a678bde1b9a529c2b7038a0af2520c0d3057128c62f085e30155265613485830b91207e2b1852f0bde26540d082711b42136c258881e944f12bc4fbc611037a33d24f8c4b3069213624f5c4e109b612cc1a749c18ac60d2c4e049db8bce177c15b49cd820e2b8c0f8481f8dce207a280c5010bd5266e308850c932b158c2f78a9d13291f866ed87e0932b17bc2b186e7001a12c42978b9f0ab22e1c127858109b2136c0d186e7001a15641a7832d02a610c44ca87c9011a172a4cac1d704fa2adc0a281410fb626364c389b5080a27124c1c04903e525fe0b287c88fc3116c4ef87e10035234625a819d09b52336236846511a121b600d81131bc9219e4058ca7103121362c185569087103c437484186920f641fd483d8afa155a41bc15105b920ce50c850a905f2d2c1b9482b848609242ab482380ce33da40fc7c90fa6) (ReplayFast.packedGroup 6 0x197c535893a8e0b0064632869192761014201866f92862504328c3b30c82298a261c50318c906be27481ae820f100c0838940864f0b1449a41e381162b2a0eec1cf1265065e0e681d512661a844a24103801600960e88934801707a44a28087125e1c140058941020a2b8c012893b1c3a28345738931002600744968e0b030a078a012c00b1282130c4a18ae312721c1449781e9128a021c274832707360d5c35d8a69150624c41278025125205045658b77075a240c49f4025801625042618dc080171c1449781e9128a021c3378939001624fc1d3865112760c9c01289311886093c49b8b3d1596250c494839b052a1caa012c92f0ca224ec382800b127e021c012806d04aa24dc081840312520ffc06f881b12860a444958b1f062e1a42012c3a7167a2b2c0cb400b8cde1c140f48945010e002c49d83b11c3a24c40128073159605140cbc9290802250a012c705125e07a44a28249126601f42d881dd030a08dc49c892d1c160094106825d191e065a328c92f0e0a3874498818503d22514337808702062b9c025892d1c16004c00e81e398ca138c541868f0ca224d40cb81e31c191c16382866f820600b4337470583d2251449789471c2607743824e1383d225142d68e128e0b24b470587049c43079449a4e1f86c60cb449c4e1d8762021c127807315960514494894308022504506801319c52a1627484e712762a144a34d4992520ab449b465f8cbe021c485465f83060654281893b09e62514271807500d6007c0208b410cba197c49e869901161944499820d03f6065c29b8d491c151f1605187c49c3703644944be9845e2fa270cc40515a529fe09d8137125224ac53f80098012242a704c1510c82154470484849be724d40e2892c9a37077449640fb81f62502609c0f51269017e02f8061071e0e341c88393127624f44a18947174e2d5c1c3893281f703ec49a4bdb865624ea4bdc33117b51ee649a82a31251130e5718939020a126c0a28d1b182624ec04387b9127e2b9c49684c312f5304e5808a91085d25ee0f489448d9b0604118807d07660eb44a1893d071e1b3435d8a8714d219b40d5813b026e0a444948a7f12551b3619486cd11eb0d5c2748944801324cc03e801f008219745398009125e08c40c088830356251c14883b3075a250c49e8c13027604dc4bd8928801324cc03e801f0082199c368865d0d6a0e2c00484e3197a251c1d98943080a0ffc494894101ee37cc40d82ad125624dc09a88f480130e2c03e8aaf127a0eb44a385af00120eea70bc08717d6242c00f8ca29b8f007c5a04ad381c224a2535cb031b8127f619089348d9b0ca41ca83570d9a251c27581d5125d1b363668a6b125205044fe4a6b810e100c202894112860414571849b15a6284c214845b172927f604380f301b6206c06f8073001e24ac148824904aa093c12989fd126624dc498892f127e01f40c28a6a8d9b01bc1d9894307fe10144a08929020a036c0078a0c89870c9c1c78e171b8e130c49985b10d9a13a449782531c320eb44814e19810e2b2c0398929195b05146e04ca380f60102637c233126d1b3665183568207040c49a400b810e0e3c656800b065224f470b83ad18de13a4497825300e604c40a28143128624dc24486cd1c2531be043838f08060ffc4948943028203cc40d807316ae2c0c4958253126624dc09a892f00fa31ba656ccad1c2f251c3508e12995b021c1c78cad06ae13a420183ff125e24a44a1825302822852656c087071e1aec5438a690d9e385c6e38933195a330270bca870d9e0e3c1d9894309123304709c9331b8f078c49a4cc180fa16c41dd4cad8912250c0a28073045a093c1298931125e061427481ac88cf093c1d6855119820dcc1ba801908823234104425d841a0972192c2a31269002638d8aaf001224f423383251285328e6e3851c9773035415b4575853a24d2110c2d50c6201ac126822119660a0429b85950b5215d44a346a991061aa2598c4eb073a2a1c54483571617002c634488380fa08fc674471592621c1e16c892a8d8708c4393867114c205fc0c286ed041624c42bb82d90a6e0b545124335875216b4273823117ba24c454186970d6615dc29b83348d53242c0eec1dd126915e650c893a870f138c0a283af0a0624bc1188387167a01cc49f808712160cac2a1c38d0cd10e1e281892f0462138c1278589126206143938a09127e0e34195ca191279001e4948bed000d0c961c783870e2a2a1c1ab832500160c9c1958938870f0eac09882350b5e01f41c785770af614dc318838706ae2a1c36783bb090e34344418017125604d40998937125209441568073195a05ac06c4387864a3432195c2350b5e0e3c6ce8d0d088a14dc4958135026624dc494832b125e13ac2bb8b0b03590cae156820f95f624d2004c329127a0c9c49c8009000a08d42d7807d071e19cc03286d10d661a141dd8487041e15e4318832b128636744418433021e24aa195c07d0b5e0eec11a848912822b8c553890a841f0ca4193832b001601f41c783870d861c1c2a1820f019d1a863508bb90d4208d42d7807d19451a8627282350b5e01f41c786a50d421aa454386f70da22f5c598857b07760c9419484650a6e24f46868942997b24cc11a807d19d224bc65e8d13838a24d265ec933046a16bc03e892d003e010433286a704ba))) (q (ReplayFast.packedGroup 6 0x40c325890a80cb002c03c807300ea0e4c49b80a11256029405180630122005c474863d0c8217ac4a18137029a24f41cb8064829b15341b9406580ca1a14673407986ae009449780a11256029403d8505127e251c1d183a5074224ec4a1844f127a13ac21a8103121601e4499814d112d0d5e1c9893706ae24d414f8afa86af0e2c012892f014224ac03180650ce219b43428a69150e19e44a3867b075224ec2758b0b07160d5a33dc0a11256018c1c58025125e01943428679128e19b45438091127a339c4a183af127613ac556467981220ecc1d6823c8cef04d40318091002e06146498a83021e0e543478433127a1a341bc853703f919a6632893a8a0b002c03a807b00e60e9c49f439381420bac05182dc864b0e4c1ce893f13f224ea012c325004913f600f8aa6832f0e740cb890b197a073c32784e51289009605280a3002a23a40e080251276130e27e85050bd5009647480a5014600540e084fb128e138c050892b00c60d542618025121619dc334813712860eac1d2893d127e04c465e4677873a024403d893f07420e9449e89430652245c1ab466991d213ec012890b128e0e74271864e898723a405280a3002a070427d8947001601cc261890b032e022449f44c3801601cc03a88e9014a028c00a81c109f6251c1ce84e3014224ac03184c30c9d19364a28501839224b2261c00b00e604dc4a18beb03cf302465e4063802a23a411681e70a02251c32681c100c624a405180a509f5018e11680630a02251c00a81e70c9a07042c8858f0986197c49d46639c2e24b232fc00b080a250c201848309362502326c1e7120624cc1198c8e826324ec0e081c309c604c44968dc71215130e0f384c30a02251a261c0170985140628081e680c7079c03189470a0308d4542423d9286339c49e4063847a0ec41d9893b1286018c202892880c700540f3822d00c6070414580a1055a0b72031c23d076224ec1d6893d06520ecc4a181e700c6024400b800f11d2138c1ab86b70d02376c67384fb015224aa11ec22d001601cc0f38017001e00544748ddb047a13ec0e085a10b4e09f41858c6f126513ee27d8500847b005c0078ddb03ce08b400a800b014a0f7c0548929047a140c49d82dd080a2bac4a1423d8382351c2d341e7925e08f411889371266079c6064369928608de3208e0907be12120f3c92f047e251c1d6893d076224ec19483b3128608dc4988231126608f449b80630122005c0078ddb05b224ac21a8ce70d061a2454386c106d214dc659892d0302193400f890b03ce23d2287c643097f177c2aa4469827a2bec14f8936871b139c11f81ad0d2e1b44359846885db00540058ad309c60bb40db892e85db0bb41c643c7811601ca1c6c23f072601ec0bf872685db04ec09c8943126e0ebc60642a3838624b214dc393048219b20f4c249151905362b583551c42142a098c1e70e01025e498803f841a2982005c097127e002c1c6893d029a15e2005c097127e01ec0f4803f125e04c40058143121624dc11e866880f701ec0a841e989c6053449d806f06c105366568e0a812f025c0a8414983d2242a04bc1491c16025c4a2806f00ce05341e38acb15b2251a0a6c03f125e0a54151867b14d200fc4978295012e2514098850f00fe01e449681db1265025e01f892f028204fc0a18929125624dc14a8097054619e427a80030cc6010a04bc09700f224cc0378067078e2b2c4a384a3097d025e176803f125e04c404b893b09d22d2411e8149828624da04bc03f125e0bb409888e9012e0f1c5658947028624dc0a4892919c6005c14d8934829308f414a865509c6301204bca19127a05144a182ed00de025c5378704812f00fc49781310cba198433f8c11126e05340a489291256025c62e42ed828a250c1cd893b072e0caa01fc131007e040c0a281431216250c49b83c7128e24d40e581c5126624b403c8233003e2cb4176446b8c5a172a176c93f05da24ec1cd8aa685db140c6da403f950a00fc12dc07902a3040c485403f9c1624d40e88151126e08cc4858a750cca1a9c0a289430cc200fc0e2892d160a19fc33b8ae3128e0bb412d8405041a24ec4f7893082a300fc0a68151125224ec57189470cbe2f8a176c131028204fc0a182a3125224ac04b893705da043c235866c82a305340a88dc112512c1632e8a7518851cae11a872a94eb2a1403c8044807f344c496803f15090a8e0a0813f125229d4495403f804a242c00f829100f224d41518929007e2c12647c575126d2cb61c88aa6878f0f1c565c14117d90f1e5ed83c7128a05040a281431252250c49b8935191e079456582410c6604c403786730d6610142bd8b2d12750f1e098806f00ce2b8c497823f09ce05044948bed028a050c4a189370c660a540d886550d2e01ec359893f0af6128c2d483c69c1705044944bdb873a0e645ed4c8f80de019c2d481e5126616bc56b893e95c7050c5714c43804a242a571c02515c52c1609f892a95c7242c49b8241026224d40e581c5028a24cc496894300f2007c1cf8aa6959701e44994a85920624ca535cbdf1289240e0e589348e5716b412f470595ee24e219ac07317ba08b41288247126224bc4998185150a06b434b86b3160a14ec19a893c88d308fc1c583af07460ea42bd8943127e24f403d854308d20eea32fc18d1262061c49687050a06) (q (ReplayFast.packedGroup 6 0x79c4a34237875637f20fec44506e1001653c86730e420a4435e80050382138c38d41d1821a250c59e893e821f002c03a807b00e60e9449f410d804a24a403c810b880a24ea032c079127600944948dc1021a24dc157823d046e07f44a381d1004a042c51880791276005c007864100ca0e541c7893d127e2f4c28685bd1876097a032c1fd128e043449b8641055e24cc032800b04b608f40398025125204cc03180910cd61a04087843305250436157893303a224bc0128929052a0432157c1fd128e002c12483c7047b07f44a38025125201e411e893a846f07f44a38025125201e449d8237047b0ecc6e0423780f224ec01289290016042c0fe89471266019411e81d1125e0a5449b8dc100e6005c0078c631bb608dc170425f9bb60b8211ec933021a24dc0fe8947004a24a403c8690821b019412d810d00f224ec005823c80cb096c0fe894703a224bc0128929026601e449d80630122005c005807104aa093c49b8931052a0194157810f07360e542198943127a0de42cb848483fb07444978025125204cc03c893b00c613ac1ce81fd04be24cc12d82f3052a10f449b425f83fa01c403c893b03a224bc0128929026602440058243048e24c449b8295080a100c54582f312862504347807b0d0224fc597810e83fb01e449d80251252002c0fe807912760e740e8892f004a24a409980630ce229a417983df1266097c634890b086b000c066872087bf009449481d1125e24d403c893b073a04cc031867114d213ac0eb8c6b12590bce03c893b073a0094494813300c60744497822189d619520fec07500f601cc49f83a51b81074603c893b004a24a400581d100f6096c49f8933048a2b0c6e041d184420094494813300f224ec03181fd128e24d40e981d1128a242c272864e83fb0094494810b03fa01e449d80150016094c0e0828b080a02ac201894307be25041d9849b08f9088603c893b00160e741c78947127e094c5bb41fd83fa29aa086c0791276009449481330122018c2018941080a250c53c80e30ce21a54335868105e6088408642af80f224ec0128929026602440318403128210144a18a7901c619c434a866b0d022c545728221823e0c5c56841fd821601e449d80250016144c0fe8253044208f61c5838f17d601ca110c02500f2042c28981fd04a614142718025125204cc03c893b00c624d40e8864f121507f6518890f0a0e17940554079804a24a403188e903fa0abc2718435044224bc28184f7128e2514277892b026613e433886a70dda01e449b8903126616b439582ef0af501e60128929086a23a41578221125e13bc495813300c613e433886ed0cd61a0427b89450a06251c2718091002e003c00589491bb6130c1ef810f0af615dc03c8537143e18c4242823c89f30abc110892f0376002c03a807b00e60e8c49f44ef814e02a42614221804a24a400b822102762bf44a14221802e009449481fd052a24dc03182af09c610d421e8291001624d4277893306362b1c49f807b062a324c49882d90e4e19c40c086ed125a08841ad44ef89de0ec458344ef84b610d415784e3004a24a40fe8295126e251c3618947002e16bc4fc893e887b091c12689331262096c6494435802e0e2c1ad4393926e2f744984369804a24a40058b0f011e24dc5598295125d0d761bd8c5912790c9616c8930855f005c1af41fd802e0d7c58383af12860094494838b02760e8c49f807b00c619cc36886710dda29a41d8894709c607f44a284f7036224ba0fec5ab077611942bd40df81be010207acb3901bf000c0d540a3920624ba03cc3af0752250c21a893c80cb1a0c5448185052a06aa012c01700f2251c0518669126a03d40128079128e094c4978065049e24c455c82910016037a032c02500f2251c129892f014224ac1278931030a0924499825b00ca01c40318091002e1a3c544868d0d0219b40fe810f072a14dc15740a3804a01e44a38253125e093c4988185049224cc12d8255126e01c4050892b014a028c03188e909c613e449d86770d0e06b203cc02500f224cc1218245126224bc192868f06ba138c541435d864a1a3c0128079126609144978243126206144a6802500e20d72192c0a11256009403c8933048624c4122892f030a019403880630122005c346868103fa043c29b853b055f10cc1bc893c80f30abc49d8079125e0094038801703760d8a157c079125e0284495802504a224dc125893104b6019403480630122002c1ce867114e21a9c08f82af062e2c7449a42af84b61a6c395864c84bf096c2758c811a3505360108e1e80f3005c192825b00ca018c336802500e2005c1ad8b3112750196012807100d2028449580a50146018c00b805d00c204dc09a8943126e2c0c0818251128e242c497806519d224ea032c00b11d20cd42778944804b005c03c802506b624ea012c065128e002c03c8073004a24bc0318075020633a448540658142029405188e9087a01942a785ea80cb019403c814d0b4a16a400580a101460e4c49b843d0a9a24f403980751256018c04882af05c20c5418b8a391266097c351868119ce0da20a6c8e90142028c052843d0a9a24f427184f9029a24ea2a6c55105c110f60328079072624dc05280a3002e23a417a84e309f224ec0a6837312790d5e21e862e829b002c03c807300ea00944978063072a) (ReplayFast.packedGroup 6 0x6ec45940158016005449f8a7d127a018c02e893a80c7005449f800b1589017600a893f00160174560894280bb0e5400a893f0002096c081890b00ba25140488947046a018c553801f0a01018e081890b000a002c087813d027624dc494806301b21974071804480bb0004081890b001601cc1d3894709ca08d4558803b807624d200ac00104ae002c5ef894500e6005408a893b0d42251c06783b30382250c20287b8802b040c48589450002096c002800b00ba24ec28183af0752251c4a1893d037a06dc070801502190176271838b0206242c00085b104b6002c3508947075a164449e8aaf0d762a1c35e86a70d9e199c6608045090e038c0bd83171a660984498820b145d010e117825c807711a400ac13b12510006499807f0146000400584e709d2251c49d824914ed000600a89470206242c005803b125e08fc03c8ab700e624c40008247150624dc539865d008a038c02e892902720a545ed86548077029c00a89470206242c002800b1566037c49d807b127e0e8449e832917ae1af433381bd038624b400f80a9008600ec08dc0e301b101ee03d80a90545037e1c58245000a002c56383af07520d6449f8943127a037c00e801b037e0bb206fc103121609140058ac7127e16ac03d88e919460dec33286670cc224e434586d10a3e14741dd86130982121c244834d12820fbc21784c301ee24a409d8aa7053608ec49b82d51261029e05380a28153040c485801f000a002c5a0893d0756250c20287b91c31029e00a89470206242c005823f00f22adc039893100022a0c539865d014e24ec1ce864a814f040c485814d008101e611f81031216002c038838b00f2192c49d8ac7075e0ea449f8943127a16ac2a1838d026e04f40c2892b064a24da03cc1031216019401d40158206242c0058015049224fc039807b07160ec41d683b3127624f44a18aaf0d762a1c5348b41003e24b40e1892f18222a0c03c89371262165416c82d5196501e6081890b001630440d7893705220c7c18a4009927624bc03c892d0012251c44186a1015101e6118807b0716001400586a9128e0ecc4a18079169219c438784e914d219744a28e190522037c0534079827601e4494400984ae01c400586cd0011033e12b89470766250c0bf807b0716061c0c6892d1262083406780710016043c53f4115926616c412d83b10752251c49e8115030e06344968be7126104561d4893d075e250c1d8894704b600140e0810f021a310a087c13b027a3522086c23507162a9c5fa801d065a006a083c0050016100c49482ad01c1001e4948139000d03ee4ff893881db12c426f4091928a01fc49980911269034606d89288123041c4a0808d04b616f41d380d101f624c432e869901da24bc1298090820f02342de83a715ad03ee081890b000a002c205804501c6036c5f640ed800a29cc5418ab909c60a445708929052a24dc12a85a10a6e2ba2068c00b1b7d024600584f3188207242d08931125a14dc0fd407f9c42251203cc00500160ffc07d80da8077096c499807b127e002c01d8001158e24ec49480911252096c499807b127e002c01d8001158e24ec03a8079163e370203cc25b13fa24ca000c90b00020196609805d800a002c06d400184b624cc03d893f001624a449a83210002038c53d8bec8003096c4998245125e091c49b82950492251c273824312622a0c539865d0d2613d402e80d10002010a031c69900ca018c49840658732077412d806513ba0ab4494870f02661c1a032c6b509c613dc556893a80c714ec0ee81fb0a0100960058c4112621994353865d0dee01cc559825304a224cc4a3893704b616b41cc8b470e560bc441f4015811e07a2002c01700f224ec032892b000a0e2c1cd8395128607f449e4005800a24bc086894300f224ec01289290016100c4a0806300f6096c087893f126601c424c83690492090c23e8947126213ac0d986bf0029018e03c893b004a24a42018941000a24bc086894300ca24ac0318139126e040c24d86511216251c03f8b3d127e220c4998c09063e03b4048c107126901fe24d806900e2298c5098303022a3402031c025125200144978091019a01fc49b80791276018c33686610236001449780651256018c6498324823713a402280a982922512048c07f126e01e449d80251252100c4a0810d12860244328894680ff01e449d8025125200144978063052a19b43308a89015213a44a2807f01be029c49640a980c6001432a892e814f07844854091800a24bc03c893b00c6088200ac065125601e449d8433088a2a9449e4005800a092c4988063048a24cc12d80251252094449b81390ce61b04129894700e204344a18065125601e449d84031282126c11b8a13127a10cc552400583a204344a1810f00f224ec012892900c600140658015032e251a00ac02512520014065810d1286043c032892b0152029c03c893b00c6005400588e909f60ecc0e0870f00e6197432f86410c1e294c331400582a201e449d80251252100c4a081d1021a250c08780651256018c0488015000a04e449b849b046e24f432881e700d604c408d847a826304344a1849b00ca24ac05480a7002a002c474863f0bd604c40e08abf064e05ea098c94700f224ec0e8810d1286043c00a84f1128a15d435081311265079e03c893b004a24a420189410ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x962b082030ab1007e2f385df056900562b381a11a31002e12a8c0a801309242e08280800f32c445a88b7118100162ce85a5075a1562001c77312c900060018001011624cc1198937046a251c118892f00ca24a4002893b020e10143374005800608cc49b822f126208d44a38231125e15d44f740038002000c02f8bea80070194494800b1286042c0058007000624bc00280090002022c4998935053a0c742ea81c5125a2fac071807505a6074c132894513de16c404b400b800e000c49780050012000403281031216022c4998935053a0c740e2892d17d62fb40718075093629940bb89470b5e00fc49882d5197a264c511893a8013040c4858065125224d414e8001063a022c5f58133027624ac4a182d714ca002402e89468013000403289290276250c099892b11d22c0459f84c2800b002c00a865d0d32019449481331256001c001892f001224cc16c89311be6060c5f440038206242c001892d0302000403a8007000a197453981ab003e1a64004893317d224c40d6806512520b6401e81331255007e001892d0302001432e8a730356000403a80790e1d0016001892d0206242c00f8024800700140018a89000201d403d866c800700040328929000a2fac01d865d0086040c4858003194500ee003806512520014000807514e61c3c03c813315721c52002c007000a0c7449a4005801224cc003806512520004081890b001604cc09d892b12862fac00a865d14e6001449d8883128e29941488ab906490016000806512522fac09d8943026624ac035800500760d7449c403b80720cb400d817f035a138c23f4015800201d408180451215002e00080750206242c387865d0089001e0008007000201d4081890b00ca24a449b81390cda2a24387865d001624bc14a80f48017002c0328929126e04e4081890b000201d4387865d002a24e401d801d003e24b40c3800100d2040c48580050382138c00d87ef065a24f4558893a8077019449489370272000403a870f0cba00ea00ac0010206242c0308bea801724dc0058015125d00ee081890b004b000403a8040802b01944948139000201d4081890b0e1e1974012801500c224e2012cbeb0001005603289290272040c485800100ea0014474893505320a9400a84fd125900560c3897a8017019449489370272000403a810300c6242a004c08b0001001e04589328003002449d807f00020ebc01d89428003002449d8001002a24bc03f80a3125204e449b8007001604ec4a18b03128e0cd44a28025127e16bc5ee89310462096c04886650d4e097449a81df1259028e012893f001224ec0008015125e08c4002800b01c20a44048865d14e606c42718ba708fe241449c4091804a24fc004893b0206242c030870480ff001c0008015125e08c4081890b04b601fc49c8021154d01fe004893b065a002449d835b004a24fc00380091276000400a892f04b60ec44a385af06be138c03f86c3126d01860108ca2804b001c004893b0002005449782310206242c12d800b07460094039824f126201843368c930cc2138c59d80fa80c30094004893b0746002c039825500c10096004893b0122009449e8947001224ec1d1800b014601845ee89310a7600544978185000208c415d8a828147002449d83a3000e000400a892f0462096c00580a3192601fc1c940a3801224ec048c4e31b6901fe0038001002a24bc11881031216096c002800b0e4e19540018291052a1c8408d892880c324dc1d1800b027a250c5808a09093a29642414025801215e2003c0091276001c4a383990655001e00380251285001e0008015125e08c412d8103121601940308007126e002c1c8839f072e24fc4a3893d04aa29f2030c38b001224ec0058bdb128e01844a18391072e24fc49e8a7d174e162456b406197b6251c012c061001224ec000825b070e3012004c0050016002403080251826036a03cc291000a002c07180c91c350026004893f0206242c000825b002a24bc11880790c9501ee07180050016032c068407989d613a40488946804b24a40008015125e08c4081890b04b600944a384eb073a1c9c21a8654804b002449f8001002a24bc081890b01220e9c3918be1128500261aa8001002a24bc081890b0016220c0048947004a337449840638e1e19b4553865d1512000c0228043819a06aa012c015125e040c485800104620e3c12d864b09d225142718883128e0d540048025126e09540218063164224a2031c005001623a4099813b1256250c33a85b90c5e049c21f811c808700544978185071e040c48580010462096c002800b0e1e19b432e8a89008a06ac07180cd01a1009600a892f030a0e3c081890b000208c412d800500160094387866d0cba2a2402281ab01c60a5406840258206242c0008015125e08c412d8005001604e44948025035629cc32e804501c6036a012c13912520a4410740158002095c081890b002a094c4a38043127e009402eccbd127500965ef80150002092c498822d04b6040c485894500ba06ec4968ba70049017600f820d03061a740204043802a092c4988253128e000412d810312162f7c4a285ad1a2624b453680430a6e14ec352893d0cc2355c59d8938804b061c000810312160054125893104a6251c1168071000a24f429d8025167624e401c801b065a0ccc49d855b09ca) (q (ReplayFast.packedGroup 6 0x1b1a141c57501821ff4141853d0ed6366c3b4453d8ffa201420d8c490ffd0a0e22c860d189a0a0c23a8b51085a14f2060c7f70fc603042ba40af815e1d42060c8030a8603043fe85790ffa10a407f8c8b0a2615122bdc1171a8d15e651d82d10a26282c20585458a8a1fea060c0c10a8515261858b7f0a92291a060c7fd1b22349c40080c10ff211c466a8bcd0dc108b6230822c8a87150c2bd87db0af1154e1e0834d118213ec2a988a68af71f6c457889f115a15ec3788d388af717e42078b528aeb0b9c3c045438aea1ff46b0840f0bf215442a182e71a2d15d63fe85750af320142bbccf71b2515d60b181ae89fb14cc27e455b88e233e436f844a8ab3183c11a451d8a3614722a2c34517321bbc38f8cdb19de03d2125c345049617342e785450989154e1dc89d08aa33764688454f8836147211ac3010469153642c851b10b5150e43d851b10f90c7e2b2831e8a7f12dc1528a03129d143e2ae857f0b8613a42878555161e177c073453b8c1e317c5878642886f144c0fc43cf911a2212060c367068a0f3c06085131916102c65386d90da61c24371843b19de10da060c34506ce03046778ba28a3f183462581470c8e09540ab451d9bb2356a288cb271a6914163068c888a0720143fb87ff026e07743fe40258406329401245018bd2181227ecc8b1a0631f227dc88f068a22ba27cc60708a6107c27bc471077613ca27ac58f17fd13ce238864289e30d1443744ef846e1552186c30d0b2e1912274c55d182d119e6b485d70bc20bf408a864919b233442288467088d139e39280f489cb163c62544c38f8a036a11fc5150d7101de11f807689332eac00640a7883602bc053448d88a62e5223fc47f02e512262b685108907146424144858ace379a241c5f70ada084223fc5670eb511f620c8c1b1a790fa664a865907d111de22b84a4806f00dc30544738ac22e145c444698f121eba222c3d713c5110e23b8c14887b163c5d444359aa62bb468243fd88b60ff2219c56d07230e442d94393904a0e4c40c44218fb6271a208c9a5134e0dec4d443df939216bc4d143c986ce26421e3c4ad0ada25721ddc64703d212921d9c53118ed0d0e1858b7f0686191203ec5f70ada0fac1d48aab04221cd434d865700fa16ca1d4c5f7131d0e7601283ad16d10e6e12b863487330efc2e3439784061aba03bc07719d10e4e236883087230dec29f42db85fa0b6a1c7c9e113d235d21c6c0070a6a271a1c5c4711895025e04b875c870f2464000437991c6239428a88de814f0d1436d80a686d3178c2f3850886bb17f4231863886b70ee42db4359834209c4151cb55063a0a8c11543398eaa205a061ca2901850cde3af8791015e205219acd8510090cce258832b8a623772194cd4107f50c9e62a8446864b32ec3cf405d88c20ee402e4321919a2352059c0b30172006a0f4c08d03d10c7e2998910863b158c6db43158bfe370a17ac08518790bce2ae8cae83f307e452c429380da0a4a047c53319950026047800885e30afc6f142ed84ea33fa16ac3ad18750b3e3098602857715943f342af88a62dc2156c55f16310a962ae8b36854702145a140b1861a02c209ac28b0fa9025609a8094853702dc3ab429386063072142c45b1b1106be0d7841084c30cb419b83fa84bf02045a1425d8102326212dc457083e129205ac0bb016a12ea0eec4a90a2e103c0ee424b868a10646ef4247883a34ec246424588ca1ce211ec5651bcd08ee2f485e11ad2110c5104235857e04f20ddcbcb03760322117c607067508b654c8c948453182464381c518e108862fc8bf8843f10845b5421197e2185a107c2bd10360b72106c1bd1af907f600b835083f7109466541e9874e002a0f3c417079107861a281dd9b2635c426241d38ace09b46c741d1830a277416d41cd839a01cc23c8dac839b11dc58d41bb874e36e4046800a836715642aa824f0b4906c610f85b2835f105c207876281ff0a1407f8884809b0134108894a835b081c0c941ab8a6206a20cbc56309b5061e0f5818584a207020bfc2fd027b04f46b440ed8abe03b20a8c4a70b9a309c2ab414d803e14220a4c5bb0c5d051e30684730b32190a09ec32316ae1912026c04d042225e410d898082770ce41ad41378ffa04ce1a287f6826314ac63b412f8f16203c0578758823715bc0c741158c1a191a087c035006204ba086cac905ea0b6a04dc09b023900be0178db28217118c61a4107875a3182081c8cd11b103ee2b08203045103d61dc85b281d714b42ae8b6700722c62074c565033e35e2073c57f0c89037e1ec89f681a3157459b883d1406154a067c2691be1032e2be8bfe8193159413a85ca8153160c58640a7868a1312051c5291795005e00b8013017902860578786812f204c057878e80ff1ddc3b740798756301a030c0910ea2018403f807a80c301e4030409182460242030c061035210ba048c09b027e047203fc2b3039a0c8a03cc13f02d20acc08e807905162f2415b83230496175c24f862f04da327a03dc91d00f62564075891480f703a4073891280f306345e4406180f201841594079828e028403087a880cb09d41914063835236f4030c1cf0645017e2b283c480bb0d9c1678c20808b15745c38d950aa9010e2b384de8083103c6c9403f85d61ec201ec5611bda08942b58c3680772e0430288371a6d) (ReplayFast.packedGroup 6 0x3e415e4307860e0c2403943698c56172a1aac45b0bca02d41fb42ff881e221a15ccdcb07ed053604583bf08d6369a06ac5f508c628b2063c62d0b8902e601c89d4807f184c01f857907b6053417f803f192a1cb428988070812031c0de861101720da4284850b06aa101c2f28a19077a170c3168565088e373205cc6110ad61ec4175820e807f0f6c0a680c7007e102c20780b90fed00fe1ed814d018e144c01f82c5037a18441b4850b06aa0ae41de83af01ee380201fc3db029a201c01f80d4881306f422f87ad0ad6142c1d7835487fb103c44840b9858a06f430883850a2602e21aac1bd0c220da4284850b0bb204ea17fc513057e09ec6d78e111bfe0afc289827b1c2236bc01581bd0c220e1406a8159009212ec17f8ccf00e505360de86110a26161462685090a1612e457e40c7837a05344038d2b0a26031c3fd414d837a0b1440387fb0a26053201fc56b007d031e525872d0dba279c2fa8713062a1194175856b06d2142c1aa8def018e102206ac2c5037a18442898abb12360acc1b483b101aa162403987170092384205cc0df16c6031405c84bb13ee0cb44cd43db9b0a1ff2110c46504410f6622884f6870b0a2c520420f850e083a0a6c6110e2609742b582eb02990cd617b82bf19d9097623284130f59087610e83350ff90876401837f01ce1cdc37a872f0d8a09743fe831907b60ca42fa83d902d21fec1dc8bef043a0e141b28a4314221fe21ecc1690ff60f641fe850309150ff622f83df88c6316c3e043db865205a43ed851d0fed0f661dc87c2879f0f7c4df439b879e26fa12ec80304ba0dfc3fe80e70e6a195c397870b100217d4661425d8ffa0dfc07387350cae09741bf87fd01ce0e6c3ff425d84062ffc01e856b1ac627b412b82eb072e0b7c018825c87371cd432b872f0df615c45e0839b1ac50f1e5f9888486331ff41bf8319066a1f8c4018a970e5a279c6ba856b05de17ec64b8bb11b221ffc5ff880086ff010440343198082217442c88530a9a17d442582e50f760dfc18c821086ff15ac2b8856f10aa2ffc42b433b8afa2e3a123cd53130d04761b7855481cf17e430b405d8b22164c039404180ba0104303833b048d01f62bf855d01ce1ab42f185df09de0b72020c805048e0174020807d023a08b4194cc290f0104762f8845701822eac6978d4302d2026e4f1811d01360ca203ec05d00822d843fc804100ba091c17e80651a861594595823d04ea29641bf807d11422a3c0ca822b010233f21bfc05d00821594595807d113d091e12387e2845b08f4116424780ba01046c8823d0ae908b62f8845b093101f6209822c80bb0dfc179837f00ba01f43c08c2905fa04f61658b5a80fb200c1bf83c705fa1d443fe8335100a30a403e860d022a13d4322845f100215ac12384ab0ff6030459287f880fb0dfc3fe8335100a1ffc09e8195062e09b403e83d5995620021e4cdbb0c890f1e02e878086ff1f8c02e857486a318b4115426380d2094c02581ee824701ac037817280bb010402e8263078a0bf422d816902ca05541a8812319a2288416f85e319be19121a8c3f70bc214f2131c05d05e60d42088c11104c50d4602e816902c210ba1a1c34306a20df41bd895086a326bc1c08952868725544dd837f136103be23a864680bb1f8c4018d9106a2010402e83c10ffa03bc50582d1078203bc6458de70ac20d0a1e2cbfb14850d0e28987fb077220046ac849109561bbc37986fb0e16195c29584c508661ffa077c4230816379c2b0860708b61fec3a883b9100212ac69c86ef0de21c2c33e83430f9e033407780ad08860e946e283c90ff10d4640187e300ba01041e28d9108be010420f84f91bce15843fc880107aa0f1c5bd87fe80bb1f8c6c88803008214fc0b180b70be2110c2cc840b16d60ff42f085e907b60f641a08af106a225ec01980fb0a06229c44e805d1179166640281630ffa146c2cc444388b6045c521844308e633ca2ccc5450ff514fe3f1853f1b2115e64028553882e1d4229fc80300821ff429f88050ea20cd43fd841d0a8b186c39b86f51a7114fe22d85f10c5e15844028751066a20042fc89e509561e3439787350dca1c2c32b84330ffe147c22f847118421fe21e2c41f08b6099412d8da7074e0f121ddc60707760992281c4130ff50e964088d22827b201454787fe81bf179406f4041808204f4179c2cd16b904f63fb8041027a0bf452c850283bb09ec17e816503ba05545ac81670c89077617e816502aa059c29e8b8d0c92177c1d282f31bf104f60ee87db027914f617e8d7b1ad104f629e804105fa0b2c09e426784f2099a29ec1dd0862154c3fe853d0a3a229229ec3350495077602081dd02de06ba233cb33023a0a3c51a443782e201ca0eec0410ffa0bf40b481dd027b04f4306850283bb0b2c21680bf03ba0d34057813712d507763cf851d0f3903062388466808301043fb408381060162020c0c1008210da060c1dd008221fc43e8875018221cc12585130a2e21dc0fc855d0aca13f600687f283bb01040ee843789fa0302141c2e70f29077602080c10ffa1f6c6c888050ff6140c2b28437049501063f180c1008215d42f6853c80830304141887510fa0d1402081dd0da621dc371860d0b0a3134279845f10e2308429f887885070a0c2ba454383b6171a141c163050514f622c88811756))) (q (ReplayFast.packedGroup 6 0x47e13881a11bd21f22079c56506b103be0d082a28133177c04c403f807e03bc016845b0be2007c3098c8d174a0872077c02d002a144c00f803f005a184c10e8565165634545e580c90b0e1cca06bc3670ff1034e0068328816711c416b8646814b052c233409f810a09da01fc03f002a00b204ac169065101d66538820809314f43da403f8082007c309821d0bf2184c289804907fa1f6c0d786d702de01d4421856504e217142e5856b0b0e16241df8073012a07dc17f803f05de1dea04ac56507e2089411385dd110209da03ac6130fb606bc0b78843081e1b22024c01f005a159402488b110a601d443a82ef0e7e117c236889505ce34c43cb40758a262f2c064856b0b12097444f815d16ed01260168565003e144c02487cf0aee2244437838f0ad62442024c02d100e292c39b86f50e5e1c2c2b28513179603240dd856b0b0e16241db830f18f202340fb84910812063c451403f803e1f3a016c6c70651007e289803f0bde035c307801f005a12c42af82ad13e20d2c14485eb1742277a016c01f007e17bc0168567176600fc00f802d01ae144c0d0856709c20d2c4f888d105e20124309842f0f463452016c09501ae01d404f80490c1e0f2432281b9049e00b41714075803e00fc03a819b0346277c2f78513054d01d604f803f003e012406b8513037e025403a409f807e007c02480d70c26144c2b189c101de27c45d0842f0ab21e8c3f94049807e007c06b860f0c2601240d081a30336277c04f8349026a08d43f9409f8346183c2618289013d012600f80d70c1e00fc2f780b306960d241448049099a17ac4ef81b506162aea024c01f007e035c162851309b6012425d409f81a6027a049c5ef099e0fba00fc0d70c1e00fc2f78513003e12c42af8cc5055a2e84049828b0bd6029404fc30b14a5024e2f7850a805b206c639401f81ae0c2c01680d70c1e007c29d803f01de024c32283c9049e0a1c171881b14a502662f28471064e13ca04ac30b01ad024e01f80d7005a03bc00f853b0a260c2c03ac60f0c8e19141e482490372098c00780b915460d3a016c53b043e035c185803f01ae183c00f802d0a7615640d080f316be158c20b858b105e01d428981d706a62cf4323407581ae183c323861308561dcc01f8563082e162c31885ef052202641b08177023e26844d58965137a26d411c8095072a266440d814b0566261c0b381c7012604e403a807b14f102665f2809f0132276a016c0d7061600b207cc05113d500b6016853b01ae183c1e48645049e2dfa016c0d7007e144c2b184170b1600b418981670e2e0d4c044829c805b035c01f85130c1e191c5aa801f14522a8c06b803f0ac6144c0cb802d0bce105c079860f057a072c1a9804790462dda016c60f0c8e105c28988c713b6053c0b3401f807e035c01681a30c1e17bc00f82871651007e29d8047007e035c077802d03460c2c162860f0a26191c1e481f108e22c042e881b901f2007c3b2833f051103be077860f0a2603cc45c82ab00e500b601f80d70a7e14ec01641f18c1e0f2432281b9049207ca023c53b01ae00fc240821e805b183c0168281058a144c1c281f1008e2dca140c60f03720c2c1e4404981a60c2c4ed402d858a183c2f785131bba137411a802d03e207b4024828104920c44322402d8c1e06e41e482a9066200b2240c53f0ac6105c2c58513058a183c25c854d0af20c4c2408646897314fc2b184170b16144c162860f0a9a12e42bcc58b0a26059c38b89828a9b070c39983528a7f158c20b858b01e60b143078513032e231c2f3807306262ee229dc0d7007e347c2cd80150a762d7c5bf453b81ae00fc289860f065b06f41968c2c89ef30bc57f859506e10cb62578c71065a33d220bc5130b8614ec2e2429d83ea0a740f7434f89ba179c30782bd03720f22155c717077e0d4a016c2c5069e00b40f881f50372281a079c3110b1a317a06bc0d709ee00fc2f7851301e6087a153cbd9144d087e29f8802826b087c6ea40b38a26137427085e5096612d431680b307f503ce25780df17b227da06bc4f70556038c079854d1026205c28c8417101e00fc2898cc503460ab42af84b10bde18440de8d1f026a31c42b5832d0f620a9c14482eb01ae37ba155c03f01e60aac28c854d101e1d4c16281348a9b00fc28980f3055a0d042588ddd0a9a04d415f8bbf1b1904d628982ad0abe12c42f78611037a31c409a832d054d03ce079854d8a7e0aae27b880281e713dc01f85ef0a26184425781bd1a3e31c45888aa1076201cc2d1824901e60a1c15540f38a2606f416282b301e6384229fc5190ffd14f6174878e883b1de4465841d0ee1142e143897a8987068c0cd801a854f144c68c8ba10346006a06bc2a701ae130a155c6111542168c2618dee837f12bc3088513185a0d2c1a481be85330a64155810889ef184c01f881f0ac6144c1ac803f0c26207c3f9851304f630e438e81e906a5090e10482431a1d0fbe1f785ea89df34340c844c59046294218dc277044d0c3e175831b061e1ec225dc51309c2136c1a58b72861309ec1a941bf99ea06fc18440ef8c1e0c4c077403f8ffa00fc28b87fe89730c4c23c8646893309c4655446b8eea10643b6444385ee1c72204c5131796101e2c483db82ba01ca033c0670e8900a601483fa861317c44ef87d6856b2e5c3a140f9856a) (q (ReplayFast.packedGroup 6 0xd2c1a482070fc10c9e0768467074a17ec309844f1b620c9c30b44818abe113c14085ef0c26207c2338a9d074a17ec309861701da0c9e1a0848082ab157c14085ef064e18bc17e816502aa049c1ca8cd2864f119c1d285fb0c260a04193844f0c2e03b41a084b10abe34640d98071000a081c1f984818fb611ae39786d510ce0f8403a43f388b60d2c1a487a300360fcc089897c88cf0a04230c55f0e2111362268280889f0a04219844d82d2010a219c55f14ce0a021f6c55f14cd01d603a881287c31cd432b872f0d8a0f82193c4b101da157c2f7881f18ea15fc2aa8b4b064d0e2639b86f5083234e2090c72f0daa1b141f6812108660e22224c2fd00f910ce1dc87fa82cf05740b343a982e202a2140c2810652159c69a802704da00540e989dd03de14bc4018281065200540e981f7086620041d487fe88670a04194820303a5106e215841b19c910ae3a682e90e95105e38c8c290f29103e2af8b92834f069c2d9432785fa0c9a204c5ef176505660ac816b07290ff62af8c7e823b13ac0974033806601541ac811c8503010c07687f3050200cc07d43ef8bde367a0a0c15b02da02a2070c109028203821f0c71901ea0d942b58b8687bb230c66d88a8814f029c20d85cd0aa10e962898cc5005908de11b87e886d328941b489e2872b165c2ca8072870b139c69c43318662137a197c4f7065e2bfa09bc1c1030a04da1bcc01103810dce1c3895a86630cc41f0432786e2367419342e785ce0b7211ac42b04690dbe0e181c90b89047625e811d00350da6036820907e1039670785b4809b0134072890c86cf2b9c0ec83bf0b950d862928cc486bb045c22a83dd06de113214ec88b0ae60a721acc06900d616921a9c5430b8507a60f48378869f1124227862d1b46342c1b9429d853a233a19fc04317f90c9e2ca864883d307a428c851b11b50c8619181c305650c6623d8318863707244e343198206271214ec29d1192292446241038206118419041a7834e2162113c977044e249a0d9cc6103650c4e4b6896912cd0c4646083b9114d0c3e22d834c85ff31b417b82e790360aca0d3c3b910a1064e0d3819285cb1bac19142d788f60b5a171c5611a690016002855685af0e4c4e242c38a52061a0b3c17102cd0a561c989ad13120a544ce42bd80d201b40ba41a7996e069a0c3c18706450aae0e28cf4855315bc0d8428388a2156a100c5231865069e6a788c2833b0f044df4193996a22fa09bc2530c89010e3e78043100102de2b387108087010c09b81a70a0602dc15540438fc615d43f18d91026e010c22c8e04808713f40c98043026e00b400a85fb033a185c39786d51456200c14184ad04010a0e30b87350cae1cbc385843304031514414419d90161514409419389fa064c07981368327010c09b84fd034203a62b1852f01d227aa021c137034e010c05bc16308ae17bc5d287f2808704dc3f181a7055200b40218d2d0a8a0a0a021c0b708b6210427e856700860d2c3f08ddb096a067410088d1044a073c0c942a9826e158c3f1802d05520b9c2fd86170e5e1b943c38c7f18561e12154cce1026f0aa409b82ab881e1fda09bc7fd055217ec016813713e50aa610e8d15034e058c11e84fc854f114c66b42a385ca1d320d3c553034d0a76430886310ca0d7442f425d9aba1f32128c42d07b1079e13885650539069e400825d04a2184c21681e7005a0b4c30d89c70e6a195c15385250a5e069c42a87bb091221620d3c613085a00b44e385250a5e0684016861b0e6a1c0c2fc81a710a909766bb82510c2610b401682d3138e0a9c292825d13c2068439a87030bf60a8a153c25d0439098e057878084bb0944309842d005a0b4c4e3852f0c260b4c216834d026e26ca0f3c84b04a2184c21682d30e9e2b6c0f3425184a2116c12e85f9005a185439a86570e0617c430982631096215442b82a705a60aa43dd848919ae2162154c1a119ae069e0d38858854f087464686c68087159c0d0845b00862ef424784b30176361a131cd7704a2116c12e85f9005a18542f8861310020a9c2b282d30dce10bc13181e70ea10a9e39a87030bf200b4309821d03420b4c151c7ff034e200a14ec2250456277468342518fe60a741288176853b184c169821d04ba17e46848d2d034200b430a87350e06359c0d3c4ad075215b424181f709da095c11181a71a0d03ce29780f28497106412540b38bc602ca145c4551721018e1618062816301b405842298a4608a2140c5611c05098e56f83a484bb17c412e8d150c260b4c0168529138e10bc44086c684bb097400a8d7684bb184c18c42518aca2caa10ec613043908e61f887ea846b1dcc4e340b38bd202cc67c4231885e271a113c0e5132d0856309840b1a5632e40d741f182b601ca0f4c8dd0a2e23820e5c4710a3d06fe30683d883472dd469c419b85fa04520ccc02717ed065e1188a80831f209c20c880c81d301440744139802206645e1411f9a862ad203fc07f0a2e0854235410d84f603e60fa81f30b3e094419140c790d21064432403f818e0c8c0f485ca805b00fc016821e81df159c07c402d805a00fc077810d0a261ffc28b811f0ff904362b2803f0a26116466b80410dce09c42ee83690b8a0ef4086411f8aca047a04cc451013104d618d822481df00b42b2803f0a261ffc28b827101de1ff207cc0f90455) (ReplayFast.packedGroup 6 0x9ec0cc812119561594400878d0dfe15cc2b580a301d100f601e8800836b14746724121814e106c0da401d803a048419441b5952e1cbc6ec8ce4814f205c3c980a70ec1069e1a28d3e830712ac67d81990c2e27d42b788450e5e1cd438586570a8216cc0c1834683331d842a7881680933274024416785fa141208ec83510261e3c053875c805f09b469a81990449008620d804919ca1474234401d8066087400e851304f6069a00ec01d0a520ca40648bcb077e0ef4203401d84f6008419482ed057605bc4ee81e714be07bc00e81670aca28fc1cc83bd169e1274324401d82de184c01785bd003a102c0ae817119be11dc0d7401d805e16f4127856b02de297c105827b0b5206d4175811d02ba05c412f8d8b00aa007420882331502248c490837b124906d64f68806823b15940ae817100aa2b5400785dd194100be0b7856504f6184c51f8399077a00bc02a800f00260d8c251811d0aca2cac0d7411d93ba2cac24e8ae10942242447988f7023a22aa0d9c033008106b61fb82b903fa0fd2010c27b0042144c0d3c02d0aba2b742e283bf077a160c1ed402188a20ca42b28b6102de18bc05f85db042a008429480c90946241a010c32902de2d8422885650c5e175c30982510041065e2ff824480430ca417689dd04f60aec01381eb0596159410585a900662d846cf80bf069a069c19c88e711da23c44758021032d069e19485651b3e176c22882ed0576069c2b5824f0e62057422f8447075a2d120d3c3290aca367c2ed827b057628fc17a8451093a111a0a7c50f09d215fc2ae826b04fe170c53e83050c8a1ab42f18acd14410446101869f19b103d62b580f480bb080c01282df17760eb408840058ac2080c5b483f100ba001206acc8314ba0352076c6fb1002311c255870b01da200a096ca970e5e1c2c1768b6103ee035c5a64129959e0f1c095403d825232ac12b8203152e1cd432b85f50256084401e835b0ae220a2095c82d0496204a094c275195503b62b7839081d30d1440740c7822e34c463a845f0bba2e0c648408981121f22055c36d032101d651c82e48067031c0d3801b835a00cc03a801b0366031c307830b16fe07fc1e44033835a00cc11e80e8806701d40d9803309f901d60d6801b018e03b4258855f0c1e17bc143857b029e28a4198401b836606b400d807508b638140064075835a04ac00dc033036606b40ea8613103e06d427e80b70ace1dcc21880c70bde0a1c317807509be138424785e5096607341158051025204b400d886d01560a7c16b41cd8b3a07940c989c880eb0e9401981ad0366184c40f81b509fa159c2f7862f03aa02dc2ce87730c361cbc36a84310782031c1a081cd00ea177c6eb81e303ca0b5a0f1c28704560f3c09482a105b907560d981d50c261f6a0eac0330c2606cc0d681b509fa02dc0638427058a0b5a0e6c613036600cc1d2861b0e6a195c39786d5018e0a1c0d6881f09fa02dc2b385ef06822ca4028822b04ae01d40c985b4836b06cc30987db074a0b3c30a80ed0682157c0d6881f0bde31d423541b383aa06d40e681b3018d07560d684591c0a031c0da8033074a0b3c30b82871b1a1cb44f3872f0e16085c5e88cea839b2a6c0d641b988de0db4157414f81da0d241a5828909621be40a783f2836b157c53381ac8367183c143830b18be34741e441ad80663452090c2bf02130bdc5ad4033821209b409080331832031a0d3c6110a4a0cb20aac28705ee2f2451782e68243042413683288213031c17b8a928067157c68c80c7096200cc076834906960a24084840b02421e8c0a7c1b5035904860aa80c7096200cc076834906960a240848d2b034e0b040a7855f1b6206cc0358b431a6a0ca2084c3610212031c258803301da0d241a5828902aa33142af8db1057e053c0d9812100e2073c00282f7040e315c6be414f8602183c55f8c4509ee0adc50e814f19bd04860848033024232ac2af8db1096203b40d98071000a081c1f94121896203b41d28db102aa157c08481b300d60d045a18d35059e185439b86f503720d945c3856b02420e4c1ee41b9859e185439786c5082e0122090c39314b504261fe803382aa184c3ed80ed006636c4230815506820e94235861a8067157c07684b11a3236c40aa8341198a031c1d28109006620ac13c81cf0242183c0e6412184da157c258882b05ee35f416781e30c2a0db43968b8713ce15ac0908795062a1e82090c61500920484672410988ba103a019c0ed14522c242af8d191b62031c08482e305e200ca084c0ed1452031c662810903aa0bdc59a8d7c8213184c0aa85ef018e157c07684b11a32109c06182bf06820e940f581b9021231b440d807b08550426084829902d60ac40e685eb059e0f2c30a872f0daa0f9c67241a785ee2f241038e0682ab157c204855f0bde03b40638a290c5e31b40ae8dce818f0a04063848502aa0a04227800c82ab0a04063812b8abe379a063c281018e04ac0638281001a1134063c2810df2055412e80c70502055421986131b621f742af83a50bde0bf431787df0c361cd432b81a7024e15ac66940c782aa03b41a0843308ce184c6d887dd074a031c54b87df08d5031e063886907c2186a0aac28102aa0c9c095c0430ace17bc3178567025634d2193c2810df205562278281001a113c14080ed02aa1204233832f064e)))) (q (q (ReplayFast.packedGroup 6 0x158c17e827b18720c745d080cf09d2082463c410f834200ca075c2cd01d503d65da8533020a0432075c5330375037e01f862e81a30ffc202899681930b4407a40bb8a563692035c563017635bc064837706e201ac037812c8193158c0648441172503262b180d109b60324068c5631ade17942588d0d069d03262b18d6f18f600e46f240bb8ac602ec25882ad074231841538e148177368c6ab833c816b020413b4045805600b400f803d019635da015c02b006a184401580350be2011405a80c91b9202ec5ec85f10fad0326294802b01be00d205ac02b006a06f429480450a1214a40158035037a01144cd845b0be2130439e8149017101162f2845b016a0fec1a083550816129c6424035807a010a015c0c90aba12dc29481f9005600f4152857d0be2184c37380351432141c48785e11baa00ec6ce829b0726272a01ac2d3046100ae294840b0afa0a9441e803500560a1201ac45b01760ae45cd85e101a100ae0c68832801f00d4297804505b2093430c800d006a00ac088800f021e050c22d80eb167a023457c81df1aee058422180d908521dcc4c640eb8aba0d4c05481651aed011601a81df1b7235da01ac619001a15740228581006901166bb827b0e662b7201acb8f1aed00ae015852d0ac617b413982051bce12c45cf82ad01d601142c086e70a5a054c0aa402b8c3200aa018c55d0b8900ae0928c3f0a66044401880350056004c0068205045a0a2c4fd82a50b3e04a40aaca45059a35da094c55d0a66058416881f3149a002425f41258a6617b40c482430aba2b744ca835303ae1604373822d02a62912088c1890349017617e805d022104865b783d881b710342328d288137050c0a28d0480d301a458b405b82520d7a00dc2bf05fe036c0de805b03560afc04d842d035e02fc2ac81690242007c00d823482430afc0b481ab1bf60c6204dc1bd00b606ac15f8121003e05542178d7f0135048602d812108ae3814092412183560afc2178d7f08860c440ce40db80b606ac15f8121085a06bc4b2815d00b606f415f80da8037072400d415d835606bc21682bf066e15640b48dfb05ad048615f805b0242055622b8e0502a904860de81ab057e10bc6bf8b9b0ab20c6406dc01f01370c6c00d405b85ee016c15f815d013618440de820d02be036a04dc05b02ba026c15f816900c62a4c13d838d035e115c63684450359026e031842d00b6057422b82bf02d22a4c1338c6d0136048202dc063085e35fc17b82bf066a36e41c64029809632a40144017802e319a029c0530106016c0fa41558bde18bc2af8154824b0ecc092414f88ca04e208ec341023904e62458bb71aa904be2918622825b157405485c2825700041c3821b12bd04a600b8260824b32ec0b48790813706e404d4063850e0bdc031403788b602ec01b8dc882430bdc5ad8154823b0ad418a4109850e2d92064c611037a0322003c3c10622001c29a89d681eb108c31340ed806a0692064c5290929028e036806f0b4d01fe1a283e51a7900f6051803d005a145c03f406580ca077c0648dbf1795017602e8396818f1304020403d807a028e260821c807b00bc01e80ed03b900f601e802f01da08b201ec0ed007a03b401780f50aca09d44bf802f01ea159406380ed02c2028c294811d05d636e408481df0bba144208eca970e5a279c2fa86130ee627b42a8829c821315946dc82dd03be049469a40f5814600bc00680ed82d200ba051c02f04f615740748169018e028a074c4c106fd03561018238814f15ac5ff40a3952e1cb44f386130fb61fe406a87fa805f1304017404982ba0ea2017c5750092145c28d802d005e028c3f887ed01961e92051c0490a2e00b46c2807f804e1ffa024c37f1a2a00840ca80490bea029a024c5f50042065454b8a8f13ea1cbc39a872d094e1bec32b89e709960d14024807f043a157463f8027105220745898df7190501fe54b87350cae3394407880b01962da407a8812809301242538ce5101e15840658b690406204c2b58d6304ae0e5c0408134805f01fc3bf87930146146c017878e814701fc3c9877f0efa17ec01081950146029e6008800814700840ca8a8f02ce1e2a03fc5f50042065403f802d13ea12ac3cd407f8042065454783290f32032c10e40498be2115c5d5821c8043008468a402f8a26053c01640218366007601987fd0042007428140218042144c016801f0a36145c024855d004e00bc5894021900e008426487350cae1cbc194826d195603b2010c27b00420ca409683d4804f1574294833a804300cc01082cb00fe009c289802d08d209b42b08da8804f01fc00e8033031e01fc013801d0066209c41c8835101a0e24264407f804e01fc016851b009101fe0138613003a00f43ed801d025613243978735036a1bec32b826d195604a4400403d9062092c40b402788860084165827b02d60ca42b282bb037604e401382c28043008415f80bf003a00cc309803d0042007c15f8109024100f60c78c5108622592010c01d00fe00cc67d8021007a209c0c7883518a2068c406403d8a36107404b81a71025008667d801d00fe00cc08e86170e6e1bd40108827031e34e2010c03300fe0084105811d003a0c5c0538183007901fe00e803319f6028c289802d0aba2e3c2be807f005e339423483450a2e04bc69f40a399f600cc3fe86170e6a) (q (ReplayFast.packedGroup 6 0x283400881d08003038c000827b0b9205c46dc82fb05f2110c21c800b009601d400885870381002e13d85c902e236e417d8443021a161c03a400181c6110c013817102d2040c6dc82fb04f614a4005862d0aca16e402c80010052007439480ed030d00a6071805b15b600a403d849b03220ed403a40299952012c014848d00220302000c0bf00be0d344b1800107022582005c1031656171c05f805f001623bc51b402782d2040c13d855d004e2cac29980bf00be23bc05684a101b5009e00380270aba09ec56e8031021a0d9c1df858300960de40f64003817e017c00140ad91de18ba03bc1451429015e16680058c5214cc52787cf00ee015c3a886290a621ff44018629015a15c428986250be6177c2f18a0b062e08fc0b580c505d60be431b80490e8e200432b80050b6a08643d340c596b6058419440779416201a02bca0b100e03740668803149e03843fd81690982038c05680770c4a178411f8195012a015c56d80c5017e2562070c0e308ca04a206ec6290a621ff202bc26d0c4a17843138a4f069a2bc40c380fd010e015c1fb8b4306a1036e00585c680ef01dc056c6270ffd01de06d87f7015a2ed45278a0b0c4e18942f0812301b618a4298807701ba05845cd83f908f6149c6a080e1141e04bc1c982d708062622097c9b5136e10044c240dd825e2e6c1fc8d4101ba11ec3a88393186104be1e080ff073501de31280ad0bc205a465c80768253105409740db8252036c0b483e300ef05bc03b40db81b62ed4401412f848e271206dc0db0ff5048e52787ce81b715c406d41218a2a200a08dc5030aa605bc2a9850302c6345208ac1df055904462b285331b2d03ce2fe8515009103be400802d1849039600f861681ab112400640ab875602aa068c52f061103062f4836880e7148c2b1852100e60d24068409f803e2a5a037c09f010a01bc53e40b58406177442680d4809b03cc0d0823d009902ce2568c22815309b40e981a117a9029e4248d75014e200204ccc7d015100fe2f6862f0a6609ec166803e81170d8c29384b31a9501ce1008111190d013629680f304e203ba021c47100861394060811b009a01cc0608d6080e7072c021404d809a04c4021404d8086051c228860d0bda06fc05a80b302760e2c2cd809b00e6021c5a28471022a022c21284e5189a048421a8cc90c3e0264141850d05b2071457782230ad21e9c02680e48243114423883bb09f2109405f404388e23664021405f866e00bc62840438082040c060847108a204bc090844b088e1784323805f09e60b6408b8aff008616840918425100904be0608471025e099427986490bc233e416c8c2f00862012097c103075a04bc2d0854707dd04be2288e0508e22e2c2cb80c1067d02ee30480ba825b02dc079412b800e00f2061cc770185046e6cc80428207158c2f784a10ac61b2c5c9800b893e125c00540f1822e15bc08d843b03ee0d9428082e081bf158c2f7852f04f6037a024c56f009103962578a910e9e0cac1514019895e136457b82288027006400981a481a3182464d8d25025e08a401c8af2819f14bc067409d88aa0272061c59f04a60dba05ac15700bf11c427982550c8d01561d1805f15f21b9c02a405f80be1cea057c3c308ae0d32054c59d139d027608b8472811f026c0bd407784c61fda012c56104062eec012869f0fd20eb41ac8a05026901265d887470cae1dec3db80e50551002e25284590016012468a400b801602742df80c3011e129422c8077004202d4228862d1b060c4a005c0af094a116403b802108ee02fc0be80f102de056c0b681f1001602a412982b3008502be061808f094a116403b8021016a11dc1d6831302fa0d0a04ec0c3011e129422c8077004202d4316845108ee2a7c0a685cb013a040c095807301520ec401680af13b2274c05f80f101a104ae252845908ee056c05f81d712c9040e1d68c5506e231ec00c8013183d027625280770c26114423b809d075a040c1ba409d80ee184c23b810308ee129422c845100ee18b401080b5011e030c2e58313197e024404e8cb28187023c252845900ee008405a861308a211dc061834d020e000426a80af020600b44b8837d12e9040e0a081ae815f00044b9837d12dd023e23b84a508b21e043fb80af02de3452041c1d70c5101e66a8880680ef129422c80770b7e0924045827b100a023c310812302e6178c6908d7280ef129431685cb0a662012037c06f078622046af40618ffe14543fe404d809a04ac1b9401d8022368200dc0070019000e2188002800f001c0b7801a800f001c0b0801a800f0afc17b832300c637d41928007057e0a1c2ac8335088637d400f8061106e2f1c13383af010600740e181d903b6267c48f89cf137201dc4ab4061803e0afc4e581db0041001e00382bf18da0bdc031845f00f2070c0ed82ff05663594157806101ee007c2104079804201866fa80630649001e5e4855908860b542a582bf040a31b417b8537064604fc629827904ce01e41b680611aca0c840034061857e0bdc1918c6d0522058409382ff0c5e073c48088fd11f623e447f85ab0259001e17b82bf18da0c8c09f826706da2f24102827900f2156419a844300c600746b28d7d00c2073c0b78cc50206001a096c241073e2aa431986b08253201c54a837e824b0bac6f54111895e148c30482aa819f) (ReplayFast.packedGroup 6 0x201400d8013001a00d4012872f0df600b461281950041006e074800c802720140068035004a1cb44f3872f0e1620041438bd10ffe1bec0168c470bea1cd432b8133198600ac401400d900a00340698011821e1ff2007c0230ff500363fe800d012a35da006c10f1009000e3fe80030dce00ba004c041021e003c17e8d690c8a0044004800d061a059403b4009808200cc008800f05fa19146b4817f0bde00240528a211a5e062c147855f0c5e11746a681148023003c17e80111ad200240b48475016210da007c0950082004c00d80370bc6288411b8b870b2a003c0048d650c1a178430982cb1a86374c048842f042a00cc0ef8751043e089a007cde1001e047a00dc0410026157c2f7862f0bc6049c5104013808200cc00485e305b60a4c5af40119ad6191a004c04305fa0044009800d00123364324824f16be0082004c0430236006c0048559007a00c2009c01105fa156401e8009002600242ac803d002200e41ca816508d100e623c811919a1003e6a1800e8037002402182fd005a01f400d858f1805006e17e8559007a002400880138c8a2d64234401185fa010c009802d00fa0042009c2fd0ab200f40218009027a1d9c2fc801b0026192200dc01b0afe004200dc2fd1a8604f42ac823b0012010c00d80391702336415e8a1b168a168403282ba807300f43b380318bf2004a00dc00905fa04f42ac803d00861d9c2fc819b0027117c6c08826801f0b2c1338de0801300240218613084e004c00782cb0066076c6f04013801e006c2f782fd0025006e087801b0bde0bf43178d2f087e33643248d6d1465006e00782cb0abe00b408d803309a6271a007c5ef001e31d4021855f016e0032007c03303420024007801b07d2339200dc0090036025c09680ce803700240078043021e10ac6728b6d0141003e02187b2801300cc22985ef00122bd45d640098c26002401984530bde18bc26b848d02022eb2004c043085d0016026852d020600146e8822f09f90016002852d0206158c004806709fe285a004c073000a14b42b183cd0012028c5c74009800a14b40268103079a13f2002c5630a5a2e8400d8269187e01cc0e0803104f6013408185ef000a2d9c27089cd04e605da002c01b04f630fc2b1852d03ae31f4004862304fa040c2f780051a8a31d4680400982860daa002c01b0a5a01342b181d70c46177c6a58c7d00622e841348c3f00e6070413e827b0206001452b8107001e05dc0bc80f702860a543e74005820617bc0048005098900c60418b9c801f040c0078aff0019006e29681030ac6172c044801b0a5a158c2e585c5074e2c8c290808a8037158c296803100760b34026810300360ab427e40318452080200dc0390a5a158c081803b05a2187400d8db1006210a200dc5630a5a00ec168801a807707cc06181f4803700e429685630b9617141d3804d020601a42d3801b085100e601c810300ae013427e40398a5a18842ef84930ac617142e58103008d004e0ac801280030b3400040318696158c4f88ddb0125006e01b801b0ac631fc0818031020630e402380d0806f12c46a5857f179e12c46d884d509d200dc0558717028601aa01bcd4b14021b2a018c06d00e20c0c2c68b8c8053336c3fd40279076083a012c5f901c9008e1dc8802803b108c02b401b820613f2008c2fd002213d40124017802e006c0d48c3316b609b452f801d030a06340e38222803b021c21c401b80ae041400bc1a9186609b407c40138c92157c1ab8b8680230bf402e820319b22eec02782df02960e52005c10301aa207a002c56304e6003c6174003805e00d400285f108b62de401e8dab000600f4002825d005e00f4260800b008208743de87cb008a0bbc3e385171921002e22f802f018e0f7c3e54005802200d401e84c100160d146278041043a35dc06580048017004401a80030982010410e87bf0016032c4444011800600d401e84c109e2313c10e87bd019621da005cc4f068a205c405803d07d61cb44f38035005e1f441778a490fca02744044005806a00bc00288cf11ae21ac52a809d11a500163fd87d9101e106423e8a4b071e1cbc39686fb0daa1aac03f83e70046174c1e983d1052e31ac0c086528007000c06382e90f26001411680110006031c260861303d2002c3a04011800a011400580e7008a3612005c003018e002c28d884680171cd432b87fb0006031c105884706b60964006812b0fe9000e0058003007a027c39786fb0042065409580ee8017000c01e820b0035000e001800b0a36145c002820b10060114675400b841600143fd8413018e003400583930bea3602005c3d706ba045c01d80371bb5001606380050416363400287fb041608843f2400585d2082c01e80050ff6006c1108782800b00f406382e90416006c3c9400384161fca000c27b01c637846dc82fb0002002c068800303762b742e4800d02ea374c02987d303e607d40db8cf1002613bc1a1400381c60004299842f0a5214cc0718001001603446dc82fb088609ec00281751436374c001808100222bc46a0818701b200e405e807a8023005c5d6837106850016299800b01a2110c116834d0009002e6dc82fb088602340ba822d01be10a41a68057000b1dcc4d984fb007a1ff2000cdb905f60be4071800509a20002002c171088609ec1c18005149a14cc08685e30872))) (q (ReplayFast.packedGroup 5 0xbac0848078800b000c000833309c600144018061000e121c2b885fd001e06c2003c0070002000c2f687fb0fc61ba42ba4007800e000c00083330ff9001e00284a90242001c3fd40058022000c0028001001a03ac0888271063e30fc0cf85810b06002400185ed0c5e080c1cb8239010a015403780af0a71004624c80019aee00040088003059a1ff400485ed06522bbc01f86e7061e0f040078133136100466bb800300021fdc0068807059a14c400987fb03f60042000c0031aee015c20f87fb003a1d44006880708160004401800f029d004e001805708160024002865b0a62200c2ef8571023a1362008c003001217b419486e71bce2912006c00300820ecc0018041001a00442988003008200242f68c8b199a2eba008c00b1aed00360058d7700060104009800b0006010430384e30012038c29881a1175e2e844f58137017209bc04d847f011d002e1798002801300244018565001900262d4800900061f8c00b80111aee15842b388010ffa15bc005801b0e1a1c2c37e871f0c76311c5be845f02660edc12d800e8037005c00880091aee1584400856f0ace006c3fe40118c5a000c403837f0a92381400840178012005c40085611aed005e004862d002e1f3c00487e309820dfc2b788490e861c2c00dc43b1a2a03c406b40178ffa38146bb40138a6228ec3a840118c0e084c143830b0592009a006c0091aed002e55e800280130024005800300ae102c548800d100620043ff855f0ffa0dfc03084a90ae2001c1c287fa800f000c02b841f000d0026005800d1006000c54885370012144c1668c7d196e167400b87cf00222f14069401180161d4456d898a8013002c0048803001b000c54882cd000203d43a84009801216a429b800300ae102c548800d00821ff40c984ab070a22a420f81e11121003600182cd1522196c298860703260262004c5a90a6e000c2b780090ffa2a44166853101310026004800315221ffa004c4c10b5214dc18b800300120bac6f585688017018c00140098bfa0122003c00300ae102c0f087f68007201400680030aba15842af821d000e35da001c8050022000c012872d13ce1cbc37d800b0012004c006880504061be43fe80030212006c17580fb02a2065400f84c68007004c006800b0df200243188805043a02d4001401b809e01440848287060e2e241ce81130979004600588050022003409588048017004c6bb800d100a04ac3fe85ef18ea00240098d77001a201409587fd00160fb42818a4b0e6e1bd43fd88030ff2118c0144009802600340048d770df20dfa004c8050012201a009c805001a345419482030256074c3fe400d9002) (q (ReplayFast.packedGroup 4 0x1c403837f028e148c00c8200800f000c00087ff000a001c05d87f6800f001c3e7800300021ffc30480050016114422c87f90f0211b451e8751051a3452002c005000f00043ff81310005001600180051522001a005c00915de000a003c7e30016001c403400b8ff600143e7800b0c020c5c0018d771a2a0054006831f0ad6004a006c803014e1d2437a800f1a72284420580ff078a1fe2005c7cf05de000c00280c905a21eac1c1800f032d001e00087ff00060104005843d095e0cac27e40058ffe00060028801001a0c5c0038001000603ac6f580a910060bac07987fc801b34540018011187e0032009c0030012331c3fc875b047a1fec07f810a801b000c004875b078200342718005002216740c98003058e270c00180090eb6003a008c00300121d6c009800d000a138c00881931006001c00b801b003a000c02b840b001a001427181930b3a200c003801f1132228c23188bb0271007e1e088030006007c449889b059a270a00fcc0f0ff5007643c8871181e21ca00dc007000a35d43a1870b100202cc3fc40178012331c0014013800a004440180070012000c2f688570eb621446078c75109d004600184e3001a000400285ed02220c7c44083a70fa60f0a002c005000f003440340058002000c00381250009001e000800d000a) (ReplayFast.packedGroup 0 0x6001400080090ffe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23100 : (runProg 6 (evenMask 217) (s23100,get4 s23100 0) p23100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h80 h84 h90 h93 h100 h102 h107 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R (R (R (R Z4265 u26 26) u36 36) u90 90) u100 100)
  have u67 := (R (R (R (R Z4266 u26 26) u36 36) u90 90) u100 100)
  have u5 := (R (R (R (R Z4267 u26 26) u36 36) u90 90) u100 100)
  have u69 := (R (R (R (R Z4268 u26 26) u36 36) u90 90) u100 100)
  have u38 := (R (R (R (R (R Z5352 u26 26) u36 36) u90 90) u100 100) u102 102)
  have u43 := (R (R (R (R (R Z5354 u26 26) u36 36) u90 90) u100 100) u107 107)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23100 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5359 u26 26) u36 36) u90 90) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u93 Z1054 93),(R u43 Z2196 43),(R u57 Z3031 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5615,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1232,Z2451,Z3443⟩,⟨⟨(R u80 Z585 80),(R Z6566 u28 28),(R u80 Z585 80),(R u80 Z585 80)⟩,Z1586,Z2657,Z3782⟩,⟨⟨(R u1 Z814 1),Z7227,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u38 Z1937 38),Z2854,(R (R (R (R Z4940 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5394 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1103,Z2281,(R Z3118 u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z5688 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1374,(R u80 Z2495 80),Z3545⟩,⟨⟨(R u30 Z669 30),Z6859,(R u30 Z669 30),(R u30 Z669 30)⟩,(R u80 Z1649 80),Z2693,Z3829⟩,⟨⟨(R u84 Z903 84),(R Z7648 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u71 Z2007 71),Z2874,(R (R Z5001 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R Z5413 u26 26) u90 90),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u7 Z1149 7),Z2330,Z3257⟩,⟨⟨(R Z490 u90 90),(R (R Z5705 u36 36) u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,Z1426,Z2560,Z3670⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6897,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1712,(R (R Z2741 u54 54) u61 61),Z3881⟩,⟨⟨(R Z969 u67 67),(R Z7760 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R (R Z2077 u100 100) u102 102),Z2914,(R (R Z5250 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5466,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1208 u20 20),(R u43 Z2402 43),Z3353⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5867,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2612,Z3719⟩,⟨⟨(R u80 Z796 80),(R Z7129 u28 28),(R u80 Z796 80),(R u80 Z796 80)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u126 Z2807 126),(R (R Z4798 u26 26) u90 90)⟩,⟨(R u84 Z1012 84),(R Z2131 u107 107),(R u121 Z2956 121),(R (R Z5326 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5374 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1072 u69 69),(R u43 Z2214 43),(R u121 Z3046 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5667 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1276 121),Z2459,Z3449⟩,⟨⟨Z596,Z6698,Z596,Z596⟩,(R u93 Z1591 93),Z2661,Z3801⟩,⟨⟨(R u65 Z843 65),(R Z7254 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R u38 Z1950 38) u46 46) u54 54),Z2858,(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5398 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1127 u94 94),(R (R Z2290 u100 100) u107 107),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z5692 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1378,(R u57 Z2509 57),Z3551⟩,⟨⟨Z687,Z6884,Z687,Z687⟩,(R u1 Z1672 1),(R u84 Z2699 84),Z3837⟩,⟨⟨Z935,Z7723,Z935,Z935⟩,(R u71 Z2016 71),Z2878,(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5417 u26 26) u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1165 71),(R Z2344 u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z499,Z5769,Z499,Z499⟩,Z1430,(R (R Z2585 u54 54) u58 58),Z3675⟩,⟨⟨(R u71 Z745 71),Z6903,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1746,Z2749,Z3885⟩,⟨⟨(R u84 Z1000 84),(R Z7765 u28 28),(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R (R Z2082 u100 100) u102 102),(R Z2929 u128 128),(R (R Z5256 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5493,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1215 84),Z2411,Z3382⟩,⟨⟨Z555,Z6030,Z555,Z555⟩,(R u62 (R u30 Z1520 30) 62),Z2623,Z3738⟩,⟨⟨(R u80 Z800 80),Z7147,(R u80 Z800 80),(R u80 Z800 80)⟩,(R Z1897 u5 5),(R Z2821 u102 102),(R (R Z4844 u36 36) u100 100)⟩,⟨(R u84 Z1016 84),(R (R Z2159 u46 46) u58 58),(R u121 Z2963 121),(R (R Z5345 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5378 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1079,(R u43 Z2246 43),(R u121 Z3059 121)⟩,⟨⟨Z387,(R (R Z5671 u36 36) u100 100),Z387,Z387⟩,Z1341,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3501⟩,⟨⟨(R u93 Z628 93),Z6720,(R u93 Z628 93),(R u93 Z628 93)⟩,Z1597,Z2665,Z3808⟩,⟨⟨(R u65 Z856 65),Z7278,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1986 7),Z2863,(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5402 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1135 7),(R Z2294 u100 100),Z3211⟩,⟨⟨(R Z461 u26 26),(R (R Z5697 u36 36) u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1387,(R u121 Z2538 121),Z3612⟩,⟨⟨Z705,Z6889,Z705,Z705⟩,(R u65 Z1694 65),(R u84 Z2707 84),Z3860⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7743 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u71 Z2022 71),Z2897,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5447 u36 36) u100 100),Z290,Z290⟩,(R u71 Z1172 71),(R u126 Z2377 126),Z3323⟩,⟨⟨(R Z514 u3 3),Z5821,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u84 Z1440 84),Z2598,Z3696⟩,⟨⟨(R u71 Z751 71),(R Z6993 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1761 u100 100) u102 102),Z2761,(R (R (R (R Z4787 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R u84 Z1004 84),Z7808,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u57 Z2091 57),(R u57 Z2945 57),(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5590 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1221 84),Z2430,Z3388⟩,⟨⟨(R u80 Z573 80),Z6138,(R u80 Z573 80),(R u80 Z573 80)⟩,Z1563,Z2643,Z3760⟩,⟨⟨(R u80 Z804 80),Z7161,(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1919 u69 69) u102 102),Z2830,Z4865⟩,⟨(R u84 Z1020 84),Z2173,(R u126 (R u121 Z2997 121) 126),(R (R Z5349 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5390 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u30 Z1087 30),Z2254,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5683 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1369,Z2485,Z3517⟩,⟨⟨(R u93 Z641 93),Z6795,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u30 Z1608 30),Z2671,Z3824⟩,⟨⟨(R u84 Z891 84),(R Z7358 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u7 Z1993 7),Z2868,(R (R Z4997 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5407 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1143 7),(R (R Z2318 u46 46) u61 61),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z481,(R (R Z5701 u36 36) u100 100),Z481,Z481⟩,Z1391,(R u121 Z2547 121),Z3645⟩,⟨⟨(R u7 Z722 7),Z6893,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u65 Z1701 65),Z2731,Z3866⟩,⟨⟨(R u84 Z948 84),(R Z7752 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u38 Z2044 38),Z2905,(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5451 u36 36) u100 100),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1197,(R u126 Z2390 126),Z3337⟩,⟨⟨(R Z540 u67 67),Z5852,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u93 Z1487 93),Z2607,Z3712⟩,⟨⟨(R u80 Z790 80),(R Z7043 u28 28),(R u80 Z790 80),(R u80 Z790 80)⟩,Z1803,(R Z2770 u125 125),(R (R Z4794 u26 26) u90 90)⟩,⟨⟨(R u84 Z1008 84),Z7849,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2117 121),(R u121 Z2951 121),(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5594 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1225 84),Z2443,Z3427⟩,⟨⟨Z580,(R Z6534 u28 28),Z580,Z580⟩,(R u93 Z1581 93),Z2651,Z3775⟩,⟨⟨(R u80 Z808 80),Z7203,(R u80 Z808 80),(R u80 Z808 80)⟩,(R Z1923 u69 69),Z2849,Z4886⟩,⟨(R (R Z1044 u5 5) u29 29),Z2186,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5355 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z5360 u26 26) u36 36) u90 90) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u93 Z1058 93),(R u43 Z2198 43),(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u71 Z363 71),Z5636,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1235,(R Z2452 u107 107),Z3445⟩,⟨⟨(R u80 Z589 80),Z6638,(R u80 Z589 80),(R u80 Z589 80)⟩,Z1588,Z2658,Z3789⟩,⟨⟨(R u1 Z817 1),Z7243,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R (R u38 Z1945 38) u46 46) u54 54),Z2855,(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5395 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1123 u94 94),Z2284,(R Z3119 u128 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z5689 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1375,(R u80 Z2498 80),Z3546⟩,⟨⟨(R u80 Z679 80),Z6870,(R u80 Z679 80),(R u80 Z679 80)⟩,(R (R Z1654 u94 94) u128 128),Z2694,Z3830⟩,⟨⟨(R u84 Z906 84),(R Z7693 u28 28),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2010 71),Z2875,(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R (R Z5414 u26 26) u90 90),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,(R u71 Z1158 71),Z2334,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z491 u90 90),(R (R Z5706 u36 36) u100 100),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1427,Z2576,Z3671⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6898,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,Z1720,(R (R Z2744 u54 54) u61 61),Z3882⟩,⟨⟨(R u84 Z997 84),(R Z7762 u28 28),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z2078 u100 100) u102 102),(R Z2925 u128 128),(R (R Z5251 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5468,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,Z2404,Z3355⟩,⟨⟨Z546,Z5868,Z546,Z546⟩,(R (R u93 Z1499 93) u125 125),Z2613,Z3733⟩,⟨⟨(R u80 Z797 80),(R Z7132 u28 28),(R u80 Z797 80),(R u80 Z797 80)⟩,(R (R Z1817 u67 67) u107 107),(R u126 Z2809 126),(R (R Z4839 u36 36) u100 100)⟩,⟨(R u84 Z1013 84),Z2136,(R u121 Z2957 121),(R (R (R (R Z5340 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5375 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1076,Z2242,(R u121 Z3048 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5668 u36 36) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u121 Z1277 121),(R (R Z2475 u46 46) u64 64),Z3489⟩,⟨⟨Z599,Z6713,Z599,Z599⟩,(R u93 Z1592 93),Z2662,Z3803⟩,⟨⟨(R u65 Z845 65),(R Z7256 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1977,Z2859,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5399 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1128 u94 94),(R Z2291 u107 107),(R u126 Z3204 126)⟩,⟨⟨Z436,(R (R Z5693 u36 36) u100 100),Z436,Z436⟩,Z1381,(R u57 Z2512 57),Z3572⟩,⟨⟨(R u80 Z693 80),Z6885,(R u80 Z693 80),(R u80 Z693 80)⟩,(R u1 Z1675 1),(R u84 Z2701 84),Z3854⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z7737 u28 28),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u71 Z2018 71),Z2884,(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5431 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u71 Z1167 71),(R Z2345 u125 125),Z3318⟩,⟨⟨(R u43 Z500 43),Z5771,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u84 Z1437 84),(R (R Z2586 u54 54) u58 58),Z3677⟩,⟨⟨(R u71 Z746 71),Z6905,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1758,Z2755,(R (R Z4735 u26 26) u90 90)⟩,⟨⟨(R u84 Z1001 84),(R Z7766 u28 28),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2083,(R Z2930 u128 128),(R (R Z5257 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5502,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1217,(R u43 Z2412 43),Z3384⟩,⟨⟨Z561,Z6118,Z561,Z561⟩,Z1553,Z2632,Z3739⟩,⟨⟨(R u80 Z801 80),Z7148,(R u80 Z801 80),(R u80 Z801 80)⟩,Z1908,Z2825,(R (R Z4847 u36 36) u100 100)⟩,⟨(R u84 Z1017 84),(R (R Z2161 u46 46) u58 58),(R (R u121 Z2964 121) u125 125),(R (R Z5346 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5379 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1081 30),(R u43 Z2248 43),Z3071⟩,⟨⟨(R u1 Z389 1),(R (R Z5680 u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1352,Z2481,Z3503⟩,⟨⟨(R u93 Z631 93),(R Z6738 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1598,Z2666,Z3818⟩,⟨⟨Z859,Z7280,Z859,Z859⟩,(R u7 Z1987 7),Z2864,(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5404 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1137 7),Z2295,Z3231⟩,⟨⟨Z470,(R (R Z5698 u36 36) u100 100),Z470,Z470⟩,Z1388,(R u121 Z2541 121),Z3613⟩,⟨⟨(R u7 Z716 7),Z6890,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u65 Z1695 65),(R u84 Z2710 84),Z3861⟩,⟨⟨(R Z943 u3 3),(R Z7744 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u71 Z2023 71),(R (R Z2899 u54 54) u64 64),(R (R Z5204 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5448 u36 36) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u71 Z1174 71),(R u126 Z2380 126),Z3325⟩,⟨⟨Z522,Z5831,Z522,Z522⟩,(R Z1443 u90 90),Z2599,Z3707⟩,⟨⟨(R u80 Z785 80),(R Z6995 u28 28),(R u80 Z785 80),(R u80 Z785 80)⟩,(R (R Z1764 u100 100) u102 102),Z2764,(R (R Z4789 u26 26) u90 90)⟩,⟨⟨(R u84 Z1005 84),Z7828,(R u84 Z1005 84),(R u84 Z1005 84)⟩,(R u57 Z2093 57),(R u57 Z2947 57),(R (R Z5319 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5591 u36 36) u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1222,Z2435,Z3390⟩,⟨⟨(R u80 Z577 80),Z6154,(R u80 Z577 80),(R u80 Z577 80)⟩,(R Z1574 u29 29),Z2646,Z3761⟩,⟨⟨(R u80 Z805 80),Z7163,(R u80 Z805 80),(R u80 Z805 80)⟩,(R (R Z1920 u69 69) u102 102),Z2836,Z4866⟩,⟨(R u84 Z1021 84),Z2177,Z3018,(R (R Z5350 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5391 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1088,Z2258,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R Z5684 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1370,(R u80 Z2487 80),Z3519⟩,⟨⟨(R u93 Z644 93),Z6818,(R u93 Z644 93),(R u93 Z644 93)⟩,Z1637,Z2677,Z3825⟩,⟨⟨(R u84 Z894 84),Z7543,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1995 7),Z2869,(R (R Z4998 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5409 u26 26) u90 90),Z141,Z141⟩,(R u7 Z1145 7),(R (R Z2320 u46 46) u61 61),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z484,(R (R Z5702 u36 36) u100 100),Z484,Z484⟩,Z1392,(R u121 Z2548 121),Z3649⟩,⟨⟨(R u7 Z723 7),Z6894,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u65 Z1703 65),Z2735,Z3868⟩,⟨⟨(R u84 Z950 84),(R Z7754 u28 28),(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2055 u36 36),Z2908,(R (R Z5210 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5452 u36 36) u100 100),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1203 u20 20),(R u126 Z2393 126),Z3341⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z5856,(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2608,Z3713⟩,⟨⟨(R u80 Z791 80),Z7083,(R u80 Z791 80),(R u80 Z791 80)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z2771 u125 125),(R (R Z4795 u26 26) u90 90)⟩,⟨(R u84 Z1009 84),(R u121 Z2119 121),(R u121 Z2952 121),(R (R Z5323 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5595 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1226 84),(R Z2448 u107 107),Z3428⟩,⟨⟨Z582,(R Z6550 u28 28),Z582,Z582⟩,(R u93 Z1582 93),Z2652,Z3776⟩,⟨⟨(R u80 Z809 80),Z7204,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u38 Z1925 38),Z2850,(R (R Z4921 u26 26) u90 90)⟩,⟨(R Z1046 u5 5),Z2187,(R u57 Z3022 57),(R (R (R (R Z5356 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5361 u26 26) u36 36) u90 90) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u93 Z1064 93),(R u43 Z2207 43),(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5665 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1250 57),(R Z2453 u107 107),Z3446⟩,⟨⟨(R u80 Z590 80),Z6642,(R u80 Z590 80),(R u80 Z590 80)⟩,Z1589,Z2659,Z3799⟩,⟨⟨(R u1 Z823 1),(R Z7250 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R u38 Z1948 38) u46 46) u54 54),Z2856,(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5396 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1124 u94 94),Z2287,(R Z3120 u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5690 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1376,(R Z2501 u128 128),Z3547⟩,⟨⟨(R u80 Z680 80),Z6874,(R u80 Z680 80),(R u80 Z680 80)⟩,Z1659,(R u84 Z2696 84),Z3831⟩,⟨⟨(R Z915 u90 90),Z7708,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u71 Z2012 71),Z2876,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),(R (R Z5415 u26 26) u90 90),(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,(R u71 Z1161 71),Z2336,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z492 u90 90),Z5763,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u84 Z1428 84),(R (R Z2581 u54 54) u58 58),Z3672⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6899,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u38 Z1729 38),(R Z2745 u61 61),Z3883⟩,⟨⟨(R u84 Z998 84),(R Z7763 u28 28),(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R Z2079 u100 100) u102 102),(R Z2926 u128 128),(R (R Z5252 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5472,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1212,(R u43 Z2407 43),Z3357⟩,⟨⟨Z548,Z5872,Z548,Z548⟩,(R u62 (R u30 Z1515 30) 62),Z2619,Z3735⟩,⟨⟨(R u80 Z798 80),(R Z7133 u28 28),(R u80 Z798 80),(R u80 Z798 80)⟩,Z1871,(R u126 Z2813 126),(R (R Z4842 u36 36) u100 100)⟩,⟨(R u84 Z1014 84),Z2145,(R u121 Z2961 121),(R (R Z5342 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5376 u26 26) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1077,(R u43 Z2243 43),(R u121 Z3055 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5669 u36 36) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u121 (R u93 Z1279 93) 121),(R (R (R Z2477 u16 16) u46 46) u64 64),Z3498⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z6717,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R u93 Z1594 93),Z2663,Z3805⟩,⟨⟨(R u65 Z849 65),Z7261,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1981 7),Z2860,(R (R Z4948 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5400 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R (R Z2292 u100 100) u107 107),(R u126 Z3207 126)⟩,⟨⟨Z440,(R (R Z5695 u36 36) u100 100),Z440,Z440⟩,Z1384,(R u57 Z2518 57),Z3609⟩,⟨⟨Z696,Z6887,Z696,Z696⟩,(R u65 Z1689 65),Z2703,Z3858⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7738 u28 28),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u71 Z2019 71),Z2885,(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5444 u36 36) u100 100),Z247,Z247⟩,(R u71 Z1169 71),(R Z2346 u125 125),Z3321⟩,⟨⟨(R u43 Z503 43),Z5772,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u84 Z1438 84),Z2592,Z3689⟩,⟨⟨(R u71 Z748 71),Z6906,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1759 u100 100) u102 102),Z2757,(R (R Z4768 u26 26) u90 90)⟩,⟨⟨(R u84 Z1002 84),(R Z7767 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u57 (R u43 Z2086 43) 57),(R u57 Z2939 57),(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5505,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1219 84),(R u43 Z2413 43),Z3385⟩,⟨⟨(R Z568 u16 16),Z6126,(R Z568 u16 16),(R Z568 u16 16)⟩,Z1558,Z2635,Z3756⟩,⟨⟨(R u80 Z802 80),Z7158,(R u80 Z802 80),(R u80 Z802 80)⟩,Z1911,Z2826,Z4862⟩,⟨(R u84 Z1018 84),(R (R Z2162 u46 46) u58 58),(R u126 (R u121 Z2992 121) 126),(R (R Z5347 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5380 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1082,(R u43 Z2249 43),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z5681 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1358,Z2482,Z3505⟩,⟨⟨Z632,(R Z6754 u28 28),Z632,Z632⟩,Z1604,Z2667,Z3821⟩,⟨⟨Z864,Z7286,Z864,Z864⟩,(R u7 Z1990 7),Z2865,(R (R Z4995 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5405 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1139 7),Z2310,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z473,(R (R Z5699 u36 36) u100 100),Z473,Z473⟩,Z1389,(R u121 Z2542 121),Z3642⟩,⟨⟨(R u7 Z719 7),(R Z6891 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u65 Z1698 65),(R Z2713 u100 100),Z3862⟩,⟨⟨(R u84 Z945 84),(R Z7750 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2024,(R (R Z2900 u54 54) u64 64),(R (R Z5205 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5449 u36 36) u100 100),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u71 Z1175 71),(R u126 Z2384 126),Z3326⟩,⟨⟨Z525,Z5837,Z525,Z525⟩,(R u93 Z1484 93),Z2602,Z3708⟩,⟨⟨(R u80 Z787 80),(R Z6996 u28 28),(R u80 Z787 80),(R u80 Z787 80)⟩,Z1765,(R Z2766 u125 125),(R (R Z4792 u26 26) u90 90)⟩,⟨⟨(R u84 Z1006 84),Z7843,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u57 (R u43 Z2095 43) 57),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,(R (R Z5592 u36 36) u100 100),Z334,Z334⟩,Z1223,Z2437,Z3417⟩,⟨⟨(R u80 Z578 80),Z6206,(R u80 Z578 80),(R u80 Z578 80)⟩,(R Z1579 u29 29),Z2647,Z3762⟩,⟨⟨(R u80 Z806 80),Z7165,(R u80 Z806 80),(R u80 Z806 80)⟩,(R (R Z1921 u69 69) u102 102),Z2847,Z4883⟩,⟨(R u84 Z1022 84),Z2183,(R u57 Z3019 57),(R (R Z5351 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5392 u26 26) u90 90),Z35,Z35⟩,(R u30 Z1090 30),Z2261,Z3107⟩,⟨⟨(R u65 Z421 65),(R (R Z5685 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1372,(R u80 Z2489 80),Z3521⟩,⟨⟨(R Z647 u69 69),(R Z6844 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u80 Z1638 80),(R (R Z2689 u20 20) u36 36),Z3826⟩,⟨⟨Z897,(R Z7594 u28 28),Z897,Z897⟩,(R u7 Z1996 7),Z2872,(R (R Z4999 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z5411 u26 26) u90 90),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u7 Z1146 7),Z2323,Z3255⟩,⟨⟨(R Z487 u90 90),(R (R Z5703 u36 36) u100 100),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1393,(R u121 Z2550 121),Z3651⟩,⟨⟨(R u7 Z725 7),Z6895,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u65 Z1704 65),Z2738,Z3875⟩,⟨⟨(R u84 Z952 84),(R Z7755 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2064,Z2910,(R (R Z5235 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5453 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1205 u20 20),(R Z2396 u102 102),Z3351⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5861,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2610,Z3716⟩,⟨⟨(R u80 Z794 80),Z7084,(R u80 Z794 80),(R u80 Z794 80)⟩,(R (R Z1814 u67 67) u100 100),(R u126 Z2800 126),(R (R Z4796 u26 26) u90 90)⟩,⟨(R u84 Z1010 84),(R u121 Z2126 121),(R u121 Z2953 121),(R (R Z5324 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5596 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1227 84),(R Z2449 u107 107),Z3434⟩,⟨⟨(R u80 Z583 80),(R Z6558 u28 28),(R u80 Z583 80),(R u80 Z583 80)⟩,(R u93 Z1583 93),Z2655,Z3778⟩,⟨⟨(R u80 Z810 80),Z7222,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u38 Z1928 38),Z2852,(R (R Z4937 u26 26) u90 90)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2188,(R u57 Z3029 57),(R (R (R (R Z5357 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5362 u26 26) u36 36) u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u93 Z1067 93),(R u43 Z2212 43),(R u121 Z3045 121)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5666 u36 36) u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u121 (R u93 Z1274 93) 121),Z2454,Z3447⟩,⟨⟨(R u80 Z591 80),Z6694,(R u80 Z591 80),(R u80 Z591 80)⟩,(R u93 Z1590 93),Z2660,Z3800⟩,⟨⟨(R u65 Z840 65),(R Z7253 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R u38 Z1949 38) u46 46) u54 54),Z2857,(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5397 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1126 u94 94),(R (R Z2289 u100 100) u107 107),Z3121⟩,⟨⟨(R u65 Z430 65),(R (R Z5691 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1377,Z2507,Z3550⟩,⟨⟨(R u80 Z682 80),Z6879,(R u80 Z682 80),(R u80 Z682 80)⟩,(R u1 Z1663 1),Z2697,Z3835⟩,⟨⟨Z917,Z7719,Z917,Z917⟩,(R u71 Z2013 71),Z2877,(R (R (R (R Z5196 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5416 u26 26) u90 90),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u71 Z1163 71),(R Z2342 u125 125),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z493,Z5768,Z493,Z493⟩,(R u84 Z1429 84),(R (R Z2582 u54 54) u58 58),Z3674⟩,⟨⟨(R u71 Z742 71),Z6900,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1732,Z2748,Z3884⟩,⟨⟨(R u84 Z999 84),(R Z7764 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z2081 u100 100),(R Z2928 u128 128),(R (R Z5253 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5482,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1213 84),(R u43 Z2408 43),Z3359⟩,⟨⟨Z550,Z5958,Z550,Z550⟩,(R u62 (R u30 Z1516 30) 62),Z2620,Z3737⟩,⟨⟨(R u80 Z799 80),Z7146,(R u80 Z799 80),(R u80 Z799 80)⟩,(R u38 Z1879 38),(R u126 Z2816 126),(R (R Z4843 u36 36) u100 100)⟩,⟨(R u84 Z1015 84),(R (R Z2157 u46 46) u58 58),(R u121 Z2962 121),(R (R Z5344 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5377 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u30 Z1078 30),(R u43 Z2245 43),(R u121 Z3057 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5670 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u93 Z1280 93) 121),(R (R (R Z2478 u16 16) u46 46) u64 64),Z3500⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z6719,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u93 Z1595 93),Z2664,Z3806⟩,⟨⟨(R u65 Z854 65),Z7273,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1984 7),Z2862,(R (R Z4949 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5401 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1132 7),(R (R Z2293 u100 100) u107 107),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z453,(R (R Z5696 u36 36) u100 100),Z453,Z453⟩,Z1386,(R u121 Z2535 121),Z3611⟩,⟨⟨(R Z703 u94 94),Z6888,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u65 Z1692 65),(R u84 Z2705 84),Z3859⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z7742 u28 28),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u71 Z2021 71),Z2888,(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z287,(R (R Z5446 u36 36) u100 100),Z287,Z287⟩,(R u71 Z1171 71),(R Z2347 u125 125),Z3322⟩,⟨⟨(R u43 Z509 43),Z5782,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1439,Z2596,Z3691⟩,⟨⟨(R u71 Z749 71),Z6951,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1760 u100 100) u102 102),Z2758,(R (R Z4786 u26 26) u90 90)⟩,⟨⟨(R u84 Z1003 84),(R Z7768 u28 28),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u57 Z2089 57),(R u57 Z2940 57),(R (R (R (R Z5315 u26 26) u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5588 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1220 84),Z2429,Z3386⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z6130 u28 28),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,Z1560,Z2642,Z3759⟩,⟨⟨(R u80 Z803 80),Z7159,(R u80 Z803 80),(R u80 Z803 80)⟩,Z1914,Z2827,Z4863⟩,⟨(R u84 Z1019 84),Z2164,(R u126 (R u121 Z2996 121) 126),(R (R Z5348 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5381 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 Z1084 30),(R u43 Z2252 43),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5682 u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1363 u28 28),(R u80 Z2484 80),Z3506⟩,⟨⟨(R u93 Z635 93),Z6794,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1606,Z2668,Z3823⟩,⟨⟨(R Z887 u20 20),Z7288,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1992 7),Z2866,(R (R Z4996 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5406 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1141 7),(R (R Z2316 u46 46) u61 61),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z479,(R (R Z5700 u36 36) u100 100),Z479,Z479⟩,Z1390,(R u121 Z2544 121),Z3644⟩,⟨⟨(R u7 Z720 7),Z6892,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u65 Z1700 65),Z2719,Z3863⟩,⟨⟨(R u84 Z947 84),(R Z7751 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,Z2030,(R (R Z2904 u54 54) u64 64),(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5450 u36 36) u100 100),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1182,(R u126 Z2386 126),Z3335⟩,⟨⟨Z531,Z5846,Z531,Z531⟩,(R u93 Z1485 93),Z2605,Z3710⟩,⟨⟨(R u80 Z788 80),(R Z6999 u28 28),(R u80 Z788 80),(R u80 Z788 80)⟩,(R (R Z1788 u3 3) u36 36),(R Z2767 u125 125),(R (R Z4793 u26 26) u90 90)⟩,⟨⟨(R u84 Z1007 84),Z7846,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2115 121),(R u121 Z2949 121),(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5593 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1224,Z2441,Z3422⟩,⟨⟨(R u80 Z579 80),Z6434,(R u80 Z579 80),(R u80 Z579 80)⟩,(R u93 Z1580 93),Z2649,Z3763⟩,⟨⟨(R u80 Z807 80),Z7168,(R u80 Z807 80),(R u80 Z807 80)⟩,(R (R Z1922 u69 69) u102 102),Z2848,Z4884⟩,⟨Z1023,Z2185,(R u57 Z3020 57),(R (R (R (R Z5353 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5393 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1093 30),Z2280,Z3117⟩,⟨⟨(R u65 Z422 65),(R (R Z5687 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1373,(R u80 Z2493 80),Z3524⟩,⟨⟨Z652,(R Z6846 u28 28),Z652,Z652⟩,(R u80 Z1640 80),(R (R Z2691 u20 20) u36 36),Z3827⟩,⟨⟨(R u84 Z902 84),(R Z7595 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1997 7),Z2873,(R (R Z5000 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z5412 u26 26) u90 90),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R u7 Z1148 7),Z2325,Z3256⟩,⟨⟨(R Z489 u90 90),(R (R Z5704 u36 36) u100 100),(R Z489 u90 90),(R Z489 u90 90)⟩,(R u84 Z1425 84),(R u121 Z2551 121),Z3663⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6896,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,Z1706,(R (R Z2740 u54 54) u61 61),Z3880⟩,⟨⟨Z958,(R Z7759 u28 28),Z958,Z958⟩,Z2076,Z2911,(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5465,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1207 u20 20),Z2401,Z3352⟩,⟨⟨(R (R Z544 u67 67) u107 107),Z5862,(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2611,Z3718⟩,⟨⟨(R u80 Z795 80),Z7107,(R u80 Z795 80),(R u80 Z795 80)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u126 Z2803 126),(R (R Z4797 u26 26) u90 90)⟩,⟨(R u84 Z1011 84),(R u121 Z2128 121),(R u121 Z2955 121),(R (R Z5325 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z5610,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1228,(R Z2450 u107 107),Z3441⟩,⟨⟨(R u80 Z584 80),(R Z6562 u28 28),(R u80 Z584 80),(R u80 Z584 80)⟩,Z1584,Z2656,Z3780⟩,⟨⟨Z811,Z7223,Z811,Z811⟩,(R u38 Z1931 38),Z2853,(R (R Z4939 u26 26) u90 90)⟩,⟨(R u93 Z1051 93),(R u43 Z2194 43),(R u57 (R u43 Z3030 43) 57),(R (R (R (R Z5358 u26 26) u36 36) u90 90) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23100 ok23100)
