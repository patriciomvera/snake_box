import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s26811 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855256905078282829868) (lf 155653) (lf 155653)) (node (lf 3288702989) (lf 9150621005030519259220) (lf 3288702989) (lf 3288702989)) (node (lf 1794139) (lf 936853181466968126) (lf 1794139) (lf 1794139)) (lf 3195179)) (node (node (lf 3422773267) (lf 128654940913716) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 828750301493461000) (lf 105015777091735) (lf 105015777091735)) (lf 15571132642) (lf 3375473)) (node (node (lf 18143888236557) (lf 8855355989767643299894) (lf 18143888236557) (lf 18143888236557)) (node (lf 6778560517) (lf 15570763796) (lf 6778560517) (lf 6778560517)) (lf 62129856716849) (lf 8633778871607937433624)) (node (node (lf 15369347237) (lf 139652339056726) (lf 15369347237) (lf 15369347237)) (node (lf 101553901350691461298487312) (lf 855774093717782564) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114587327) (lf 9371720694350722990108))) (node (node (node (lf 4630618117) (lf 136350985551916) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 9150666042126304673878) (lf 7449600047) (lf 7449600047)) (node (lf 53332690001999) (lf 127557845893182) (lf 53332690001999) (lf 53332690001999)) (lf 3408201)) (node (node (lf 83418980732527781374738436) (lf 8855392017465150701620) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 936849886690279432) (lf 16711622837) (lf 16711622837)) (lf 131407143297191) (lf 3506553)) (node (node (lf 1826977) (lf 9150666024534118629430) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 118759605059606) (lf 1663051) (lf 1663051)) (lf 679987) (lf 9371756720948718764056)) (node (node (lf 15503646887) (lf 131956697071716) (lf 15503646887) (lf 15503646887)) (node (lf 14698602707) (lf 7674701309857208188966) (lf 14698602707) (lf 14698602707)) (lf 3318163) (lf 7822257242551085383708))) (node (node (node (lf 10201669764) (lf 8855419034664868462636) (lf 10201669764) (lf 10201669764)) (node (lf 92484965266054652776169490) (lf 9150666047623862812768) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 193520556818512) (lf 8191291228506517274698) (lf 193520556818512) (lf 193520556818512)) (lf 3424599)) (node (node (lf 963870386017198226) (lf 8855446060660679245876) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 483357) (lf 972891877848776712) (lf 483357) (lf 483357)) (lf 1117024664621465828) (lf 11543085067)) (node (node (lf 1335331) (lf 8634031091878768312378) (lf 1335331) (lf 1335331)) (node (lf 44535388921925) (lf 828753601236353050) (lf 44535388921925) (lf 44535388921925)) (lf 8523800631) (lf 7822338305145354944536)) (node (node (lf 12416589961) (lf 8265105227498765598796) (lf 12416589961) (lf 12416589961)) (node (lf 1769685) (lf 1071957878195994672) (lf 1769685) (lf 1769685)) (lf 3162383) (lf 8486457122796149047324))) (node (node (node (lf 112161729912964) (lf 8043600170231632674868) (lf 112161729912964) (lf 112161729912964)) (node (lf 1387137825643986964) (lf 828739306377019400) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 7181492323) (lf 3375461)) (node (node (lf 972878685320454294) (lf 9371783759039157452854) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4765294659) (lf 891795194289242132) (lf 4765294659) (lf 4765294659)) (lf 69826572574827) (lf 14630469643)) (node (node (lf 55528894275619) (lf 117661971955796) (lf 55528894275619) (lf 55528894275619)) (node (lf 5302214727) (lf 127555698163744) (lf 5302214727) (lf 5302214727)) (lf 25233924214) (lf 9371927857734559154200)) (node (node (lf 129204227498147) (lf 8043744303011894837332) (lf 129204227498147) (lf 129204227498147)) (node (lf 9076770979996205891734) (lf 118760544862278) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083) (lf 98967589650476)))) (node (node (node (node (lf 1204357) (lf 8855274919476792344620) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 9371999948313946046548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1558297154224275530) (lf 1071961172301348926) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309873)) (node (node (lf 945853788618670227) (lf 7822338320538517733428) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361651925158) (lf 972865489569316872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15571132580) (lf 3482023)) (node (node (lf 18143888187405) (lf 9150539923744552026166) (lf 18143888187405) (lf 18143888187405)) (node (lf 5839052867) (lf 127556100014100) (lf 5839052867) (lf 5839052867)) (lf 16175194345) (lf 6641602569237720039448)) (node (node (lf 99517413499013) (lf 128657491050586) (lf 99517413499013) (lf 99517413499013)) (node (lf 16107839692) (lf 127557845680164) (lf 16107839692) (lf 16107839692)) (lf 1148553160883421374) (lf 8043591149838238384156))) (node (node (node (lf 9463472261) (lf 8855355984270085161004) (lf 9463472261) (lf 9463472261)) (node (lf 1369155862660497452) (lf 8855446081551400173658) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 69825364451407) (lf 127556636950596) (lf 69825364451407) (lf 69825364451407)) (lf 3391821)) (node (node (lf 47832447000599) (lf 8265105214304626065460) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 1071957875511640072) (lf 1531963) (lf 1531963)) (lf 9076843046387410583718) (lf 3416479)) (node (node (lf 1564823) (lf 117660227125306) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 855766397136388118) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023603) (lf 9150422813661565763608)) (node (node (lf 15637733541) (lf 131956831289446) (lf 15637733541) (lf 15637733541)) (node (lf 14698569875) (lf 127555698245674) (lf 14698569875) (lf 14698569875)) (lf 3514795) (lf 119857237147676))) (node (node (node (lf 614411) (lf 9150593961442522431532) (lf 614411) (lf 614411)) (node (lf 12148170899) (lf 8855473108646722584676) (lf 12148170899) (lf 12148170899)) (node (lf 15101321433) (lf 8781650092559614853200) (lf 15101321433) (lf 15101321433)) (lf 3440987)) (node (node (lf 18143619768329) (lf 8634103146174271488052) (lf 18143619768329) (lf 18143619768329)) (node (lf 1423169371576303644) (lf 1071984263790706696) (lf 1423169371576303644) (lf 1423169371576303644)) (lf 1630363545429098570) (lf 12080021515)) (node (node (lf 3422871587) (lf 9150611983537613340730) (lf 3422871587) (lf 3422871587)) (node (lf 1495239061920104460) (lf 7674701303260138422298) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 17114800375) (lf 8855355973274968883224)) (node (node (lf 828759099600830600) (lf 8265123241897275113548) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12618104422856248672278) (lf 118759067516976) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293455) (lf 9371900838335818137628))) (node (node (node (lf 1140957193) (lf 9371765743541136310324) (lf 1140957193) (lf 1140957193)) (node (lf 12148162724) (lf 891787497707831304) (lf 12148162724) (lf 12148162724)) (lf 15369789635) (lf 3506533)) (node (node (lf 10404368996933625331722) (lf 119858981978166) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14161600707) (lf 87965493886996) (lf 14161600707) (lf 14161600707)) (lf 69826438324327) (lf 15301640203)) (node (node (lf 10773132750418740527108) (lf 126458065109076) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449862223) (lf 1044939577892519968) (lf 7449862223) (lf 7449862223)) (lf 16712016057) (lf 9150620972045170425880)) (node (node (lf 128654404575394) (lf 9150548947436481200212) (lf 128654404575394) (lf 128654404575394)) (node (lf 136903762043093) (lf 936859785516154954) (lf 136903762043093) (lf 136903762043093)) (lf 3244321) (lf 8264952087519248678956)))) (node (node (node (node (lf 1597587) (lf 116559775957036) (lf 1597587) (lf 1597587)) (node (lf 96768634421388) (lf 8412697199984778100822) (lf 96768634421388) (lf 96768634421388)) (node (lf 122060489244874) (lf 8781541996272953114686) (lf 122060489244874) (lf 122060489244874)) (lf 3424567)) (node (node (lf 29139004497941) (lf 8412634130898297126964) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 828753600028393480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13208400242012121219142) (lf 3473779)) (node (node (lf 87971467575436) (lf 9371909859828724056118) (lf 87971467575436) (lf 87971467575436)) (node (lf 15436669122) (lf 828750302432985110) (lf 15436669122) (lf 15436669122)) (lf 16175145169) (lf 8855211858086892765208)) (node (node (lf 8412526040113556504708) (lf 125359358771296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107603027) (lf 891813892429758502) (lf 6107603027) (lf 6107603027)) (lf 2040049) (lf 8633886960198017777692))) (node (node (node (lf 73735) (lf 8043744281021662281772) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 8855491117547673960538) (lf 16174686381) (lf 16174686381)) (node (lf 15101321435) (lf 130856380121156) (lf 15101321435) (lf 15101321435)) (lf 3178833)) (node (node (lf 10256777044238822162438) (lf 8265123228703135580212) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911211163) (lf 972881982243979272) (lf 105015911211163) (lf 105015911211163)) (lf 136904835916005) (lf 3441023)) (node (node (lf 53328528777241) (lf 126456320278586) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314784459) (lf 936831191234412566) (lf 129207314784459) (lf 129207314784459)) (lf 135255098540210) (lf 119856968712216)) (node (node (lf 12416508041) (lf 136355146301546) (lf 12416508041) (lf 12416508041)) (node (lf 186922681647172) (lf 1044939578563608618) (lf 186922681647172) (lf 186922681647172)) (lf 3211529) (lf 128653330300956))) (node (node (node (lf 81000833945388945089052676) (lf 9150638997438796218412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 9371999957110039068772) (lf 12550824099) (lf 12550824099)) (lf 123709622460577) (lf 3318163)) (node (node (lf 101715631349911) (lf 9150620987438333214772) (lf 101715631349911) (lf 101715631349911)) (node (lf 1432179320012849198) (lf 972867688861040652) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 13355938164155175485482) (lf 12482723851)) (node (node (lf 12013838499) (lf 119860458373196) (lf 12013838499) (lf 12013838499)) (node (lf 13960323274) (lf 972868789714862112) (lf 13960323274) (lf 13960323274)) (lf 17114783975) (lf 8855392002071987912728)) (node (node (lf 1044936280432230536) (lf 8855464088253328293964) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119311441748119) (lf 1071961177267748926) (lf 119311441748119) (lf 119311441748119)) (lf 3211543) (lf 8265123215508996046876))) (node (node (node (lf 2214731785) (lf 9371783757939645825076) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680279) (lf 828744803935240200) (lf 34638307680279) (lf 34638307680279)) (lf 15504007331) (lf 3457383)) (node (node (lf 102814874558611) (lf 128655075131446) (lf 102814874558611) (lf 102814874558611)) (node (lf 1017928978064261315) (lf 999887084514967572) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 132507192090855) (lf 16107044875)) (node (node (lf 11611185315) (lf 139652204838996) (lf 11611185315) (lf 11611185315)) (node (lf 62128917192783) (lf 828753601907441700) (lf 62128917192783) (lf 62128917192783)) (lf 2089087) (lf 6641602571436743295004)) (node (node (lf 1417261) (lf 9371927890719907987540) (lf 1417261) (lf 1417261)) (node (lf 123709622493337) (lf 127557308973136) (lf 123709622493337) (lf 123709622493337)) (lf 3195173) (lf 9150395803058917769260)))) (node (node (node (node (lf 1409359877) (lf 125355869110316) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 9150593984532266614870) (lf 7449485359) (lf 7449485359)) (node (lf 1826911) (lf 8191291221909447508030) (lf 1826911) (lf 1826911)) (lf 3277117)) (node (node (lf 46732801155093) (lf 8265096207105371308084) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 855785093397463048) (lf 12416639129) (lf 12416639129)) (lf 131407277777095) (lf 3408249)) (node (node (lf 10738704524) (lf 8634103147273783115830) (lf 10738704524) (lf 10738704524)) (node (lf 4765294601) (lf 972867689532129302) (lf 4765294601) (lf 4765294601)) (lf 974947) (lf 8486313005409049673752)) (node (node (lf 10847144907794593103878) (lf 136354475212896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430150867) (lf 999900283486847014) (lf 14430150867) (lf 14430150867)) (lf 3162371) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 9371909854331165917228) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 9372063002007264231514) (lf 3959873587) (lf 3959873587)) (node (lf 17114587351) (lf 999917877820375110) (lf 17114587351) (lf 17114587351)) (lf 3424597)) (node (node (lf 12282175639) (lf 9150566944242804670516) (lf 12282175639) (lf 12282175639)) (node (lf 104466155389082) (lf 127552476184584) (lf 104466155389082) (lf 104466155389082)) (lf 16712016103) (lf 10200743943)) (node (node (lf 10805813401) (lf 139650460008506) (lf 10805813401) (lf 10805813401)) (node (lf 128657491853515) (lf 1044949472826228758) (lf 128657491853515) (lf 128657491853515)) (lf 8121147479) (lf 128653061865496)) (node (node (lf 15637815461) (lf 139654620758136) (lf 15637815461) (lf 15637815461)) (node (lf 186922681532436) (lf 891813893100847152) (lf 186922681532436) (lf 186922681532436)) (lf 3195149) (lf 8265060165114212745244))) (node (node (node (lf 112711552835717) (lf 6863008549512073887796) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187621) (lf 9372063008604333998182) (lf 3557187621) (lf 3557187621)) (lf 1859683) (lf 3440993)) (node (node (lf 119307817394313) (lf 9371999930721760002100) (lf 119307817394313) (lf 119307817394313)) (node (lf 140200551866551) (lf 118759604977676) (lf 140200551866551) (lf 140200551866551)) (lf 130857656139946) (lf 14227767307)) (node (node (lf 15235113123) (lf 128656551526476) (lf 15235113123) (lf 15235113123)) (node (lf 13960323212) (lf 891813892027105312) (lf 13960323212) (lf 13960323212)) (lf 16577781943) (lf 8265105198911463276568)) (node (node (lf 58827831877675) (lf 9371999943915899535436) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311441649815) (lf 122058139484228) (lf 119311441649815) (lf 119311441649815)) (lf 3326231) (lf 8634103132980131954716))) (node (node (node (lf 5436219409) (lf 119858847760436) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 972859992011096072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 195719848542276) (lf 3457387)) (node (node (lf 120409073868947) (lf 7822338321638029361206) (lf 120409073868947) (lf 120409073868947)) (node (lf 5704884293) (lf 108863999754260) (lf 5704884293) (lf 5704884293)) (lf 139654084813034) (lf 85772107743256)) (node (node (lf 125905692565667) (lf 126458199326806) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750395921) (lf 891813892295540772) (lf 53331750395921) (lf 53331750395921)) (lf 1720444884563509310) (lf 7895981168451274506268)) (node (node (lf 3020251173) (lf 9150611997831264501844) (lf 3020251173) (lf 3020251173)) (node (lf 9150593986187843240088) (lf 130856380727406) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211559) (lf 8043600165833586163756))))) (node (node (node (node (node (lf 286725) (lf 9371765739143089799212) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 9371981933915436531796) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909905995) (lf 118760007041086) (lf 52232909905995) (lf 52232909905995)) (lf 3178801)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 720650711733633032) (lf 100617327796375) (lf 100617327796375)) (lf 127558718603428) (lf 3408241)) (node (node (lf 2214830107) (lf 9150503894947532996662) (lf 2214830107) (lf 2214830107)) (node (lf 55531042086981) (lf 130854232637460) (lf 55531042086981) (lf 55531042086981)) (lf 202317723713616) (lf 8855139800492854706200)) (node (node (lf 12148056197) (lf 123159932829786) (lf 12148056197) (lf 12148056197)) (node (lf 132506252353741) (lf 7674701308757696561188) (lf 132506252353741) (lf 132506252353741)) (lf 140204310388959) (lf 6715425576528734748700))) (node (node (node (lf 2483200005) (lf 139649520484396) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 9372026971011221946454) (lf 1450033) (lf 1450033)) (node (lf 69825498701911) (lf 1071975471321563198) (lf 69825498701911) (lf 69825498701911)) (lf 3195211)) (node (node (lf 83418980840616371454885892) (lf 9150539922645040398388) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136901614280857) (lf 118759604944904) (lf 136901614280857) (lf 136901614280857)) (lf 9076870068535266394310) (lf 3539321)) (node (node (lf 1269911) (lf 9372062982216054931510) (lf 1269911) (lf 1269911)) (node (lf 58829979623499) (lf 999900282413105174) (lf 58829979623499) (lf 58829979623499)) (lf 1666396739890462770) (lf 100065759117336)) (node (node (lf 126456052375714) (lf 136354743648356) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430134467) (lf 972881984257245222) (lf 14430134467) (lf 14430134467)) (lf 3350935) (lf 112160655638556))) (node (node (node (lf 106507) (lf 9150566939844758159404) (lf 106507) (lf 106507)) (node (lf 12282405043) (lf 9372026976508780085344) (lf 12282405043) (lf 12282405043)) (node (lf 193520556818464) (lf 127557845991498) (lf 193520556818464) (lf 193520556818464)) (lf 3490135)) (node (node (lf 1253401) (lf 9150593965840568942644) (lf 1253401) (lf 1253401)) (node (lf 434221) (lf 1044949471886704648) (lf 434221) (lf 434221)) (lf 1925227) (lf 819754091852234759)) (node (node (lf 2617548835) (lf 9150539925943575281722) (lf 2617548835) (lf 2617548835)) (node (lf 42336231399437) (lf 828759098794573850) (lf 42336231399437) (lf 42336231399437)) (lf 7986798679) (lf 8265060162915189489688)) (node (node (lf 15637881009) (lf 8412679180088710447180) (lf 15637881009) (lf 15637881009)) (node (lf 1761367) (lf 855780690787549232) (lf 1761367) (lf 1761367)) (lf 3211535) (lf 8634031075386093895708))) (node (node (node (lf 918828892453707908) (lf 8264961099116549947444) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 101164196724744) (lf 101716973740197) (lf 101716973740197)) (lf 7181459523) (lf 3391845)) (node (node (lf 972878684850667656) (lf 112162400469046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 5033730115) (lf 118757322309652) (lf 5033730115) (lf 5033730115)) (lf 62129856929871) (lf 15033171975)) (node (node (lf 55528894341157) (lf 119860995244116) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 855771894694527008) (lf 6375989323) (lf 6375989323)) (lf 25233924214) (lf 8855446045267516456984)) (node (node (lf 129205167038635) (lf 8265105231896812109908) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061472918) (lf 999907981276201030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293467) (lf 7822230229749414133804)))) (node (node (node (node (lf 1335429) (lf 9150422824656682041388) (lf 1335429) (lf 1335429)) (node (lf 96768634470564) (lf 9150666041026793046100) (lf 96768634470564) (lf 96768634470564)) (node (lf 1558297154224275482) (lf 7674737351848366751806) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309875)) (node (node (lf 29138736029715) (lf 7896125296833490157620) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 1044923083607244808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892455) (lf 3359091)) (node (node (lf 2214830101) (lf 8412679167994082541622) (lf 2214830101) (lf 2214830101)) (node (lf 6912925767) (lf 118761215098900) (lf 6912925767) (lf 6912925767)) (lf 132507192074449) (lf 94568200896536)) (node (node (lf 125906229502117) (lf 131956025983066) (lf 125906229502117) (lf 125906229502117)) (node (lf 16107962577) (lf 828759099599880230) (lf 16107962577) (lf 16107962577)) (lf 2089209) (lf 8264952078723155656732))) (node (node (node (lf 11074084997) (lf 9150503889449974857772) (lf 11074084997) (lf 11074084997)) (node (lf 11216124826914795126800) (lf 9150593986731289870426) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12913153249393756520526) (lf 118761215098948) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3440973)) (node (node (lf 10256632912558071889926) (lf 8412679166894570913844) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11584834533905444192282) (lf 855758700554993672) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 9076870068535266164902) (lf 3359103)) (node (node (lf 1826967) (lf 119859250413626) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 7674701301061115166742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1859795) (lf 112160387203096)) (node (node (lf 12416589991) (lf 136354877866086) (lf 12416589991) (lf 12416589991)) (node (lf 8043744303020015894674) (lf 1071957877793341482) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3547567) (lf 123155772080156))) (node (node (node (lf 1155085) (lf 9371954890327439704108) (lf 1155085) (lf 1155085)) (node (lf 12550856883) (lf 9371981942711529554020) (lf 12550856883) (lf 12550856883)) (node (lf 123710025179297) (lf 127558248759390) (lf 123710025179297) (lf 123710025179297)) (lf 3473755)) (node (node (lf 18143619751945) (lf 8855464075059188760628) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 6272586616372495335436) (lf 1564735) (lf 1564735)) (lf 1630363545429098538) (lf 12214255623)) (node (node (lf 6644097059) (lf 9372062984415078187066) (lf 6644097059) (lf 6644097059)) (node (lf 1495237412451287052) (lf 127557845598234) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16712130791) (lf 8412670144302153367576)) (node (node (lf 1044936280432230564) (lf 9150593979034708475980) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12618104419007622332438) (lf 104465953226814) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326223) (lf 8265105201110486532124))) (node (node (node (lf 2214731789) (lf 102266661453876) (lf 2214731789) (lf 2214731789)) (node (lf 12349513892) (lf 936823494652624904) (lf 12349513892) (lf 12349513892)) (lf 15369789603) (lf 3359079)) (node (node (lf 10537361555) (lf 123157516910646) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 891800691847462932) (lf 15235342531) (lf 15235342531)) (lf 61030076833839) (lf 15435874315)) (node (node (lf 10773348927599370608674) (lf 128657088397396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1712209) (lf 8191291205416773091360) (lf 1712209) (lf 1712209)) (lf 16711884985) (lf 9150638986443679940632)) (node (node (lf 128655344107691) (lf 9371909876321398472788) (lf 128655344107691) (lf 128655344107691)) (node (lf 119311441764505) (lf 127556906319946) (lf 119311441764505) (lf 119311441764505)) (lf 3277089) (lf 8412526040109193527340)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 8855419057754612645974) (lf 3288719403) (lf 3288719403)) (node (lf 122060489244826) (lf 972888582937722942) (lf 122060489244826) (lf 122060489244826)) (lf 3522871)) (node (node (lf 46731190542357) (lf 8855355988668131672116) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 828755799051681800) (lf 12416639157) (lf 12416639157)) (lf 13208400242012121219110) (lf 3506547)) (node (node (lf 10738704538) (lf 8486511180285328752694) (lf 10738704538) (lf 10738704538)) (node (lf 126458200121538) (lf 972865490508840982) (lf 126458200121538) (lf 126458200121538)) (lf 132506789224625) (lf 9150359763266782461976)) (node (node (lf 1368103) (lf 126458870415456) (lf 1368103) (lf 1368103)) (node (lf 6107619411) (lf 909828290939273254) (lf 6107619411) (lf 6107619411)) (lf 2040033) (lf 8855247889082935050268))) (node (node (node (lf 188423) (lf 8265105209906579554348) (lf 188423) (lf 188423)) (node (lf 16107577516) (lf 9150639022727563657306) (lf 16107577516) (lf 16107577516)) (node (lf 140202699612375) (lf 127558247759940) (lf 140202699612375) (lf 140202699612375)) (lf 3342673)) (node (node (lf 10268893331) (lf 8412697181293080428596) (lf 10268893331) (lf 10268893331)) (node (lf 102816351084699) (lf 1044939576281907208) (lf 102816351084699) (lf 102816351084699)) (lf 15638257893) (lf 3473791)) (node (node (lf 53328528744465) (lf 128655343566906) (lf 53328528744465) (lf 53328528744465)) (node (lf 129207314768067) (lf 127553415708694) (lf 129207314768067) (lf 129207314768067)) (lf 2023543) (lf 123155503644696)) (node (node (lf 15637880999) (lf 139653681234026) (lf 15637880999) (lf 15637880999)) (node (lf 186922681647124) (lf 8781505956480817807402) (lf 186922681647124) (lf 186922681647124)) (lf 3227913) (lf 131951865233436))) (node (node (node (lf 81000834017446539126980612) (lf 9371999926323713490988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 9372026978707803340900) (lf 12550824083) (lf 12550824083)) (lf 15101272225) (lf 3342687)) (node (node (lf 119307817394327) (lf 9371981916323250487348) (lf 119307817394327) (lf 119307817394327)) (node (lf 1432213954964701230) (lf 828753600296828940) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 131407411765419) (lf 13690830855)) (node (node (lf 11476983971) (lf 123158993305676) (lf 11476983971) (lf 11476983971)) (node (lf 114362968260748) (lf 7010555469509138186272) (lf 114362968260748) (lf 114362968260748)) (lf 17114783959) (lf 9150539907251877609496)) (node (node (lf 1044936280432214152) (lf 9150611993433217990732) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 122610110881991) (lf 108863999754308) (lf 122610110881991) (lf 122610110881991)) (lf 3227927) (lf 8855446047466539712540))) (node (node (node (lf 3288473609) (lf 112162266251316) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 675614715459846152) (lf 30239992635415) (lf 30239992635415)) (lf 15772442819) (lf 3359083)) (node (node (lf 120407060603027) (lf 131953610063926) (lf 120407060603027) (lf 120407060603027)) (node (lf 5704818755) (lf 127554086502420) (lf 5704818755) (lf 5704818755)) (lf 140203773485287) (lf 16643981323)) (node (node (lf 12148056227) (lf 119861129461846) (lf 12148056227) (lf 12148056227)) (node (lf 6510223437) (lf 972870989006585892) (lf 6510223437) (lf 6510223437)) (lf 69826438225983) (lf 6715389547731715719196)) (node (node (lf 26941055131685) (lf 9371954912317672259668) (lf 26941055131685) (lf 26941055131685)) (node (lf 136903762026649) (lf 1071971072872398928) (lf 136903762026649) (lf 136903762026649)) (lf 3227941) (lf 9371756731943835041836)))) (node (node (node (node (lf 2483101701) (lf 126455380754476) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 8634103164865969160278) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034775) (lf 1044949475510583358) (lf 53332690034775) (lf 53332690034775)) (lf 3277119)) (node (node (lf 46732801187861) (lf 8412670159695316156468) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 101164197117960) (lf 16711622839) (lf 16711622839)) (lf 135805324288199) (lf 3424633)) (node (node (lf 1319067) (lf 8855464076158700388406) (lf 1319067) (lf 1319067)) (node (lf 5436399625) (lf 828753600967917590) (lf 5436399625) (lf 5436399625)) (lf 974931) (lf 8633886957998994522136)) (node (node (lf 10847144912193109417990) (lf 139653010145376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698586323) (lf 127555698212902) (lf 14698586323) (lf 14698586323)) (lf 3195139) (lf 9150404801462079504412))) (node (node (node (lf 1677860873) (lf 8265123224305089069100) (lf 1677860873) (lf 1677860873)) (node (lf 3691405347) (lf 9150612004428334268512) (lf 3691405347) (lf 3691405347)) (node (lf 1144037465621479638) (lf 127557845958726) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3473749)) (node (node (lf 118209782161559) (lf 9371927873127721943092) (lf 118209782161559) (lf 118209782161559)) (node (lf 102816283967642) (lf 972886380290555912) (lf 102816283967642) (lf 102816283967642)) (lf 16175145189) (lf 10469212167)) (node (node (lf 15100813469) (lf 8633995063081749282874) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173263995074) (lf 127557845565462) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8121147447) (lf 131951596797976)) (node (node (lf 12416491657) (lf 8412670172889455689804) (lf 12416491657) (lf 12416491657)) (node (lf 14497259730) (lf 936849889374634032) (lf 14497259730) (lf 14497259730)) (lf 3244301) (lf 8855355975473992138780))) (node (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187605) (lf 9150666053121420951658) (lf 3557187605) (lf 3557187605)) (lf 6913040483) (lf 3473761)) (node (node (lf 119309428072601) (lf 9372062981116543303732) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114325179) (lf 127555697999884) (lf 17114325179) (lf 17114325179)) (lf 129207784521898) (lf 14362001415)) (node (node (lf 8338730055520019054755) (lf 131955086458956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 936849888300892192) (lf 5436465227) (lf 5436465227)) (lf 16577650871) (lf 9150548914451132366872)) (node (node (lf 90067113590792198824411146) (lf 9150666036628746534988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798002144061571270) (lf 15570763844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3490073) (lf 9150611967044938924060))) (node (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1044917586049024008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 195719848542244) (lf 3506539)) (node (node (lf 981886983818403986) (lf 7896125297933001785398) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6778626117) (lf 114361557975060) (lf 6778626117) (lf 6778626117)) (lf 139654084813030) (lf 8264843990133075312664)) (node (node (lf 125906229436579) (lf 128657222615126) (lf 125906229436579) (lf 125906229436579)) (node (lf 7584096337) (lf 936849888569327652) (lf 7584096337) (lf 7584096337)) (lf 1720444884026638398) (lf 8633850931400998748188)) (node (node (lf 24741897609229) (lf 9371972926716181774420) (lf 24741897609229) (lf 24741897609229)) (node (lf 1117012018962530456) (lf 1071978769453793374) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3227943) (lf 8264961094718503436332))))) (node (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 8855491114249139077204) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909905947) (lf 999903577189679166) (lf 52232909905947) (lf 52232909905947)) (lf 3211569)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 7305631303900850290696) (lf 105015642742935) (lf 105015642742935)) (lf 127558718603428) (lf 3441009)) (node (node (lf 15944730714125) (lf 8412670160794827784246) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150469) (lf 104458168549396) (lf 55530505150469) (lf 55530505150469)) (lf 202317723713584) (lf 9150287705672744402968)) (node (node (lf 15369412773) (lf 125358956118106) (lf 15369412773) (lf 15369412773)) (node (lf 131956429430988) (lf 972881984123027492) (lf 131956429430988) (lf 131956429430988)) (lf 140204310388927) (lf 98966515908636))) (node (node (node (lf 4630683653) (lf 8043699245025388494892) (lf 4630683653) (lf 4630683653)) (node (lf 62125695672337) (lf 9372062999808240975958) (lf 62125695672337) (lf 62125695672337)) (node (lf 69825498701903) (lf 1071984267414585406) (lf 69825498701903) (lf 69825498701903)) (lf 3293515)) (node (node (lf 1237015) (lf 9371900851529957670964) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 999900281473581064) (lf 16711622809) (lf 16711622809)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 1564827) (lf 112162668904506) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 127555698081814) (lf 58829979639883) (lf 58829979639883)) (lf 2023651) (lf 9150404799263056248856)) (node (node (lf 12416508069) (lf 139653278580836) (lf 12416508069) (lf 12416508069)) (node (lf 14430134419) (lf 127557845696550) (lf 14430134419) (lf 14430134419)) (lf 3449251) (lf 116558702215196))) (node (node (node (lf 221195) (lf 9371927868729675431980) (lf 221195) (lf 221195)) (node (lf 12550840499) (lf 9372063005305799114848) (lf 12550840499) (lf 12550840499)) (node (lf 193520556703776) (lf 999917878491463760) (lf 193520556703776) (lf 193520556703776)) (lf 3359067)) (node (node (lf 18143619768341) (lf 9371954894725486215220) (lf 18143619768341) (lf 18143619768341)) (node (lf 434205) (lf 127557845450760) (lf 434205) (lf 434205)) (lf 61030076801099) (lf 819754091852234763)) (node (node (lf 2885984291) (lf 8412679170193105797178) (lf 2885984291) (lf 2885984291)) (node (lf 44535388872717) (lf 101165405077530) (lf 44535388872717) (lf 44535388872717)) (lf 7986798647) (lf 8412634115505134338072)) (node (node (lf 15637815433) (lf 8634040108973627719756) (lf 15637815433) (lf 15637815433)) (node (lf 52232641372183) (lf 972881984928333872) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 8855392004271011168284))) (node (node (node (lf 385041) (lf 8412535051706494795828) (lf 385041) (lf 385041)) (node (lf 101167217918116) (lf 855758700151996424) (lf 101167217918116) (lf 101167217918116)) (lf 15504023779) (lf 3424613)) (node (node (lf 1269787) (lf 116560447045686) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 127553415331860) (lf 5033746499) (lf 5033746499)) (lf 62129856929839) (lf 15033171979)) (node (node (lf 55528357404677) (lf 123159530176596) (lf 55528357404677) (lf 55528357404677)) (node (lf 7449731147) (lf 7674701306558673305632) (lf 7449731147) (lf 7449731147)) (lf 3080313) (lf 9371954879332323426328)) (node (node (lf 129205167022243) (lf 8412679184486756958292) (lf 129205167022243) (lf 129205167022243)) (node (lf 9076798001593970114710) (lf 127556637884486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178785) (lf 7896017206044386557996)))) (node (node (node (node (lf 1597573) (lf 9371783753541599313964) (lf 1597573) (lf 1597573)) (node (lf 96768634470540) (lf 9372026969911710318676) (lf 96768634470540) (lf 96768634470540)) (node (lf 1558297154224209946) (lf 972886383914434622) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391797)) (node (node (lf 46730922074131) (lf 8043699249423435006004) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 828752500516749320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029808365639) (lf 3391859)) (node (node (lf 1946329101) (lf 8486466144289054965814) (lf 1946329101) (lf 1946329101)) (node (lf 127008023044291) (lf 15571025940) (lf 127008023044291) (lf 127008023044291)) (lf 16175194321) (lf 7822194189957278826520)) (node (node (lf 125905692565637) (lf 136354072559706) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728595) (lf 855785095410728998) (lf 1728595) (lf 1728595)) (lf 2089201) (lf 8412526031313100505116))) (node (node (node (lf 11074117765) (lf 8412670155297269645356) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914795126800) (lf 8855464095949909688410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12913288357932668993614) (lf 127557308121156) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3457357)) (node (node (lf 10256777027746147745798) (lf 9150548929844295155764) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015911276715) (lf 7305766411889671651336) (lf 105015911276715) (lf 105015911276715)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 1827007) (lf 123157785346106) (lf 1827007) (lf 1827007)) (node (lf 120410282221763) (lf 1044939577221431318) (lf 120410282221763) (lf 120410282221763)) (lf 1859763) (lf 116558433779736)) (node (node (lf 11879637129) (lf 139653412798566) (lf 11879637129) (lf 11879637129)) (node (lf 1744981) (lf 855777392252665898) (lf 1744981) (lf 1744981)) (lf 3383707) (lf 125354795368476))) (node (node (node (lf 42334217805837) (lf 9150611975841031946284) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388643) (lf 8855491123045232099428) (lf 12282388643) (lf 12282388643)) (lf 15101321377) (lf 3490139)) (node (node (lf 1261021641035644936) (lf 9150611980239078457396) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216705591) (lf 7453178237092054122508) (lf 69823216705591) (lf 69823216705591)) (lf 1630363545428901930) (lf 12214255627)) (node (node (lf 11208532131) (lf 116561923440716) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920055308) (lf 972867690203217952) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16712130775) (lf 8486457120597125791768)) (node (node (lf 1044931881714614408) (lf 9371954907919625748556) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12618104422856248573974) (lf 118760007991358) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227925) (lf 8412679153700431380508))) (node (node (node (lf 3288473613) (lf 8855274923874838855732) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 118756382769160) (lf 1499191) (lf 1499191)) (lf 15772475619) (lf 3408231)) (node (node (lf 12550643867) (lf 125356540198966) (lf 12550643867) (lf 12550643867)) (node (lf 14161633475) (lf 936836688792256532) (lf 14161633475) (lf 14161633475)) (lf 110620845065368920025317422) (lf 15704342535)) (node (node (lf 10773348923200854310916) (lf 131955623329876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223439) (lf 127557845647392) (lf 6510223439) (lf 6510223439)) (lf 136904835801273) (lf 9150666008041444212760)) (node (node (lf 1053944578930204834) (lf 8265123246295321624660) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709622509721) (lf 118761215950928) (lf 123709622509721) (lf 123709622509721)) (lf 3326241) (lf 8633886968994110799916)))) (node (node (node (node (lf 106663500726404) (lf 119858310889516) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719399) (lf 9150566962934502342742) (lf 3288719399) (lf 3288719399)) (node (lf 122060489179290) (lf 1044946176975650878) (lf 122060489179290) (lf 122060489179290)) (lf 3391803)) (node (node (lf 29138736029701) (lf 9150503893848021368884) (lf 29138736029701) (lf 29138736029701)) (node (lf 101717107974297) (lf 828759097586614280) (lf 101717107974297) (lf 101717107974297)) (lf 13208400238163494748198) (lf 3252619)) (node (node (lf 87971467575436) (lf 9150593966940080570422) (lf 87971467575436) (lf 87971467575436)) (node (lf 15436792007) (lf 1044923084546768918) (lf 15436792007) (lf 15436792007)) (lf 16174948529) (lf 98966247473176)) (node (node (lf 56628540203047) (lf 128657893703776) (lf 56628540203047) (lf 56628540203047)) (node (lf 5839151171) (lf 936849888703545382) (lf 5839151171) (lf 5839151171)) (lf 1974497) (lf 9150395794262824747036))) (node (node (node (lf 319495) (lf 8412679162496524402732) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 9150666044325327929434) (lf 1466419) (lf 1466419)) (node (lf 14967070935) (lf 972891882009526342) (lf 14967070935) (lf 14967070935)) (lf 3375445)) (node (node (lf 100615582834835) (lf 8634058110177997701172) (lf 100615582834835) (lf 100615582834835)) (node (lf 104466155454634) (lf 8781505937789120135176) (lf 104466155454634) (lf 104466155454634)) (lf 136905372803303) (lf 3506559)) (node (node (lf 1297054836503805968) (lf 131953878499386) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 119860459299010) (lf 7674737329858134196246) (lf 119860459299010) (lf 119860459299010)) (lf 8523817079) (lf 125354526933016)) (node (node (lf 15637733513) (lf 136355548954736) (lf 15637733513) (lf 15637733513)) (node (lf 1531270608053633044) (lf 127557845729322) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3293449) (lf 136349911810076))) (node (node (node (lf 95118293049477) (lf 9372026947921477763116) (lf 95118293049477) (lf 95118293049477)) (node (lf 6863008549520194945170) (lf 9150639029324633423974) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101206689) (lf 3375457)) (node (node (lf 101715094462601) (lf 8855491096656953032756) (lf 101715094462601) (lf 101715094462601)) (node (lf 1432213954964668462) (lf 972870987395973132) (lf 1432213954964668462) (lf 1432213954964668462)) (lf 129207851638955) (lf 13690830859)) (node (node (lf 12013854883) (lf 125358016593996) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260748) (lf 972874287273082912) (lf 114362968260748) (lf 114362968260748)) (lf 17114783927) (lf 9371900836136794882072)) (node (node (lf 1400875) (lf 9371972922318135263308) (lf 1400875) (lf 1400875)) (node (lf 122610110881943) (lf 114361557975108) (lf 122610110881943) (lf 122610110881943)) (lf 3277079) (lf 9150593952646429409308))) (node (node (node (lf 3288604689) (lf 116560312827956) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 7305586267904576503816) (lf 34638307581975) (lf 34638307581975)) (lf 15772442787) (lf 3391851)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (node (lf 6778560579) (lf 101166210138132) (lf 6778560579) (lf 6778560579)) (lf 1144046262788374758) (lf 17046683659)) (node (node (lf 15369281699) (lf 123159664394326) (lf 15369281699) (lf 15369281699)) (node (lf 7583965261) (lf 7010555471708161441828) (lf 7583965261) (lf 7583965261)) (lf 1720444884563640414) (lf 94568469331996)) (node (node (lf 3288703019) (lf 8634103163766457532500) (lf 3288703019) (lf 3288703019)) (node (lf 1117015867454570708) (lf 122060287705182) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260709) (lf 6863008545114027376684)))) (node (node (node (node (lf 1409392645) (lf 128654404042796) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 9371981935014948159574) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034767) (lf 8781587032269226901566) (lf 53332690034767) (lf 53332690034767)) (lf 3309887)) (node (node (lf 46732801122309) (lf 8486457135990288580660) (lf 46732801122309) (lf 46732801122309)) (node (lf 136901614297241) (lf 891813890416492552) (lf 136901614297241) (lf 136901614297241)) (lf 128108608413863) (lf 3449251)) (node (node (lf 1319063) (lf 9371972910223507357750) (lf 1319063) (lf 1319063)) (node (lf 5436383241) (lf 891813891356016662) (lf 5436383241) (lf 5436383241)) (lf 974899) (lf 8855247886883911794712)) (node (node (lf 12282290339) (lf 126459138850916) (lf 12282290339) (lf 12282290339)) (node (lf 14295916739) (lf 1071957877524906022) (lf 14295916739) (lf 14295916739)) (lf 3227907) (lf 9371765730346996776988))) (node (node (node (lf 9739988966106397196292) (lf 8412697176895033917484) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691405331) (lf 9150639026026098540640) (lf 3691405331) (lf 3691405331)) (node (lf 1843297) (lf 8781650087062056714310) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 118209782145171) (lf 8412724202890844700724) (lf 118209782145171) (lf 118209782145171)) (node (lf 483381) (lf 1044943974328483848) (lf 483381) (lf 483381)) (lf 16712016101) (lf 10469212171)) (node (node (lf 123705863938201) (lf 8855355991966666555450) (lf 123705863938201) (lf 123705863938201)) (node (lf 128657491845314) (lf 1044957169407737878) (lf 128657491845314) (lf 128657491845314)) (lf 8523800679) (lf 136349643374616)) (node (node (lf 15637880997) (lf 8855392030659290234956) (lf 15637880997) (lf 15637880997)) (node (lf 14497259730) (lf 118759605272624) (lf 14497259730) (lf 14497259730)) (lf 3260685) (lf 9150503880653881835548))) (node (node (node (lf 94568470126724) (lf 7822239241346715402292) (lf 94568470126724) (lf 94568470126724)) (node (lf 29140480991253) (lf 9372063010803357253738) (lf 29140480991253) (lf 29140480991253)) (lf 7181475939) (lf 3490145)) (node (node (lf 828750302635278472) (lf 102266795671606) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 139650796044470) (lf 101165136265236) (lf 139650796044470) (lf 139650796044470)) (lf 1957999) (lf 14362001419)) (node (node (lf 1351717) (lf 136353133035596) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 118759605141536) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 9371909843336049639448)) (node (node (lf 90068884478223274941366282) (lf 9372026965513663807564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191327264458147414166) (lf 130854232637508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195163) (lf 9372062967922403770396))) (node (node (node (lf 1812111379) (lf 125356405981236) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 828747002958528520) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1603336999258325028) (lf 3285391)) (node (node (lf 1286173) (lf 8486421108292781178934) (lf 1286173) (lf 1286173)) (node (lf 5167947781) (lf 14497021972) (lf 5167947781) (lf 5167947781)) (lf 139654017663206) (lf 8412417942723020161048)) (node (node (lf 12148121765) (lf 131955757547606) (lf 12148121765) (lf 12148121765)) (node (lf 6510223377) (lf 118759605174308) (lf 6510223377) (lf 6510223377)) (lf 17114783983) (lf 8855211860285916020764)) (node (node (lf 3288703013) (lf 8634112170965712289876) (lf 3288703013) (lf 3288703013)) (node (lf 1117015867454570648) (lf 130857454469230) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260711) (lf 8412535047308448284716))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8633913990591875072044) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 9150639019429028773972) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909840411) (lf 127556100063294) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 12013756563) (lf 139650057355316) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7674566185375712411656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15369781412) (lf 3457393)) (node (node (lf 1946378261) (lf 8634031089679745056822) (lf 1946378261) (lf 1946378261)) (node (lf 1630279) (lf 936853181466918932) (lf 1630279) (lf 1630279)) (lf 202317723467824) (lf 9371648634557661675544)) (node (node (lf 15369281669) (lf 126458467762266) (lf 15369281669) (lf 15369281669)) (node (lf 15034097868) (lf 118758262210596) (lf 15034097868) (lf 15034097868)) (lf 140204310257855) (lf 7896017197248293535772))) (node (node (node (lf 4630814725) (lf 8265060173910305767468) (lf 4630814725) (lf 4630814725)) (node (lf 1369121227842879504) (lf 8412724223781565628506) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 69825364451415) (lf 118760543928388) (lf 69825364451415) (lf 69825364451415)) (lf 3375437)) (node (node (lf 30238247673875) (lf 8043744285419708792884) (lf 30238247673875) (lf 30238247673875)) (node (lf 1116994424628740248) (lf 127555697967112) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 8781695141208057757862) (lf 3219847)) (node (node (lf 1826971) (lf 116560715481146) (lf 1826971) (lf 1826971)) (node (lf 58829979607107) (lf 1071957876451164182) (lf 58829979607107) (lf 58829979607107)) (lf 2023635) (lf 102264782405656)) (node (node (lf 11208532105) (lf 128658296356966) (lf 11208532105) (lf 11208532105)) (node (lf 14698569923) (lf 972874287944171562) (lf 14698569923) (lf 14698569923)) (lf 3482023) (lf 117658213859356))) (node (node (node (lf 352267) (lf 8486511174787770613804) (lf 352267) (lf 352267)) (node (lf 12148170915) (lf 8634112179761805312100) (lf 12148170915) (lf 12148170915)) (node (lf 123710025179345) (lf 127557846040656) (lf 123710025179345) (lf 123710025179345)) (lf 3391835)) (node (node (lf 13745439023113) (lf 8486529193584326639668) (lf 13745439023113) (lf 13745439023113)) (node (lf 368669) (lf 1044957168468213768) (lf 368669) (lf 368669)) (lf 61030076604459) (lf 12080021511)) (node (node (lf 2886000675) (lf 9150548933142830039098) (lf 2886000675) (lf 2886000675)) (node (lf 1495239061920104516) (lf 118759605092378) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986667575) (lf 8633995044390051610648)) (node (node (lf 15637880969) (lf 9150548943038434689100) (lf 15637880969) (lf 15637880969)) (node (lf 12618104422856248672326) (lf 1044939578966261808) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260687) (lf 9150539909450900865052))) (node (node (node (lf 9961593105863934033926) (lf 8633895980591412068404) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12349513906) (lf 74771354255368) (lf 12349513906) (lf 12349513906)) (lf 15772459235) (lf 3457381)) (node (node (lf 10404224881745549475850) (lf 117659958689846) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13624729795) (lf 101165807435796) (lf 13624729795) (lf 13624729795)) (lf 69826572574823) (lf 15301640199)) (node (node (lf 55528894275589) (lf 125358553464916) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449731143) (lf 972881983854592032) (lf 7449731143) (lf 7449731143)) (lf 16712016089) (lf 9150611964845915668504)) (node (node (lf 102266125508770) (lf 8634040113371674230868) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709622509781) (lf 1071965575314260038) (lf 123709622509781) (lf 123709622509781)) (lf 3211553) (lf 8043591158634331406380)))) (node (node (node (node (lf 1335443) (lf 112161729380396) (lf 1335443) (lf 1335443)) (node (lf 95119165653132) (lf 9372062998708729348180) (lf 95119165653132) (lf 95119165653132)) (node (lf 1558295504352788506) (lf 1044943977952362558) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359031)) (node (node (lf 46732801122323) (lf 8265060178308352278580) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 972867688592605192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029808136231) (lf 3424627)) (node (node (lf 88521223397517) (lf 9150548930943806783542) (lf 88521223397517) (lf 88521223397517)) (node (lf 14362927298) (lf 130857453862932) (lf 14362927298) (lf 14362927298)) (lf 16175194289) (lf 8412490000317058220056)) (node (node (lf 125906229436549) (lf 139652607492186) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839167571) (lf 101166210383910) (lf 5839167571) (lf 5839167571)) (lf 2089185) (lf 8486313007608072929308))) (node (node (node (lf 90169349832837) (lf 9150539918246993887276) (lf 90169349832837) (lf 90169349832837)) (node (lf 1369155862660497424) (lf 9150612001129799385178) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 123710025195735) (lf 15571025988) (lf 123710025195735) (lf 123710025195735)) (lf 3490125)) (node (node (lf 10256777044238889312262) (lf 9371909858729212428340) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015911276699) (lf 7674701293364533772296) (lf 105015911276699) (lf 105015911276699)) (lf 132506789404901) (lf 3408255)) (node (node (lf 1318945) (lf 125356808634426) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 891795194289618966) (lf 129206375243971) (lf 129206375243971)) (lf 1728691) (lf 117657945423896)) (node (node (lf 15637815463) (lf 131957099724906) (lf 15637815463) (lf 15637815463)) (node (lf 46734814781461) (lf 972881984525680682) (lf 46734814781461) (lf 46734814781461)) (lf 3178761) (lf 126454307012636))) (node (node (node (lf 80999653353768227677749252) (lf 8855491092258906521644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388627) (lf 9150639028225121796196) (lf 12282388627) (lf 12282388627)) (lf 15101272273) (lf 3277151)) (node (node (lf 88520954929289) (lf 9371972909123995729972) (lf 88520954929289) (lf 88520954929289)) (node (lf 69823216672815) (lf 1044923083875680268) (lf 69823216672815) (lf 69823216672815)) (lf 1630361895557480490) (lf 12482723847)) (node (node (lf 11476967587) (lf 117661435084876) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 828753601639006240) (lf 114912724082829) (lf 114912724082829)) (lf 16712130743) (lf 8634031073187070640152)) (node (node (lf 1044936279761125512) (lf 8634103159368411021388) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311441748167) (lf 127556101013566) (lf 119311441748167) (lf 119311441748167)) (lf 3162391) (lf 9150548916650155622428))) (node (node (node (lf 5435957261) (lf 9150422829054728552500) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 127552475791368) (lf 34638307680295) (lf 34638307680295)) (lf 15504007363) (lf 3424615)) (node (node (lf 14698127515) (lf 126456051843126) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 118757993480212) (lf 15235375299) (lf 15235375299)) (lf 110621361574202983892762670) (lf 15704342539)) (node (node (lf 10773348927598900822020) (lf 136353669906516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583965263) (lf 6272640672762163413028) (lf 7583965263) (lf 7583965263)) (lf 1121531562716496056) (lf 9372062965723380514840)) (node (node (lf 128655344099490) (lf 9150566961834990714964) (lf 128655344099490) (lf 128655344099490)) (node (lf 136903762043033) (lf 999913478834339920) (lf 136903762043033) (lf 136903762043033)) (lf 3178789) (lf 8855247897879028072492)))) (node (node (node (node (lf 872488965) (lf 123156845821996) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 8855446079352376918102) (lf 4228259887) (lf 4228259887)) (node (lf 120410617757850) (lf 972891881472655422) (lf 120410617757850) (lf 120410617757850)) (lf 3178813)) (node (node (lf 46730922074117) (lf 8043735278220454035508) (lf 46730922074117) (lf 46730922074117)) (node (lf 136901614297269) (lf 7010555456314998652936) (lf 136901614297269) (lf 136901614297269)) (lf 128108608643271) (lf 3375481)) (node (node (lf 10537353356) (lf 8486529194683838267446) (lf 10537353356) (lf 10537353356)) (node (lf 5436399685) (lf 6272631657866327261206) (lf 5436399685) (lf 5436399685)) (lf 1085498367650955440) (lf 8412526029114077249560)) (node (node (lf 10846928735012479320070) (lf 131956428636256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839151123) (lf 118759605190694) (lf 5839151123) (lf 5839151123)) (lf 139654621692128) (lf 9371756723147742019612))) (node (node (node (lf 581639) (lf 8855401020266358947884) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 9372026973210245202010) (lf 3691421747) (lf 3691421747)) (node (lf 17114587355) (lf 1044949476047454278) (lf 17114587355) (lf 17114587355)) (lf 3391829)) (node (node (lf 118207768879251) (lf 8855419039062914973748) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466155454618) (lf 118756383162376) (lf 104466155454618) (lf 104466155454618)) (lf 16175145191) (lf 702645106632753159)) (node (node (lf 10625756950164750401552) (lf 136351925076026) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 128656552321218) (lf 972891878788300822) (lf 128656552321218) (lf 128656552321218)) (lf 8121147495) (lf 126454038577176)) (node (node (lf 12416589989) (lf 139654083887216) (lf 12416589989) (lf 12416589989)) (node (lf 1531270608053633044) (lf 101166881472560) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178765) (lf 139648446742556))) (node (node (node (lf 112710479093893) (lf 9372062976718496792620) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 9150666050922397696102) (lf 1482805) (lf 1482805)) (lf 1013431976446263456) (lf 3408225)) (node (node (lf 119307280507017) (lf 9150639001836842729524) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819325111) (lf 972874285930905612) (lf 12819325111) (lf 12819325111)) (lf 130857656139978) (lf 14227767303)) (node (node (lf 12013887651) (lf 126457528238156) (lf 12013887651) (lf 12013887651)) (node (lf 13758972044) (lf 8781442900588476366880) (lf 13758972044) (lf 13758972044)) (lf 16577781975) (lf 8043744270026546003992)) (node (node (lf 58827026571307) (lf 9150639015030982262860) (lf 58827026571307) (lf 58827026571307)) (node (lf 135804250415303) (lf 14497022020) (lf 135804250415303) (lf 135804250415303)) (lf 3293463) (lf 9371954881531346681884))) (node (node (node (lf 5436088337) (lf 117659824472116) (lf 5436088337) (lf 5436088337)) (node (lf 11437260579116744491030) (lf 7674521149379438624776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1876069) (lf 3441003)) (node (node (lf 14698373275) (lf 139650191573046) (lf 14698373275) (lf 14698373275)) (node (lf 55531042021443) (lf 12348588052) (lf 55531042021443) (lf 55531042021443)) (lf 131957436268774) (lf 6346382606463792283672)) (node (node (lf 99517413499043) (lf 125358687682646) (lf 99517413499043) (lf 99517413499043)) (node (lf 62128917192781) (lf 972874287541518372) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884563640382) (lf 7822194192156302082076)) (node (node (lf 26941055131661) (lf 8855464092651374805076) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008925627905638552) (lf 15571026104) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162407) (lf 100067101294636)))) (node (node (node (node (lf 2483134469) (lf 131952938975276) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 9150639020528540401750) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701915) (lf 999917877283504190) (lf 69825498701915) (lf 69825498701915)) (lf 3350935)) (node (node (lf 83417800140907063963435012) (lf 8634031088580233429044) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 909828288926007304) (lf 12416622745) (lf 12416622745)) (lf 135805726941383) (lf 3473785)) (node (node (lf 1564833) (lf 9371981917422762115126) (lf 1564833) (lf 1564833)) (node (lf 180325276237892) (lf 936849887629803542) (lf 180325276237892) (lf 180325276237892)) (lf 811091) (lf 9150395792063801491480)) (node (node (lf 15503515811) (lf 128658162139236) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 855775193229410342) (lf 14295916691) (lf 14295916691)) (lf 3293443) (lf 102265050841116))) (node (node (node (lf 10268778629) (lf 8634058105779951190060) (lf 10268778629) (lf 10268778629)) (node (lf 3959840787) (lf 9371999954911015813216) (lf 3959840787) (lf 3959840787)) (node (lf 53332689952801) (lf 972891882277961802) (lf 53332689952801) (lf 53332689952801)) (lf 3359063)) (node (node (lf 14429905047) (lf 8634085131775761973300) (lf 14429905047) (lf 14429905047)) (node (lf 483373) (lf 1044946173351772168) (lf 483373) (lf 483373)) (lf 16712081641) (lf 11543085063)) (node (node (lf 123156108116120) (lf 8412670162993851039802) (lf 123156108116120) (lf 123156108116120)) (node (lf 1679437) (lf 1071984264730230806) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 139648178307096)) (node (node (lf 15637717129) (lf 9150539935839179931724) (lf 15637717129) (lf 15637717129)) (node (lf 1745106) (lf 127555698294832) (lf 1745106) (lf 1745106)) (lf 3293453) (lf 8412670146501176623132))) (node (node (node (lf 112160656171140) (lf 7896026217641687826484) (lf 112160656171140) (lf 112160656171140)) (node (lf 3557072917) (lf 9372063014101892137072) (lf 3557072917) (lf 3557072917)) (lf 6778806339) (lf 3514795)) (node (node (lf 972865490711134344) (lf 9150422830154240180278) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1597507) (lf 82467935666196) (lf 1597507) (lf 1597507)) (lf 62129856929895) (lf 14630469639)) (node (node (lf 55528357404707) (lf 139651667968076) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449747535) (lf 999900283084193824) (lf 7449747535) (lf 7449747535)) (lf 25233924214) (lf 8265123213309972791320)) (node (node (lf 102815948431523) (lf 9372062994310682837068) (lf 102815948431523) (lf 102815948431523)) (node (lf 9076798002144061571222) (lf 936857586492899398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244315) (lf 6715425585324827770924))) (node (node (node (lf 1812127763) (lf 126455917625396) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 1044919785072312328) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 195719848296484) (lf 3309935)) (node (node (lf 18143888236565) (lf 8633995060882726027318) (lf 18143888236565) (lf 18143888236565)) (node (lf 6778691653) (lf 122058139484180) (lf 6778691653) (lf 6778691653)) (lf 1974385) (lf 8486204919017992585240)) (node (node (lf 11611185285) (lf 136353804124246) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192721) (lf 1071957877390688292) (lf 62128917192721) (lf 62128917192721)) (lf 17114783935) (lf 9150359765465805717532)) (node (node (lf 26941055082509) (lf 8855473099850629562452) (lf 26941055082509) (lf 26941055082509)) (node (lf 1117015867454554264) (lf 891817184522174526) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3309863) (lf 8633895976193365557292))))))
set_option maxRecDepth 524288 in
private def p26811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11026a0c11906b204bc1b584449a7f0e6c2084d3d8092011c2664d3b830a099269cc1e309b134de23384829a6b078c15a4d338c5a192a698c245056934be02480431a4934b602480471a3934ae2678d298abe349e34d86769a4b0ddc1a445878b0e0ada691ccf71a43192468fc69b0ac5347622e84ce9a370e4420742f78aa6162209ac13505ee013a68cc359067116de2e785b69a2f11b426b4d158c3a0b42689c02900bd16761d0841082df0e842178410814717342f9859d02de028a688c05b0229342e23a8d0a99f30bac174853099cf0e641dd4cdb8cde19242044ccd8722102263ec24304c931562e78cda8d5b119c24046a980d2005c01e46a78bba179c09a46a589f613e423684da8d3b169c30b4695826e014417bc5b90bcd05be17b816e8bd317a409b4693868a0142348c5c119b500ae01580408d1f190c291468b81fe032c00c8cf88d131974220428f80da007c0ff867e850f0a1c294828e8cff010c673467d806a31f20cdc03503350f761ee83de8437010c66641dd8436077201ec0310079039e02280e6832f00d40cb40538086014a074c04501d1013e021804e8657012419540b1806602c2056c033015902be01980ae8653012419440518086014233cc377068d19ce62a87b28cdf1a7434746658d3a19ba320c69d0c81184634e86108cbf1a7433246298d5218a22cec6950b3917ce34a85f28b9b1a542e645c18d4a17022ccc6a50b31197632f865c8c9b197c32646438cbe190a31ec65f0c7918be32f862e8ce31a2433c466b8d1219c2316c6890c59199e34486668c171ab430546538d5a19ca328c6ad0cd5187e30f86528c67187c31942418ca20902327c6510cfd167e33e859e8c3319f432745eb8cfa17aa2cdc6a70b3517c635385f08a471a4c29146178d22148a305c68b0a450b2630b82c88b3f186416442418c160902003c59f000d16762ce80068b37166c00345998b32001a67cc071006233e2055c0330155343e173830e99f333e401e4d0d808a01f407f80e69a1711cc00a4ce3842e01d4113460199c61802684c0c31a0f00a40204d0588a204fa681c451071533ce1d084168c3b194430e4831884620c22ffc00719e617fa680c07b018a02aa301c0b50111019e03385010c05066601a819899ff0afc3cf45c78b8e019a670c3ed008119b6248868d0cd9066e0cd80668c471a9c3114cd980ce33840564ccd802e014a2e0c5c100cd180e301822e98fb33340cc468d8d521a342914005859a24aa001c031003600f2000c031000219442ff8197000a000c66c4001806216d42eb8000833731f40cd42d58ae60b5230dc67d0c3533f62e985de99bb001c0338cdd0b3533ee0a7820c8b87170c0334cf98bd204d22d9c5b30b7533de1c9841b0815076e02381da99eb0af449946158d5218523e1c535083e184a2d1c5a30c651c6e3e1871b113e024c3c847c399ea024404c87c299eb1d3c04d870099e719442cf4cc5872233122d4c5a90c7933c6646844299df1abc323c6a90c8d1a6e34e869a8b93172403346378d5218da676c53f084615e2355c6ad0d5632e22fdc6950bf517a62f485b38d2a16ca675c03300ce338405845b98d4e16e2674c47b19ab148c66a866083bb011c01a814719d207742fc86a70c0131f663e85fa8b9700a402e45a380ce168c2e545c58b8a019a674c1470331182603f8608800300f400080aa845b08b40334ce7809e089c672c5b919c71a9c30246098c12019a2e9c6950ba533862e98c7d8d2a1712304c5c718fa02aa116c5c9045a16862d086088b9f1a942e745e18cfa17822fbc5f7044d177635385dc99bf053c0f74cdd8d4e170a66dc5e5026d1a1e03a85fd826a019c34385e48bab175433e85fc99b302ac01e8cd78b9e1a942d74c6398c61a5c66ac6ad0d15334e03a8cca99a316842ff4ccf8d5e19d63548674999b17fc03385a10b91332e11380670c07180c343c6a50b81169e2d3868699930dac1a84c5f8a6a317a663c6af0aed184e1bd8c908b5716ac3094cc58766330e31e85630b5316a43504cc1995e16b62d686aa997f04c42214cbd81760a3265dc5370abd32e629a85788c1b1aa430645ad8b5a1a5c2b14cb78a860c2c1e34cb58486099a659c5350ac532c61cc83e9077932be2a085788c1f1ab430742a3848a0a8c1334cad888218dc3548656995704bc0894ca98726102a653c39907d60ef2652c29f194709141334ca1815209ea347c68f0a4518e634e86388bb716a42ed4c9f8c6a19163568644993b191435686968b4b1694308827a9937148c324869d0d1d18fe356863e99330adc15c825103d1325e2a38c9581520f22649c5750a061aac35686809923157c647c441191b1a6c34e865899170e3c1d84c8982a2053c15d4c87857632160a781e899070b9c19a4c8185ce0cf22fbc5f70d4a180a63fc3110aae0c3a63ec67d0ba931ee122826487bb155c18883dc98f3149429583de98ef152c2b74c75948a154c50c4c7386b60e02638c0d900810f8e1f1852707b931be0c2848898db063c0bd801498d7054c0f34c698ac211ec633c6990cc71aa43314c658646103a631c45d0a45318629a84ad09ba317e2b085770d2e317635686aa98b714e42b14c598a76158a62bc7b3058224d262ac2c7103d314e1ce839f002931460a981a2989f106c626c3930811272e1ba837b1395) (ReplayFast.packedGroup 6 0x3a5c443887b0f0a21dc6c4810b1b193ad60c684869d6703dc74d4eb18d3632ca757c4e71b693ab643d8eab858a1eaa37dc09901361bea754c181090d134629a84e908c234a42684ea78d3232ca752c18109113a8e6bd847a9d4314d46344e9f85fe369a74ec18109053a6e74984ec9d3304c439a4e9790ea0b143d24e9582a607ba4a3c2bd128d1e8615e82c50f413a4e1628e91857a1e7a747c2c50f6121a629a853b10d13a36442888110fa221c745ccb308ba399669384ce89db1e14160886a86cb0d942764cc18a82330233fc06d0cfd1a5603586949c5314f471445c580861712117c079045d30a629c8e6481430dac614405380fa028200fc01f00a512ae2558c3a9b2b13846ca4db7803636da349c06f0d25367603f8d9c86530d6c1944e39803a38e2680c0331a01086e034821a832300b40c84e899ade0ce2743c0f508293a1607a8e83882614bc15d4e8186ee110273fc2bd0da139f616186c09cf703d472f4e7984960a2273bcd21189d39d629684a89ce7141c6d185649ce314bc1464e6f848a0ada27bc4d309ed39b62a983a108660f6a735c4331b0139a615e871497d7249c16087a497532fac5fe84c71751399e1818da69ccb0e3c1e54e63858a0b1c3f84e618a8614e429f8a5898530c6c61445d58baa02ba72fc39b0825397623880149c9714d4725432985c60d041944e5b89320c4272cc15303d1395e239832f09ad367e00c8d9e9cab05340d14e5383c6082a728c5f10bf1393e022807f19b9028e01280a29bf714dc22d8dfb0ac1189624786249c9b0e441d84e4b8b5a15d2724c10b026d1a5600e86949c8f17e40cb4e459b4a157a721ccd1033104d603581349c830c6461645a98aca0e442d445e980e200642f44e3f862e2a6a71ec3870b2a0e2271dc5b1007930a6614831d186d352e1e386431a9538e6084806b00a1028600e810501411a5608486949c6f120471ac52b077d2a1e1df852b150b14442404a8395062a1c18b8a8494ef0c5c53b4e339b46140a2f4c0c90bd200f2029c1ff00a538c623284809c5f1a7c2b24e2d8856187c2ec45a38b460e02715c143032d38a6273849095f3298c57c831b15f516a62d483b08d571aac6594e27845618162f8860496b703d4701414b96b60c6c5ac4149829605243054e258abe182c34b4e2387fe386c1fe4e2188ca120a70fc52b0a4a0f82255c319185d129e2558525094d2f5618c8bd49c3b15942d48c8a9c370e641df4e198a6a15d270bc33109ad385602d83589c0b050c7024dbb808a08646dd42e585ca0ca2709ce11153929a622d847894cf29a418b8a669c230c6c18e8bd2964703145384add964603240658adc96472b9c0638b1095ff2a9459180c715fd1a2634486b49c1f03d40894ae58192032c5724e0d9aee0992705cdf11aa11a3e2a1868f196d38261c78cb7088218fc32a4e078132363a26ac4d309aa128a702c2150cf9380e12582b68c4b087c0cc45c5843201b42e244ed865613b432786249c0301fc0584dff821e01726fec2ef0a611efe338864a8e2f1c5c6fe86fd01321efa6fec09101361d2a38bc7170f1a024c44d4dfb8d32198c23c4df985fe37de22e8478852b0a5465a4df5874210446be83e49be70bec23c4d95883e365428f851b0992333c2ba4d95883e36546f34df185fe35c26f7c51f075e11f26f6c62f0cd137ae22783ba9bd309241344de7883e10226f2c4df08c213226f1c05b0419378611185049bbf2a445c783191721377632f86849bb705f41354dd986ea140a6ebc5231bab18f41d84dd3859a317a6e8c45d08f52dbe19184c8962f2c5c13a8b6e9b9f0c8c2044dcd87220eca6e5c5471941372619184ce9b8f0e6c20b45ab8a76371a2d2c5a50d6109ee2d5827a9b8f09ec351c5630b5716ac3514dc58d4231626e1c41f0815370633786b082b3335c055415782ae05642984dbf8a62056415d4dbd989e106c3238657088536ee03f8cd89b73360419e4db7828605a26dac53d0aed36ce5eb831d17d9080e1018db1829e079a355c6ab0d2d36be1c8840a9b5b11fc6d5cc670ac136a61d08d4e99cf0f9c6734da788ba11f26d2c5051b47169c34f451d8c7219da13fccef081509de13b851d04fd128625081a28bc317842de805081cf01fc0734da189b232026cfc073007933660198cd89b3b039c67e80ac8c0311bc109c5590a61076e10982270c02076a672cce5045508be280822e9b370f4c18a4d998996365e16581d50569365632686b50c9619c427084c90a3215d26c9c1d909c22eca660c2cd198121c602d8118901b21c4161880c9b23116c23d4d8f871e0eca6c4c38f1b1133a622d8ce89b1b108c67684431b17197435a4d8999da0ecc31c86b09b0f0a841334d8582fa09926c1c29f04cd36061d084129aff13842bb4d7d85ce0c426bdc65f0ced35e61a783849aef14b42434d75883e110a6b9c39b077935c631b866308f2147c1d84d6f87360efa6b6c18b04d135ae12282689ad3016c6a04d6780b6359607a81169abf14d423383310822357c26b4d6389ba15d26b0c55b07c9194e3298d589abf137420c85749abb19c42674d5b83c60aea6acc4e10999355e23384d69aab0cc420846538ca6189a6a9c6370846354632b84409a9f03d42094d4d883e10326a5c6a10ac5352634c85629a8f05f41344d4588d611a400a4d4386d6)) (q (ReplayFast.packedGroup 6 0x140c1b58e1490c3016c19088c9116a227c46c88611e1e235a430c8b5113e0e4446c88d50642164c45f8de70c92192c32f85a71dd9217674581d50642162c76384f71b3a21842c788b31136228c732885c9167016c45988cd10ca3c0c45e48cd88ba133c33b867b0d3619746a08c5910c522ce02d8f111199218645988b91cca218227bc05b09ee0cf42a882ed05de045c15985309d8f3a2c2c5805b113e235c7718d9d10ce14ec2b08f011d8d3b8e45a88d500b60c8426e8e1506d6140c78586829d1707542c68ee310ea165402d83211d163bfc77b88bd1e2311742678f098cf619347844eff919e231422e84cf1dfe19ea745c591064222cc45c8e8b11753b8e45a8ee3113d3c3e29a8f0d8ac61a64785c6471e13346c783c0e5022d3c1628c855e9867016c619848105de0cf2781cf0118b1367616c8d9c9e031a8477fc65d1a813bde76e86470cae3502772c64d0d6a15d2771c3210b2a236445f8d699dba191c32b8d689d8f163c45f4107820e3a6a758c55707b53a3e23085371c4936762aa8588993b18f43344a858aa212b228ec1ef00260cf2083c4ed03aa0c845428ee50a3a041c64e4a05912e281444f4c9d9d96326c64e8ee31d1d34a629b8d291bc934866908edc993b326c440878d110d326e76388848f173bbc75886b08f1314ac29283da8f07119477b44cd89ce317a083c3210b1e3bac08382c51d563a5c3da87a9072213343c1858905ee14cc2aa85510f4e1e643d78c4f046e118464d478387220aa416582d90f3208dc29d85ab0ac61a6431b86470766346c6278d9c899b075419084dd0c2e1332290c5210765041e77588851d2e163c64081d50642220c08387890f163bfc2a985550f0e1e0c6278c9d18b13bfe64081d506423c042c482d90f06316434c86751bca133c77f878e9e03075419084dd09ee133419e84650cee0bb434d853118b2092c3c1410790f2041c6f284cd099e21fc26e8eff88b23bfa083c3910cee19ec31c864d020d3bfe2a88ef78966128a6cec0991b3915de25984808a3b3b9454284ed03aa0c8428e8eeb1d9615dc7638ee38f1a3b82763c2c50f6915de74b88871ab2138433b86710d66221429a8577059621f443c8ec708ba0e440728ef69d973b8c4414a05940a22923c6cd590a6a34a2083cd1b020e0eca28ec1d50642147474782c50f6a1eb422e84cf0c2f19dc34d85648afb1a642b2451d86423a5c440857d0a3a1e543c6845d099e19dc34d855f18b214cc3c182d90b11147643e88791d9611741c88107099e14741d9457d864213742be84cd067a19c417682ef0a6208d4125888510fa21e442d845d072214ec30b4efd9dc2221a77dc2cb01ca0ada258c4b108ca3b9a718c4b11c613be607282cb1def19bc11a82b69deb19d4779c6830a053bc61bd8502987b109c61e4eef8a7a139c2ba4a059142365444c49fd93fa2812776ceed044608440ae82ff08fd3bb61bd85069dcb13b42c58a850642164c7728eeb9d1e2202772cee510f6221c4418d9510f13ba616b828a9dcf152c2514ee59d563b8416287a91b2a1eca771c2c50f6530f61858c3c93fb139c4fe4ee1858a1eda4ffc4e109d227fa4f0c41f08462782383c09b01321c1a76fc995136225ac4d98ed913113b761c88de69db721e443a887b110a221c76cc3911bce14d46904ed787620f1c18b84409dab00541298ed3874a14c264fc391193e346a768c3911bce327e64f83b09d9f0e9405e8d609b7b32ec6d9c2ff1abb35c434c4a8589da0cf41778a850902121c1038c338a220d62578c41f0d552a16276833d150a0bb464083210b2a2bc4097811f023a0adc29483e51aba30cc7554d5d90f621e46de887695e30c842768a850b2216546d982db05ae2bc47478d5d046e3b36162879895e307545784db383aa0adc2c6823515e23a3c6aeceab1d2e0b143d487b50f6e1eb41c8853508ba326c6f34af1910221e43c2887b110e3b2c20f8103020e2bc2619c2c50f5236f43d34a85846213b46ae8211150a06046194d199b662a8a619cd1906b216342888eab1d2e0b143d487b70f5a107c17f8c328cab191432a4a85867a039417781d5064222041ac8a851d973b1c43a4d19870634626aec4ed067a039417781d50642081c2438ecb0b1a165474782c51d561ea43db87ad1aba3532765c1d511023a5c763c87910fa346c6aec45d1aba192a276cec709d93b2666183b89d8f016c07781169d8b016c08b4c8d991a1592501c4df14053ace185849089db3acc2764ec389c2392a760c42308853a4e0a7848698c732cc2af8539115d13b66318e9318c613b275fc2ff19153af631e86a119653aee62e8eae9b1312cc2414c6388260ea4297852b071a360415b82cb1b12318c2ca858f0b263a3c16287b70f6a1ecc75bc4e118bd318e0ef81d51d6e318c16287b106421eac16587b70f661e9c6768ccf1ab1318e196858b05b20b143da87b10f4e1e6400a8539046e3ad42b18c630f593ade165858d0b220b143da87ab0f6e1e9c6c6c5350b5a33b26c4c4130a5e0adc16581df075214ac6c0832d03aa0c846c68eb71b12164c44088871106356427086710d6615dc29a853f115936261968eb70596362275cc6710d6615da75bc3210b16220400a8eb51d6d399622e8e6518b13ade43e888510ee117429c8d2a9b1b104c29782b7059636042ca858d1b13) (ReplayFast.packedGroup 6 0x190464b4f2b858620fa429c3c7109f1904324479185861e4220ec133083a08646654791909e1f0c429477b8ef63cac3c84d69883e35a27c1c427083e28627c0c2c70f2d3dfe2ab83fc9efb396415a4f61820e3d847bb4f7b80ae0d627bcc1e905753dde19e8f7585da0efa7b9c5630d320b0c3238817102a313c4094f7186e611027b7c2c310353db629682b49ed7398c3ca4f6988d605d42414f678aae14c27b2c45d0cc637ca702c0751c093d8e16287ac9ec335bc0834f31883e19243588d4d1df73bec65c4ccf89d23cc46678db49d27092c2a785309a433a4c0f4410d912e229444c889d083e3d7a083cf61021a041c19c4c8f991e32ca083cd210586041c4084dab9b5637da7b0cd2110e93d7e7988ccf1eb534862c68d209bab0bfc334cdf91baa19a2799c38f14293c3678682c51e653c3678687848ef70b0c162877a9ebb12dc2514d218b2216546904edf81320eca749c46b1d2534860868d2106423b7a78ec2ff076134862c88595021a348478e833c9eb713a429e85749eb308dc7124f53860635c2796c1a11e593d4622e8cb30d32198c33a847b03f23472690cd21021a0c847908f511ea53d5e16188209eab0b0c40b4f5390f2221476c887a9ea33c9c16188171db22082793c2c310293c864438e838586208a690c10d1d06041c1908d211332268c4c68edd0c92192c32f86711a3a0754790895c9a4334844c1839113223d444a94d218a6a34844c2845d12a20c0c7934e83821a3d54083ce83020e3d4a7aac321134a263c4af83911ea13d4e1188de29ea30c0c1d8863b0cce18b43388e67069634740ae804b03aa083a390c0930e413d3e11a82ba9e9b108c2ba4f2386163c8c2b14f4b8ca21a5a791c69f0cd61242086c58d02193b5e22d853718d13a3611b85450c1504367a5810d1d1a3d247918f328c871974321863d0a7e0e3c2118ed69e9704347468f491e461e127a4c0f5082614ac2978c87090d3d1e2968c869e8b092c7a1c55905193a36746810d1e83164479fc82105862212746ce8d1e46043479980f508263cf62978f3b856e3ce608f81129e6f0b0c40c4e8d9e460c842ae87851d0a07547464f3591b613a44684f1f9e3e221a799c2c30ee937b61a58ded08f9018e01680628eff0b0c3bf4dfd85da37f2798c46109d21322797c2c310213cb62ac8e789e570b1c3f64f2985862072791c10d058a3c3616387e09a5700b402f410d8b2204347868d2a9e2308c4105410d8b1a043478882311e153c7e274887e9e233c347888eeb1e1a3c4464d810d1e1a3c441908f1f058a1eb43d183031e453c9e23c8c6719653c9629c89809e4708c4105820d02ba012c7338ded06953c86733823102ba082a78fc88710fa21cc1818d711d4d04362c68591021934ae7888e96821b3c340868f111dd513466898210821b04347868d2b09a13c761778f1b89761202695c1d51e220c8478b82c50f6a1ebc23085371a553c6623284af0905134608681d5110e22142688f1710fd134619084d09e2f119425784808c5f0ea407c8412821b3c347888e97021a07547868f1106423bac16287ad0f46347418186770cf6197c3178e670696057402588b2821b0c847868f1103aa3a5c439887d0f0a22041818d1d0cee19ec31c862f077204341a54f158aae128a789c2e7066d3c4607a841305da0cda787c055022d3c360838e851d053c2e0c0820a9d0716547414f0987220e3c5084ee18722261276dc3911d1d3a0e2c88e830b1a3a5c1908edb1d560c8476d82c51dc21ed476c87a89e0f049415a4e83820e03dc7414f0380b2083277fc2ed06793bde1dd839d07360cf2776c5530a613b8e2ab84ac9d8f109c2044e9998a60ef2745ce990f59399662983be9ad3108c5084d418cee197c6fb451d87163852276c37b0889041e27681070a39234e2ae8596919f191c6a848cd80b6233a464c875117b0af4493485d857a24b23c6c2bd126d185e15e892a89ef32ec4694107820e13b40ea8321119a217445e861709ee25b43c6897089ef185c45e885d03aa0c8427b8d9d10c2259c73288e48c2f22f442e805b03aa0c8443086171192133c28c8f0c8c2f185c68e8984917b217419088bd1a8225b44b7896312e2164c6ca89649a8322f4619c58b12dd22f6430885d03aa0c8461988bd119235046ac8d1d134122f64c588bd131d30ce0ea83210b16263446484cf08ba268a46ac23704c121764b5885d11aa016c1908989186635a44ca89b30a6a331451f87389ad33bdc4d94c3391aa016c2c788cf132928fe09e887091ab23544c4896b064228fc4ca8593136128fe6b489b291ab162c4d848cd89da041c0ea83211866163446688d5147e3a2c763896700b6075422e84cf0cf61934771859512c93b8e7838d4c9d8f14d402d83211e19331604c8cc49d1725c419088c91a83133c22e89a4947f16444dc896f0642232468e8591064235a42ca8a3a91ab30cc46a898f0a6a0754190898508ba34aa46ac5911319233627681070b1a26244b5859500b60c844668f0f00b628fc467cf010ac923361c88591064228f452e841f1bce191c32b88b7888604bc43848b38462084242ec85d10c30cf41778ea890bb07541908e8b10ba218445b88cd0cea232434188a111662292466c4cf08ba233c6ac88ca9193016c1908f08916f22dc45d88bd9ab219d434188b389c2))) (q (q (ReplayFast.packedGroup 6 0x225c40783231b2a164440f4899853615ba44bcfa3116922562118f5a911f036c08946518ca21a02431c4bd0001212625e8f468cb71a0c340867518ba15d42bd85191b3100064318885021a03d4000884910c6223c44a8e6b1f2219547a484190cb621ca44ac10d1092165a447c86310f5222627085410ae9218e7ab810d01ea00044318e6b0b1a3d54161880f103e204c1bb85391a3e1964655844490cf0be46454863821a3d2420c8f5510923a0c29a82c310a3184c40f484981ea22fa421c4191b5120ae7d68da319751ffe0728caa8ff30a6465e44af83aa3d3a086c0010ff2080408684af0ffe225445188b9104a235a3ffc7f90002080408684af105621e4439839105f21ffc72683230c7a371443344f787220be41b987ff1c9a0c8c31b84f71aa120ae3fc820110e9209e20f88cf1bcd12be44788631186226425788b08ff3043400080fd1faa209c16187f9108621444158825872222223ffc2f906e621223fcc2c30ffe20943fc853b05f20dcc2b186990d4218a431b865d069a0ee4222801d013204d23ffc2c3101e12bc1c887ff11130be41b9832310930ec41a3862d0c75209e1618849104e1fec41d84af85f214ec6618e4c881b0be4726410d821a34847c6410d993e092c000810d10f621e42068649110e220443983231db9103631c8e4d05f221ca086c2011112229444b889f11320c8c20f8373140a0434257840c993f327c7ab4fd980c2045a257c0e5095e39ca7ebc39118c93f461bb8f2a993f00047e88f9101ca3f541618f29101e205419182f9193d3f4e17c89509ce739cc6438482842711941094fd180023f5474182c31eaa3ca4407881506463b626e1c3911b853b6e25d8187091123062198da880033f4444288c100023f4c7358e730402121c7ec8edb190d3f467ab8fd7118200047e98fd11fb312cc7a34fd19cd639cc2438c87046a3f4276dc2351db53f5e10088751fab08047974fd381ea3e8c4608001040223647e6846907463bb411a848109663cfc76dcfc31fa2220443c8edb10fd3f4679482c3102a3b6c40d4fc39e5e21d27d1c00d00ae3f1279ac4e909953c6e20f8c92918323042cb4e738a5a11ac7bc48c181da22fe69082bb0a5a3c6a000c0011e9203d47d440e39f960ad2000c8bf04020fd446080e3002211a47df80c10902121c15381a9037206fc16d8b21172e2a8c5de8afd179a087413a80c700e60002071c201118211a42408487037a06fc16d80e302463262460c8c10a5215fc69082b491833f1446080571f6e3f3261ec5350a7614dc48f48bf887622fc2cb48d988d605d424348c18a5614bc1d5848701e2321a45fc201020e0d5c1a880570a2222d6240846b08d23f3227bc8d9083e22d2100c4f70b16080245dccf70836233a100c2010fd309140c28268840335bc100465b8abe1a8432e844106ee220a100c4f70b1a196c7df88bb0fd22214441885b0a7621e42af86990d3e220431485a710e60ddc1918507069208043f047e99162223c45f87e91186230443183230a760dd461e855e9c67118426f84ca8cab14ec29c885e881b110432a840c91770efc7e184f79ade13da457c4f9094513de7d184f6914f229c45d841b115d31262708c49114f108c20f88a6987b1a643148e7304020d22543c3751c6513de70d84f69117223420d888a91b7039464344f78b2e10ec5438f170cb60efc1c6852b0a5e0e741cf8481090e321c189850901ca31b427b88d71172236c4568f35187a234227bc4f71eee1a6227bccb309ed3dde323888110e6319443c4a879eee2a1a7e7cfcb056d3f367e5801501e23de25b3cb67182e10fc60f4fcb84a2094c00a465b9ade196a7e4c8f311e237944774fa78ac63dce29d853911cd196e1df865b0b163d5c32d8fbf0b1a0e647e48f551f9614ec1618f291ee63e9c40a4fcb91d2238c47388f311e20dec191883e9f933f0c32d4fc787fa0f027e2c33d06ad3f0e1ce858d067a3f061c583509f7f03b47c8465b9ade196a7dec4e11c313ede128846b0a61196e32d8e1b08753e961918d948cb7196c741483f8836233c627460980661822344c53f0d1215d2414c46109d236646da465b8cb63c9a3c8c1b9090d196e3c88f551f4a107c41f82c31e52196c4148d951f4f0c8c407465b86a2350c1b5865b0b4e207c795c4e10a05350e6a18350907f16447ab47919f4a3d547db85351e561e44161883f1082209427083771f4d310621186891c311e4629a841f0f22184c161882990520c8c414841f070a0dcc6204fbb8ab2068423284b309493cae7d28f551f6e0d441b58fbb1e563ef416188409f7b14d42708fa69f7714d420f8c909f6f2a1c78b8f291f6e3c9a7dcc42312e53ede20f82c3101e206c1918f5e950f2a1c1a84f4789023d1c2444fb5871a0eea342cd1f0d093ece2138e189b4b36946594fb185963e6a7d7c4650aed3eb627385029f570c3c2544fa59f4a049c7d4c12d19313e9612b8fa30586208c1618f551cf63ca47b08fa510863bc44204fa79c66158a778c4e119661a7c2d38ef09f4b0c846ca881e9f4738d4240856707813e862118e4a9f3f109c2ba4f9d81ca103a763c3931d8d3e6e1258f9981da0ada7cbc3f307813e561f78c77897231da7c9c0e51f23092c16c82b69f1f07547c6c24b05b20ad27c5c4bd0add3e262118cbe9f0f0c2c7144f858c92) (ReplayFast.packedGroup 6 0x319c2b24da38c8e19d42058f4f1b0f106426e8588845b01e42808219045935a6472896b0a760eae64c82450755348e0eb896e99430b6446dc29311b5213e29d8f58864b213c19287ea8fff1f9c3ef87e518b2106c34c86a10c8e197467b87ff08850c966918d691b0e213c2c6832486ff1a647d343259f7e0c941618813103a14e4650832784be3262192c7e10d8e2204441865510ee21e41c7841b1cee32642af8325064e07e40b2815f03fa1a6434f86970c8e19d42d3863f08163d3c28383c909ca0dfc7274d239ad2361c42780f51f22348c1618813103a1fdc29c838f08ba3d62691c0f51f22220432a887708ba0e3c2af86990d1a08d46914d87909e075c79f4d69909e3f0a691c0f505b60ada64cc55f18cf319c6e8484f848a213c6918c989a670eac6344d23932a25d429c8d218abe1a64686c6630756374264cc84f192f075c4cc484f848a360c64c8cb903ae3efc64b80e5048a213c47a88e9193e239a427c84f0a7632842b1869904d2198c31b815d1bde3c72427c98d0e7a25fc20d83910a8e213a45ac8b5131932862b186990c6e363c1d9839112e532661228d831f7e32e464b80e51a45325e1228f3a938334846d3484f8152213a291c547046e148a427c84f0815212669983468c33151c424442b8b8e186421548db84963df473c43298a7e0e4c213827f0af1075e0eb83290fd522ee21389c090ab015c08c47eb9eaa21ea353cd0d00ee1a9a32dc2370a8e19ba257c2c310a90eae0ae8268854716444c541d78002075c1948d9484033cdc3f541d78b220804509859103ae32c42c58f3d040226dc4c5841f12da091417f82a1116a236c1324201875600040eb8f3d04020a8c6538d531dba0a8c64b841f09c20b0c41886810cb63174125888910b508061d581d71e7a0ca4257870b102a20743f0845d1962204404c8c991b9a1fdc31a824b0c8a080479d44af8652325c0eb83ab065212bc45d4c998722107c2a088890d5e191c3468dc3046a039479d4c978586220245dccb11f8520c622e850503ea07f47518f4e895f138473943ab8b163c84194c2451b0d075e2c8800103ae26840eb80011e7a162c1d580e5134a0ca41518d69103222ec4c24329934a35a44bb83291309075e1d580e50b223cf40eb82a3095e20c4509cef3110520c67dc8a1310262054418881c94273ee436f88bb858621dc44088318a7e33dc2708ee48dbf0b0c43c44af9942075e1d580e50b223cf425781d70af6204c40f83291029075e25783ab01ca3cf40eb45c3883e108c50941d78b221b7c7dc82c303ae170c19488768dbf3ee44be898b0e760e4c67b86490c9a190435a8c9719da3ec447945c3848a3ee40eb832912f6170c308c29704cd170e7dc88e711121abc3238dc30816348c1b8c38d077d0ca629f839319ee192432686410d6a33b42ba82cb09c23e6c4788c970e71075e7dc86df12e6262439886e10a7e117427085750d5e1ad433186750cba3d3c2648443088207e40eb813306e2369c2e18623065112be1d580e50b163cf42c8898f130226dc1bd88ba87570eac30882a31b450eae30885911932162c79e86111f0a0eac2c884af05960adc11a8fb905861fdc409881f102a20742a08fda895f162c79e86111f0a0eac2c884ae8af7107c41844af9de63ca47dc845d09c215ec35786b10cea3d3c0ea82bb046a0b0c3fb8813102a15041c9866e875712bc125854f1f2e0eaa257c2a3114e164425782cb056e08d47d188791102216c44188771fb7117444483931b8112be15188a70b2212bc4404fa38a7e150442f44af88ba21e442d888310ee150465784e107261abc33a868d095e3d3a7c2c61119430a8c7c24c998496153c14e82bb190e3964119828d0226033c0e44c49848a3652308cc9918923e8c79e8f3b049608d42c88ef31f723ca4270857b0d62184416187f710261c2c2a08ca08eaf107c21187569f73107c7dc4c9985963262624cf3d0b163cec1228fa30b2231227eac3bf07ed3126440843b071613e4441837b18913e8e79d82451f0b162c7904eb99d723d3e22e84ca80173de40058fd89b7f36fc7bc4f3d81ea3cf47a4c0f51f52353a7a3c2ff1c993bce161881e9dbb207476e88109c170dec7054edd902a19a440c4e7386f637c47794dc7910221e443e88750cd30bfc1c886689a47348c4b1484f909e0f226e2cd1b0f7f1efc26448b5916a36ba6d1c0011b29366607a8dc69b2b3cdc43e4d539e4e21e24f2cf291101241607a8f3a8e9724143a580a913c9354620d84429a47239439689610726348a1d5cf790576003c1d54d2388363e1467b4d218c8a19821d5c0130756055a664c375068d330e2a18849871e375a086c0f51409000608680f5198621240004cc3821a32e607a8245140932ae1908de4993f14e46914a05990e09a2086c10d0fd2162c0004085810a030246bc2cb03aa34c2467c3a31dd9230e1908cc8890b0614242489789c23692100c0e51b8504361008597021a12ec4614863883e14d468f86490d62370c65c80e5059639ba27bc32106a1080625e88970402218c46188728403080443184f7118709140768e72917f354c64544f790f621e427b887490c7095c43148b985f20dcc6568e4c916b192431c8e4c90c700042c58862913f0e4c20d8c9690c7218c44f80f51e8d227e4318f5500020b0c7418f29102a)) (q (ReplayFast.packedGroup 6 0xe44161845d10b614ec71246699686020604085ad8b2a0002086cd971e9d020613f8081021a16b44f287ff058619a443c45ad90ea25ac408816318cd0206086827f01ea020415b82cb1426279475b8f20821b09fc0868c49010216b20a0c98f1312262c2708c5f19660b2c34c8141056916b62d689b711b626ba2d6c5ad1366325e6d98cb28b5b16b464b88228b5b16b4334898e992b0e441c78972989325ac040881112da16b44b84ba98726325213fc27f0806091479f444d889a044a5a1c2451f85281626f8eb290a310bc6d4427f84fe100c4d8896f1ad232823ffc669102909fe0408403136200042ca89b91e7a26344da84e112fe14fc13f47ed81ea1f9e09d81128cab14fc2a0890e8807164c000427f884e09fc2ba80e50d5e050415d427f8a7e109c1c9827f0ae9080666a8d9083f30e441c989e883af137c0fc40818b1e000604087e70102000462481d71c3602040008d950806075e10081d7010200043f686551b291fb60008081021a3652201c83d03ae02040008269190e0394201465592ce269443189848403080400080811891080600080811e6e0204000887d19720802201c985193e25da0ebc7ed010302040eb8f548103075c040824510f5075e0eb8f290102075c12288808483139466941d78caa2814040824b048a14b429481d710621ffc65382a70482100c79382c30fee14ec2b18e830d2e107c62e8ec31eb615d440f8b431035100e12582c30fee3c9c161845d0a76213c2b186990cea214420c84030992137416d82f68483092c122852d0a5209043f08879110e14d420f85ad1106216c62c869718ba3d6c2ba887f1687137425b8f15094a320472c8ba8848309143f0824510f2092c122885b08ba092c12282350a76316434c86750d1a090422e8419080a100c2648d1d09ba07d417b82af0b1a08cc5a147ff810220c4502824b0ffe368c77988109b470b0c3ffc081140a092c12287ff1dba1f8a3ffc081106209141008a05046a1b7c22e8f210a6a21d41c882ff1bad195632a8def140a1174040824b048a368a32ac081048a092c5028def0ffe195422e82350dbe21dc1c98e249b47354c1618da29bdf20c40404dc78a5e0efa6e1c4e106f6324a6dfc061022928160eb8f57010209145024d338aae14c4083c46f1cb9020604081071329348607a82b6992f117429a8d328ffb109c1944107820e02043f5845d04d20c960ae8d42820f325c040c1071e520202083c081020e3484192841f0a6a0b0c2b186a10d361974798844106420c8c1b58351101d0c961928f210ffa370c1cc855301da36fa428c58d10a1370e04081071a420c9422e82c31b463efc7904da390260e4c42787f68b5b13840fc440b87220ca634c86970c8e317477d840a8283075433a8f4e81030c9444080811c360502120c85b0a76368a0a0cd21064a1ff47538e4f10e902060838d21064a16b47df826d08ba10044538f210a6a21dc6e3839301fa0aa41948ced01ca1abc3588f790d1a19040a08081079209042f180e68b5b041c69083250caa370c43b85ad19da371e16582b701ca327a6e1c8870caa21dc20d8da38b1a184c4414d439b4e11ea691c21700f2332a083c3251a46350c2b88325020e354a6b4c4351b51041e0eb80f51f52105408385969a871ff41928d23907a354a690c1d7064a3d5c502c1d7110920f61cd8f48864b32e419287fd140a20f265cccb904d1347e13480ed190d33be1ce83be9973060c0b98e64990b05cc0c18014940b0434431898911b714d445ace730abd20f64b5810d064a1ff429a8963083e20442af8f510d420c84191865d1a8625323fec32504023c8441e89b31bde1ff241ec9b308ba23dc29d8d32864b00040eb8325134520d611b85410cdd20c62978f48864b075c1928f3e8ff3156c3fc432583ae26646918201064a075c79e8831137118061d186009063075c4c6841f1062039417f88b49063091464387fd852631ea192c1d70402348c47a89b1197209141928e6f01ca26e44c68dc30c92197c134815d1d3d0c9665c8245059635ac64380e51372263420f8dc319de32ba100c32504021f9e0008990840320c4192800112ce347c100800111b609143fe8c590d32191c65c883d0fce20d42a98269190e03946d78c850832281268fc83100020c944b38d1f058621f268fc00111b60914476853b1972261468f86491ad6321c0728cf712ee154c6908c85990a34c2690c24511da14ec68f86491ad6321c0728daf083233dc4bb8a05848a04a40b981831f9a0e8c67c83e491b70b642aa88da90630c943f6c00103ae268a3f3c24519ee03945024325864a23044188d211ad2371c7ac85530fce154c40e88151de60e446d147e78fce1fb41c88f7d0fbe368e7c88f8d01ca07546d1857c9efb117429d8c590d321a3411a82b7056a03940ea8da29eb30b6478ecedd1de7207440a87f708ba0e444274edd8fda1f7c751cc591ce71a64727c6631bf138be26e8e2e9b8f0b0c4188325118234840008dc69ad30c946b488309c5f106417b4d219ad234846988c851ad5382e20c8e0a9bdf05746334da78cce38ba690c2d91182348416c88f10a7636cc2af4d218cd20914474853b1a4135a60eb89b111823286334898c906332847e141f990621a0c33186751ba207e47a74d419a823d3a650cd23064a154c6508d6898cf) (ReplayFast.packedGroup 6 0x13261c983230cb619dc264503d8a7236aa81dc205024a0aea7e7cfcf03be038a7e7c01501f23f3a02fc1e300be083a430cedb1ace218281cc17d041540de4948e0f12e523460da80dc8b670c0c6fb421b8b66086a456c4ad09811f1e331847e8f2b0d3c1c4476988b63a323b2c7c701321e523adc8ad01321d6a3aec769013223423abc7570eba1d92033c07900cd40d62ac8290a06711b426c503188da13cc26c502f844611ea816c3d31a1d35266b88d48a057077c15d502989e6128a813c3311d0d40962a884f309493d261d08f48a047206c4d381d912614086411881b1d5e207a147c217051d386620f8e18a03f14e420d8c9087e30fc41e0501d8052018280dc3931b9d406627084ca95ab11b456a5017852631f280ac4e70a7a324a809c4f11a2d40464d68931059a23ba69bc4bb1a6d1a163428506815b01fc056500f80fe03a2806c15703cd2b2e02380451595019e10c8066a01705140f981daa0130474089400981820024020500788461cbc09887a6a00b266c39f81310f6d400e1b4835f088136262328d8889df0da42775001806600d413e4fff9a0e07227fec331082d381e31b8e069ff7088c2834ea7854206147534ff988de0c342544ebd871e3af41d945758a6e13a42ba4dc19b8215e26e9c4e71ba53fde1ba82fb1bbb140c6ee84788c23090c3084ff588da1292691c35d1a453fce33586b29fe30ccc2084fef859e3e6e03c835d199511ee22e86670ce23e6c23d4ef59dea13227f6c4330b393fae2478be49fd3198c31b847f04be0eda7f3c07d01d13f9626984f89fc7119c26c46218c6e18827f0cb9704ea2f327efc46d1a71169629f85a519d9161e294852701ea161c6a74fdd85320a1a0cac19509253f6e19084d69f9b0e3c1e34fb1883e102a545c0c7018a2a2a7d4c52d0a4a0a327d3c2350c151a8e11b86a304f93e6e7a7815d03aa082a7c2ce35090d3df669c81e31ed908be10c822e9ed303147aa4edb80b60d5a00fc06d003d38de57e8aa3018e2c82657c41f195d22e626c8c6b095902ce25d8c6f0b2a12ec71b80b307fe3b6c25d8f6909121204296852508d222e400a8ca102563de40968f7c917322e478b84bb090211a4188846701663f141ff8d07095712ac56243e1817a0c441f04f83817a0a327bec28b034a0a427bcc2a717ed02ce25d848108d214b42958f691db6005407580b301113dde05a828c874b12ec35640b79f96005407883a5016d22e625d8ea511713c562ac81a11f553b4e2348480974f31c408c48b989763da445c8edb1cc92dde0ce815a917312ec5d386ad11b23b6c2408469117117762ee85b0917316545bb88b89cc3104465cc127082d22e645c8f20974f12ec2ca86ad000128ae7e58f15002927867c189e114552dde19b801496e700540788fce96470e8c17840b7816e02224f1c24b13c522e665c82bd125a24ac20f88b8943b398450e4add885e360256bcadd15022c8c5314ad589e21362568c5571da520f663584a68f1b1e3444241fb824e04b415b41f783ee2e9c56b81fb16ed07de0fb81f303fe2b520fbcad103ee2dca253c4a7107a343a650c0f319413d665be8ad903fe2ef2349c0210d253d5e19d8f5188d2121a577c2bf057a1fca571ca0f1ea2291253cc467090d29b653c8aef14da03245714f5580f602b253ccf5514f2032c5894f55818a031c5444f5194ba277c4128a389e930bb419a4eb3851a04a414448579d66215a79ec32d06a13cce1998d569dbb3b744104f1f91d2107c475414b82962a0219bc3a901e60cda4f7c1f91e6627ba78ec0ef08253c560788f3a84f714d413d8cb29dff0afc49c4efb9096099a779c93903b226ca76ec2bf126d3ace52e81d912953a9e241852d04c93a7e0f384da9ce7120c29682689097091c1248014908b093473948399096211420d88389ce7093c00a4e5d94f60f1455e4e5997c62fbc18d8aa49c9f24dc16688f49c4b0dcc22249e1884628523acc9e10eb127ae20d89ea9bdf24e415e888699ab37a41348247002932f678f88808107043c04180dc93db0e4c2138cb68ebf1d7c4cc49e38ab632f23b0c13d08ad1d7e6d18cd48eb3278c21389ec8eaf1d5c3af84270eb11d763b0841b0eb936ce49382cd11c9368e4c6841f133135a649584271251195629a86549a3f048408948b99256249445c892699ab25744c688b912dd2cc61b98b30997321ec43c887310ea107c45c4ca18752104a631c879084e21da50ec5371439312642d82cd10d5224e1b9889296630be46154b2f88ce3aa2539c4e1192504360868d7e907b155c25243db966229cc18d8b2e81030f8409583da801702046e3800a8dbf23c439c80a912f5002e00085950015100e22e8df282c70c64066400b8102002c1e041418246044a005c4030dbe020400083e7107a163c00589e516860502005c4030002020436f83e7107a163c63186991686002c07283bf071a3dda0a0c45d028215946a1869702c63174411881f1026109c7de483d8002020441e83bf089e3bfc1a844cf83aa133a5d4c0f5082d100e36f84031e7d2d0e1cd80f51ef2004c19b45a38a02168a4e0c9c118c90cde19b8416899f0c8426748db833a0a32418c45d09911ffe0e8802b03951b7e1228d1e84ff109c5d440818102091413f89e48cd302a4590427f8cd202041258245046a09fc4188f1d0dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x14dc26f8e449e93016c108444b8896383a720cfe1164134861228d209a270efc297826698770dac3424c379c2e14ac6aa4c1583ca0aea561c1e3025a0ae23bec77d058a1fba050c0a11586390461b4bb194aa309255ec52f077922b60d488ac9573403426d40a181422ae455e44e389c60dbc28147d78126363a3e8cc25182a131c5d8414d88d6053424147cb8fa21f2c21387d691630d4468948a99d2a082a453c8a7115222c2033c35f00cd2b367a48d0e945b30bc61d8317188d27de021804915991826022860893a3293451689f71fae2742488c539122142a61668934a0eb14c4829c3a9074e0052805c63720e907ce2b086990cea39140f984ca9b2314dc26f8cbb1a4e3b5c722869f2016169c03c850299c7198c6c845dda0a621ca2dac5b50b42338a07fc0ff0bba00627a6c47503c21362462c1e30419022607c83a90111175613a85d51e9922a646284271151349e65d8d271c6542962608bf69fd72ff47f58b9a9c3f343c256471d8f8a1c0c04d871c8ef30b143bc4019803201c4065803c94b30b9c1a8422f97f22df45f68be1045e2e5a52aca5514b12dde297839d073e32141344b158a5214b4252462180b63f1218fcc8b0c420c7a452c45b1be51f260f0847516ed1a3e1c9841b0d1d0346068813e8e130ddc28347078e0e1c243e480911149228e1888e1e8e3f1c7c3cf476582e205fc00a471f8f6e0b343cc47058e0a1d94049809111451c163a9870501361c7a579caf315162c5284fc1310f6541de4b484e912d510d61d0811b086a104a735c3a1086639ac2a9812307bd414e16287a2a08742944ca4ea58742360409183dc9cab12ec75243d59bea0f540918d809c0339544d240fb8a5214bc7004087810e03ea1e3c393084e0f1a812c4231ee1244629d853512213fe632a85471245352e29c83930836352a424c41b06e6212251cc9e1147127261bd837513913f9e29e909e9e9b0874829470d8a7e3d321b0c5370e190b961b082e485c70d041714f95854a3e52753c55720ed39a60f88e689ce30a7c6ed4e2d88da4092709c5571ff103fe07f8fe6943b157450e4acb80862b2a672c4bd1d4d08b61af822c984f14e4791427f8a7e09fa50ec53514391f8e2618f608c4b38b47aa46078fc607422fdc06b208508be0a186250bf6181c613822f1779309e18d8aa3038a2fda16ac22105a92b7664182e7061e2b741c3404f80da33940274ab78a4e39c252bcab714ae309a5efce1317bd429e292852d2111429639c81310f6135261818d48991b323465f4f059ee2195c32c86630d363c146f94e879ec23a1a204c441118610226aecd5d0ac93c0e111836b0a0d0ace1598f031f9533c66788c5a9aa337c42be410399ee040c6a850a3846a1a3264ec2391b95297e52f8ebe94bb0c5c52e4abba0b6279252fcc9d08f1297622d849094af2aec61a4a5594aa295c2748a5a94ab13842738a5494b3296452f84df14b942860ff806d0bed427e23084e90925427621a8f1ca13713cc68b509989f6135a84bc4e71bb9425622883869fe7139c7578ff3092531f60f2815a852f0a5c63e4ebb9d761982849c15d1dad202e15e880aa12308e43464cff88660e846aa49bd85fe0bec4de436d86da1094647489d99fe1dd23a6c2c7102d1c6667c830e8dff1bfc3a6809301361c623a6c74d01222272847c4e11e9d00b60168116a11b0764719508b9a8a062c243508999f20c4a522d005027e2d722f0c9e1148910c62188f1c8203004c0f34021804201ac08085e101d1421e14f826aa10b078c107508386ee140a840c18f1ad522ce0bf88b2a0ff0e641ce8f14a0fb404c56a8c8309a93ba605c824b1dd141ee2788fdea0f30c0c23c507788de0c3425150758a360eca839c17d202d2bee0c48d6a914324ac16087a88f8b1f1404980990f251f163e28091114128de58f8afb018e2a82511c41b144528a651485c3146d41c6293852f05152aee55b831d1575406e23684670981377622d8ddc90930c8c424901aa0df1634059506d849235b2835c4df0a0541a6125905e8ffb0e4c3fe506789c23762832c5250901418e1908edaa0c30b3411c80a904f505060a080dca0bf07ec6a7505d83c6136a144c52d0a4a0a2282dc1811b1117061ae85c099af1c8c39f82cd0e4d000e0558cd7000510b621f842ca0b335f426b50578932396c26082eb090d415626981eea0a709d40cb5051856e07ba700c15703dd33f617483be85c70d6c171832a8457140411541dd83e60772073ce0119fa039a55bd051156e0c6c6155051862e0c645604ff5846240e2734c7c1057e21aa727ce4f134a40446fd89b89c9f393c8088dfb1cab23b4166892e87af0f5c1e78530923b1fdc40282cd10451f8e72a81d28eef393c4dc477198b224723aac8eb059a24b2386c45b09291c2638387548def1bdc384877701321dc2384c09101261f8a37bc70d0dee026c38447bf87261efa3e0c2c3057a20123cbce690e4d1e3e2788ff48e433c1c15d46ff8dfe1f0404c878e8e0f1c1c3908796a09f14c415684da95730c6c18b8ab89ecf0e647b3504d8342074269dc2431a75412e1bb8444a0930e4404983b2996b0a4c65a4f19830a3c62823c07920151efe19187bf08114116294852d094522662a788989ceb14a473a5043820204da814c55108da40a2820c1cb039a0a6481fcd070421) (ReplayFast.packedGroup 6 0xe3c7d38d0c903b207415f893291af0a041228169047a388446b800b1ee6259c4bb873511da157c1c780a90d321a5c31b863f191630a41e48d6b19460c1c64381bd0376048c18c8e5ca28b03c464248d79c4205a44e291010b2a19cc1408f730abe235c2c791229c4312cc71050d39022381616387a4850309142ac81a105260a0473c4c3b8fd24402618cf7313cf0bec6d549d98f460b1c40749c5903a0b1c3d8416982fa42b413b858f02d124ee49282c10f451d1e49982c10f6105a661890ad20e605f482d81770e8e376c7a481c302d123fe4b889e711c91d1e488855f0d2e31743a388ff120f157c34c86631be21d3e201894c8e8f24442af86970c1e1a6431b87470e9e37c44338a1a8e9f28243a7890691ff43d44d0474793b21d1c4e2893b20c223fa618d073122242b482d9107186205dc45a8bea98631ce44d9893312f641844784277896e09da5e4c44f06b12ed61118c3a96ef0bc429384a89153303c5598319180d12b62ab852d095a212a0f7c1ef041d17be0f790c48a0330ac5e48501186105a62f781688e9732cc877869e8e8339440cc45ef82fa22a4709826901f6434c4254169a0e6416c2ae817d03e20fec5c48c2f02d209a22ccc2ff05f61d020b4c02704ae092407d80c1176a2c3459d8047028a01ec01981690bde166417982f50e9522a60be8e950356082a13bc231207e22a211ecb77077d08ee03a8dd11bee34b40138e0505ea09e413b823b047a00cc66e511fa23e203a8a1c057005d36ce6d98970a19b0e5c0138394895b0c3425640bd8486156414981a1051a02f43008c8492834334843474f92821d3a8a0c18304d544fe11c909122530e5c1ca5047861a44a24f3c53b0abe1a7c2d386990cea326422e8eb709c2225c80c82cd208d25064a089e7059a327287ace0121e93bee14f8efa9edf3dbc43f513d833e44f26a7ce0f1aca04bc02a84430832353a883d107125d44764bb8d8f12cd118e00090f8872b183c0548dcb04fa050c10e81990bf2166c23183950c15063e85883bf031e447289ec1df02b531062708c4094971384525513b90fe0b143d751398a4e14ac457513799223ab289ac0ed1cdd22ce02a88b281ef03dc89a84150a5e07ea89ac0f7082d22a645481cca2673d8420a490d8a6e2432898c5ad1cd1373e1c88dcea25f42743d7408984a60222779c245105136061d08d810822048c78983e295df0afc496480d95de20323fac7f5057e0af43ef48239de6208a896c26b03063bea895ce6900163652894c52f0101449e46e82bf0fed44960008e698f8239a43f051238f6e0b1c411512190220afc493511f857e24923b9c2c30ee535b62968d6c83973fd40be823118a208440e681cb053e341a486c5390a76243288ec17b18a5446e0c29086a233158c34c860d11aa23b288bc001222b207c15f89349c430614710476188320dac3b04ec984be3b223fac85905861fd2889c2112223341c15381d29a770be44ea486d82720462404c3bf0fdf0e741cf85208f27092c414477d8efa1fbc3c98001057e21b23c9c2c70f251df616182bd0efa00044044521830e05d400a42618ac61a6431b860d0a420982451c815058e1ea23a2c2931a750f862ad83e08e1f2a8c57e80cb16b91bf623488a2809b1bf43a2804d0e1d443e43f910d857a24c2885c81b057e24c2884c2311ca5441e16087aca20b08c40f18de2a13b0b1c40d47cb87424272140c2810519024604887ca913b227416382c11009440e0918e6e8503090c1408266a2031eb41638818a1ff0af44944703858a1c0a87ec935057a220a87bd0f70f593dde1278f768523092c14882b6a1f70b2c6c650f9a1f224ba847d08f125d43e615f8818a1ef0b1443e50f5933e35fc4d2508f857a21f2699cc8507470e8c69948d78d2e317434c8675211e235c6bf5047a08e140a879c3031b55112e2258e7a87bb36041d0859d07fe048c1f183dd061a35f22d2c0a90b4943c65bb83bca1df138481750ed8f2a046270fc13d0226048c070461b9c3e345a0abc15703d90a46091829085a7186c16950eb837a35aa3b4c3930ed106262608b6c82ef0efc858839f073a06240bb801487ab10cc1ea50e980820732873c55109e61622872cbe517e20c5c5ed50b9a172045a744cafb1ad605dc7324d9981ea39ec6cc8ac31d11438e1988d98a1c304cc6654f039e06385286fc12907c9437602081ce828306fc0a050098246402283fc52b20fd436e68381189e73049479c50d98682324286bc15d217d435607a8f90919f11cc46750d380b2083a868c245053e3612867cd0b1a7139ae20d8cf087ab154c1ea8e6aa19b05746e8420188b6150c10050cb80b621c408d8116a19307541118de2a0f3147c83c50c78642404a7cec05b1db6045c1908f9c917311b445c50c580b6083a817c5a7205e1412861cf530af940a68148c83213543060968d549edb078c7b6905c975314bc5d450bf853e31ea225c44b1ae53fc68298ff10029409e6b5824501ea409c0168d5b1fb142f61f58d72a17713cc7ef4df59b02048c6fa4d4f9d0a353c0ef9052a173046c08c400380e6000a543ca870abd28162308a04911f039444750b78316084285acbe1172e123c5fc50b3871e4242858cdc704d142be00e8134957b2af41344a5f85fe116c52f50ad82fa35aa855c59507f92c4e0548b129fc3)) (q (ReplayFast.packedGroup 6 0x3ffc10843cb921a157c34b863f0dbe25ec4d3830b07960f341c6839308323c744c447d98aba16541fe90090cd11eae69390c91fc11dd6230855f0d3e169c33584df20d623f42488a8702ba060418b8dad1385146e105821118a23ffa1b0c3610a363c32373c87710fe0c94441451b831e0d841d5851b0aba0ff41b08007121a157c34b863f0eea35cc16388131036205437388168eeb1eac3d386f9113e35cc3d446e78616352a28dc361000e146c2ca890d0abe1a7c3358775213a1b9c2af869f0b4e19ac34c86631bee1a8c3394775921a157c34c86750eea1eb43d787b3211a364228dc9c506c3001c2ae83610462146c0c084bb0422072c888451b8aba1f641538901027e0ff45ae90430f3a146c22e8ecd1f6a213a480c59506c11f661b0823103e2001c486855f0d3219d42ae825702fa3fd40ea8c510422341c3ec8595027e0ff448088ef1236163448b491b969a2d545a88a89042a36dc7288e2a923314441a8490186c205f4118855d0b2a0ff412b80071fea31443ec8de901820754486855f0d3219d44808461099613a42c6813f122e1cfc5898980922f118479a90049203163434b8c5d0d3e1ebc4bc899d13261cdc4d6847b191a15cc67647d98422341c27f81f10b2a04fc1fe9043169a2d545a88a89042a36dc0398e2686c315743ec82a706c2001c4868eeb1d9606042af869f0cd623fe89d88fd88c2349c26f8fe103aa124c111820903263ffa3ecc3610dfb06048584361800e24342af869f0cd605dc1b086fd0fb20b1444043618aba001c2608177054e24342af869f0cd61a643318eeb1ba2057447e913b12fa0c2c1b08be503260c4c00690dc91fb157c34c86631bee1a7c2d3866b0d4644ea470c91b122e2464192890a91ab240435188fc8f3b3a2c4c8471b932e427c39d46fd933a1b9e4d0832512ed1a8e26f8a5d20d519fe8928f0c8cfb119437e460d8a723fe21e3c53f078d10b61ae842c866f004419b44cf808a27da156c2ad01f50dbe10a90a0864b150c502409592d61ce4703897a800f001c2ae80bd054e12dc8558bf680770b0c3fb40079f5e001c05e85650d2e183c34f85a70d32191c31483250916133c1618f7302ce3cdc847873512ee23b44d080a909c600ec04a82371b9609f410e836f1ace26141c98f9c86df03f44aa83750a0e19fc1a48d99019b0c8c4c2403b81521ba42b286a10bb61a5c307911904b2372c35180cd043a050c01d867c82cf3dcc34c86750cc61a5c22e8dd1080634b40b3836f02ba0964045868d11c61cac4a786d32251133e43e85650d3219d4331845d1ba2100c0ae836f011621ca1b7c00b1cd1022e86284cf1db5001e05e8abb017a22042b286970c1e1a64331855d054e122c7b989af0dbe267c39c88f10dde0bd411b827d011602541b88149000d022e11b85ab043a064c2b286a10bb61a7c2d386990c1a2354066815d02c200e401d867d03920dbc7fd40078aca1a5c3078f730dbe1ce447886ef0dda16ac13e808b000e087472142f585ea117c23c4325817a0c942ae82a707f62fdc57e84b30e2e1c6c2b286990cc637e474b451b8f0a1c54098887a864b02f478680bd0aba122c82d8eeb0a363f1c2b2869f20b61654192451b8aca1a643318697058a3dcc3d386bb0d7a1eb43cc86f9207a11746e88237219a213a192c88321ee163c8778efc84ef1e7416088e0817b02f413b8325103a446c14a908721f2449c0ae853b19310c9665280bc84ef39c405e4241916a146c6ea40bd996a090413b80bd0002449c29d824104ee02f4000881d047a448445a8fa6817b09040b489c5017a0c941d5853b21a622d47109100864b22741228f6708b2119488083251ad509de1208277103a1b9c0ae818518ce43e2373c24104ee05a46739121202e449c29d855f0d3237c46c490f884ef09040b4824504ee35ac0c18c8701e234ca05ec0bd202d09de12089c51ad605740c28c672201090647f90ad20e605f482d8c3b1322416c4768c590d42197434f85a7133e1b9c37481f104ee26841bd84e30a06141c1208444987705dc61d88ff215a05f413b857d0cc637c44b584030a3a253261dd0ad0e4e1d1c82d910711fe41cc0be88d72166316434c869f0d4219d432e8d2d187609dc62b4c3b8b4e07c41bd84e3205e141c22284e500ea04c435d8cca91ff05a48568ce702fa09dc839905b11fe23b44d0853b18b21a5c62e858f21e923fe83988ff0d32157c659853b1633163c47b48ff9be225ac4b6858f11fd05a658c81691cb90a0668690d282d305a458c8001050230ea1d5c799058e1fda140cb1902d200044e282811ee60eaa3a6c74d0f5544fe40982c70f4d2c6683990ad1ee605f482d8169091615742af86990d2e18dc8a383f9229244fc4bb873511da1ba4373911d133e259c49780a9012e023411c839520122c6289fc169091641cc85691471ee6157c34c86750cc61a5c8a5914d1bee3744696845d1a1a009c49388e50e5a1b5c89f514d9ee6157c34c8df112d5452e8398f730abe1a646f889609a1b1174686514982d2416c83990ad228e3dcc2af8699220e37c45f551478aba3f1a859c8dd05821e62393c6f905821c9a46bc7ab058224b20b4c16911ae397640e8cb51cba3e9e71090f89cbb3dcc2af86970d32449c64c845d02ba42c472e82bf124e34344944e5d9022204c85988049a1b) (ReplayFast.packedGroup 6 0x14ec2af8699134e051c0be8f4912b23d4c11e896a828f15748498226819b03340a38275030a146c28fcd6b1139146e0668275092b06146b6848689232534191896288f71c743e2875084eb051c7868147019a15740c0905b044e14ec2af869f0cd60a9c47f8eca83eb0dd41a641478a7609d42af869f0b4e1a640668007028e02f40c2818f086a11ec6b591152216349c7f0882303ea374c402447b8b1e000429d91152242442c23084df1a52349c282832103ea3fb440288150722424221ac1851ce610d40e18e0c886b41b40b6d0b700aa422a0b5c37b20d5051e13a80cd0a7605b421a855d054e157c34f85a70cd6284c7348f210552138444b850300f2051c7b784b309f22ff20a3c4611a4e124c0a3816a886b163c33f816d8aba0a9c29d82750abe1a5c62e869f0cd61a6433a8637019a11dc003818120b6146c1118491086a05b424a8883135226dc15e847b1eb6210c49a449591fa225c4d6447b8e7633144c5416d8a76163c21a81f10aba0ffc5be8bf7038a06bc5518b970036050c0b685f508f60aa446081f101fa167c12f8ec91b9a0ecc7e9851f0115124613e80cc88f743f447e910e886b25b447e896884eb033425d8c6f0aba03340b1913082d3249c0ec881082c712ec0c0905b1ce6089a066c0cd02d203340b1847b1032268489580bd133a349c0fa8fe084df08e4435418983b2349a0b1c0cd02c605a623d910082c7033429d8163017a163423d855f0d321a5c33a8c5d133a269477990f882c744ac066c1690a76001c23d87350abe1a6434f86970d4218dc3358c5d0bb6125405e899d08c203343d68093077206244d284e91fce36d4248827502c506260b4853b08f6157c34c8637000e125406687ad0e6a41244c280bd075a15742c784350f3a0ffc2c68188819b02f44ce853b0abe1a5c62e869f0cd603344d284e91fce36d41658e0104de34847708e8e819b02f44ce80cd0b1a2682066cd290f560c844aa8fed0199125629d855f0d3218dc39a887d21ee02646e687cb130911ee7518168844f0a9c0464169892a05a44b388112242002c7024169892a05a405e853b12ce25a42af86990d3e198c33585a71bee089c351896c844f08c423d9077044d125611e81688797163412286990cc619d405e8ff50396075468e83210806246434b8c5d0d3219d44af882912ad05a60b4912b1e1905a60b4853b0abe1a6433a866312ce21d422e8dd1058a05743d2808b0e9d05a670d8006812b08c425b9112811b08c428d4007811a25ec04a8169121a02342af86970c7e001c4b581690dbe269c1858c28876b35ac4994095811a159434c8881000e02521cac4bb0395025e1c7853b012d07ce64c845d02bf0574045408d9ee6001c2ae855f0d32198c31b83fb011a239439188e70fae37e43cc88ed02be02f42598f7882bf239c7b9855f0d3e19ac2ae88ef064a41bc479408d800e15747b9855f0d320fec331808d017a0a9c5fb84b302be07cc0cac9611bf225da0afc72d1bf21cd2046c0070aba3dcc2af869907f61a7c2d3866b0cc602344b089791bf211844bb819504ae0614139897d20d6137c0af849116fa2e2418d81c7151d09ce0c284bb1ce506567b9855f0d32198c6fc89770aba0a9c0b3887717ee12ec1618775102502360038f730abe1a5c31f869f0cd602343968737071e025e2308e8f061612541398c28811b001c7b9855f0d2e1a640ca855d07f61a842ed863f0c1e1a7c3358637015207cc00481c3036606f41e585f9071e1f5c614803706161bac3d7886712ae3d241da808d012e35ac1348931204614bc11a8529049232741ca815701822c5a1dac163076917e64b4832512d90f2e25d83ca80132cec004811d161a2b140658b6c879702a42af86970c7e1a6433183cb18520c2c6fc899c8797259c4b4845d1e4613a4113c58d12e106562ae83fb054e07cc39687370e2a0e3c0ca41f38796002433441db824604746df416b83ea076a0afc46102be349c26f8fe120d605140f98079044e18140b544eb8d2e1a644b68d0d13410f2e334811d0e1d0d8638a82c30e1508fe34b869912d226746868978832f000440e419588c23a320b3c87702cb0b143d3415f88c213ac0ca400782ce0d84003890d0abe1a7c335855d047a0a9c1e587d902be239c192830b11e612ec769831317c9057e486855f103600ec230869f0cd61a64331885f0d8a1b0c43287df0616309c6e8800b05ea057c0b2849509d621640cb85f90b360e5c11f868c90371184486855f0d3e169c33586990cea198c40d88611e4613a42c688f690c319d4331890b1ba2100c0ae808b11f5206e48688e11ba237dc201815d011623523ecc16711e10f2e0b3800711dd09f60c08f8482cf059c1b08007121a15741e5823d1ede0f34895906f0abe1a7c335827c879b204c161887684fb0c94509416786c2001c486855f0d32198c2ae83cb02ee0a9c13e823120de059c23083cd1e461f64274858d0e7d0f364bb8dd1080605747a4894e82cf24342af887f02ce267213ec55d000e24342af8361079605dc15386970c7e1a7c33586e7046e09f4747838d0eea0c9418583930e76262c05483cd08323c723bac97d0f561dd213ec007121a157c34f866b06c20f2c2ae81770dce08dc15386970c1e169c39b8979135202a413e819302ce26740c0910d10c2255c1ba85070446))) (q (q (ReplayFast.packedGroup 6 0x321c83a80e519ee228a081c0bd092a058207cc6fd0c8e44fc37e889d0e9a09146b58c8701ca33dc45180f919de31b205ec53b0abe1a6433182d3032a07d434b8161050214ec0b082d30abe1a6433181950d3e19ac08184eb064a02f411f410383ea0b4c0b0853b0476157c34c86370c0a040c4c8911d02160bd467841038abe1a8432e869718ba1a643238d0d12ca2fac0818afb12c616344b88ced08460b2c6488fcf06d63cf2169c16103ea0c041699100860339c400342d388ba0cec6a142818502440211dc5610d2e1a643d387ad1a1a1e920b0c1f5000e030c0b0823b0a76157c34f866b05a61e1437382c720b61f82169c53b0abe1a5c30782372002157c350865d0d3e169c1628eab0d7a0f2c3d9423b83ea0584180853b0abe1a8432e86970c1e1a7c2d3866b0d3219d4331878510f621dc36486c710fa220c160837b064a138c3428503088a310403a84e50b8e0b4c11d43018a76157c34b860f046e40042af86a10cba1a7c2d38f0d058a3aac16190f70d7a1ecc817837b09c613943428cd3088905860b0853b0abe0c0443d88770d2e31742c68efd0e1a3c5c65e43018a76157c34b8c5d058a3aac3d3858d1e2e3bf444a913a82c314ec2af869902c21b0c2fc887d116a21d20b0c53b0abe1a8432e86990c8e05843c2887b10ee040c6b7887885eb108c2c689a482c314ec2af86970c1e08dc8008c5d0d32198c1628eab21ee1e9c35e858d08ba0bd46fb8dd102c23bf4427830119da108c1b68397059e44dc1be8cdc8bf317e47b146c38c6e43dc22e851b8a3608dc162868d1d2e0e3c3d345f98cc6097c6e845db8a42362213ac74f12cd07d613a80070a76158434c85db0bf2446c09e81130232157483781f5142639a47078c950b1e3c847618faf18c63dbc230884e83eb012c314853b10e201540c086c312fa253c17c81f48d870e3c24384591a8a1a3407882268bf30fc429d85610d3e19ac2ae896120de17e488d8621a0b63f0a2edc53b0ac21a6413a8007027a0fc42ed860510e209048958ca521f1176e00382750a76158434c866307e219d44b3874f03e6002c890427584ea14ec2af86990c6e176c310896512ea219c4a9855d20de147436146218bb61b144668621000d1b1600385db223614ec13a855f000e030c34f85a70d4219742ed86c50cfe1b7c4a788771c4a209415e812f206d1b7e29d855f0d2e18fc34f866b0d3218dc43380970da7416c4ab46c581fa157436c86d720de0f2c4b646c380021a8e57788168c43446c33f45f5a236001a2edc53b04ea17d42ed855f0d32181631b860512ce25dc43389548c0b198c120874e8beb14ec2af86990cea198c4b28975132235241c7845d1ba2254c848815d125a022c00545db8abe1a5c34c88cd000219fc23191211a1a24a415f88128a3721d46c78876883b14ec204c55f0d32198c4a043b58836102219dc15d216109d61e080070a7615741da897504ea107483789530676265c54384e113351076677818f1ade18843f5433b8abe16344cb8cef0d32191c4a9838506ea35bc4c1833b07260c8c632888f17d109d613a8990876b001c2ae83b5083a10d60598596883b001c1da853b0abe1a8432e841d04ea25dc23189a5084622da20ec53b0abe1a8432e827512ee26948128954876b0ed4677858d083a063c6b786210cfd107629d855f0d42197434f85a70d3218a407e80c3083a1b54369895b0797138c1bd85030a0e0f2c222441d8a7638941b9812f0232012c1a48323077e063c6b78879071a262c42784c5150d0f2e2728686876b09d44bb858d13420dec80f8d6f130909d629d855f0d32198c22e8c99080605741df90b11ade0e341ce912b109e1884439426f85861c52113c23704dd065e2fe8444812b0ffc0404007800e025447841899e063d2204ac007031202541d54189800e065c0c480bd02fa23bc4798cbb09be349c34f81d50b4e378410541978312001c04a80bd072a23bc4768cbb079642ca0c4c007012a058e766885a812b001c04a80bd032e058c11381851ad60622113c00702c6089c89341898fee23cc477818911b9089e00588ec82c7058c0cbc595000e0334113816382c6001c04a80bd02fa10d447988ef0a6e349c0cb81d52189089e00380cd02c6001c04a80bd02fa0e54118858d1e9230f448388ec832f23944768d4911c5058e11e8094819b00048934095800e025401dc03b10b502560f880070e461b2c366809511e6159434f86970b4e31740668b19028f138444b8eb71f7a348c28140cd8aca1a8432e869f0b4e23ac47986cd0d9607c428d851d11c502562ae816311da11742ae8d4302ba02541134007819a001c4e280cd04ea001e0a380cd135e001c2ed899f13ca02f40c289a7032e163c4d98dd30769001e0a380cd135e14ec003841d086a267a20ec17d047a25ac6a489591e922ed470a4007819a220406687390a76001c20e896b198a1f2c4c4441d828e033439c800719ce33d44ca81f1135e1bbc376853b0abe1a8432e869f0b4e15742cb88c10c260dec4c48507088a1074281451b86ee420c8258507200608648704147828e03344e2851b019a051c139899f0bb7002c40e451b828e03344f24147819a051c13ac7b1058a22040be8d6b0e8d051e0668739000e15740a380bd096e0a9c4408e1b12d602645804147819a15740b1899f0462) (ReplayFast.packedGroup 6 0x3f4653906f0aca1a7c35086cb0d9a23ac47188e711e6169c32e816481bf025c00388e311da430c4728ca71861025e04b85f50215025e06f809713c9042e04b899f01be271406f800b012e207406fc0970216037c00390d10e8d042e04b8eeb01bf001c085813d10e2025c0858195000e0fb42c789b301be26bc29d82270ac21a7c34b85a718ba416c4d38fad0ec23bba113c097000e0654653896b12b2267c7388303012e14ec44085610d32198c0f9d0791fd1042e04b80df135e001c4ca853b0abe1a7c2d380c301fa1bb437786a10cba042c09ac3772106412c28390030269065604b800712f606544ca813d10e2025c4bd8195132a001c4ac83f10b1e25ac4d98cb30d32065e31b8866832b025c06f89af0dde1bb407e853b000e030c2af869f0d42169c32e816512b2025c06f89af0a76157c350865d10e204bc2764165a0960ddc74090830a0e108409ac2190d0d037e2ca80970a7626542af80df0217256402d8f0081bf14ec04b855d000e037c653896b1a9241bc4cf40df812e25ec2ca8097132a037c4ac853b0abe1a8432e858d10e226cc0978ec081bf025c4ca86ef0dda03f400380c301be16344d940df8a76157c350865d0d2e31742118ced0e1a323c22182cf20060de42fe40bd87223e7204bc0970bea02f204bc0df012e227404b80df220214ec00380bd0ac21a6433190d71ba1025e05e8097000e042c1f6829f1c3d042e06f800702ca02f206fc0071ce202f206ac56101be1a6205ec0bd1e1a02f40ca8097000e0b4c33f80bd812e02f40ca8007018604d465381f30216163c29d85610d2e317434f85a70d3219d431b83ed1d963a5c77e84e1111235fc7228d3d0a061064167807906d60d740cb82f51c9a0c5c1a88c8114ae2f8406a83e2832f10f41e1840108561aec16286c6821714ec74b855d0ac21a6433a86371d5a3b2c74d822705ea37342b086a10cba1a7c2d3837b09c61a14281844500ea086408586bd0d76065a113c3a10b2e154c2198fed1f6e18bc190832d1bca005489d84651d6907ce00380bd147e02f40ca851c82c3416c4b44135812e001c09a853b21ee329c1134135812e06540038ca7026a0fb42c7853b0ac21a7c0b088b5134208fc4d2416182c2259a09ac0bd0a7604d20afc45d02be37420cac1950b2a19fa0cac595032a001c04b853b194e15748378ead1d2e157c34c869718ba3a6c0f9858d1dfa0bd476c83911c323ec426290a285eb21e411dc2c50f5107ce1d0858d1dfa07cc72584190fc610420f9c4e920b644ea0cac195017a07cc29d90f7044f22d474b41f38a76165409ac5610d32037c466899081bf19d40f940bd800e025c05e82270476037c673813481bf0fb409e81190226407409180de826b14ec86989d921e604d4880423b844e08ec78642d38b1e0fb429d8f21142608fc2b04227844e025c00380bd07da14ec16982f506020bf48688beb1276157c17c86990d3e18dc2d382810b1e419c726898e8603165405e42fd885e360217ac2d3017a14ec2ee855f0d3e169c2ca8ecb20ce163c77e42d3800e39c411dc0bd044e025c29d80070aba08ec837856107da163c34c86370cea05bc140823f12be25c4206898e850325b44ad840d131508fe34b8c5d0d3e169c27088890ec2140a0b7c16f085e0e8411f8f131d6108fe428816f21fa32ac887423b844e14ec11d8955116a253211dc0bd000e089c04b83ed0a76279c4b3887d05f230bc7648bd7037a2e1a113c0bd19ce025a0bdcd6b127504d60bd889c817b001c11d911b0cfe001c11d80bd0a76157c350865d0d3e169c34c86370c5204d40f8823b012e001c06185dd1d5a08fc74b82f9044e0ee211fc5dd1d5a0dcc00383eb217a416c0c08e5522763d5c1c2906b187e0c8c4c5422786e638941a6810b215d04d611d8495026907d66bb8268826b14ec2af86a10cba1a6431486970476025c003855d026a07d4113823f04aa0e44305846120b6443a13ac2bd1249095630b8878847f0e8419b906f0b2e154c2198fed1e260f9473680d3023201546a284871dda05e412a41f58aba025c11d823f0a76157c00386990c521a8432e81350c6e07d44a9840d130507d629d855f0d3218a4350865d026a07d44398951046e0e4474786d283eb14ec2af86a10cba1a6431b862901fa07c406181f4847f230421a4135994e03f40f880c312ca21d44a682bd124e353c24883731c4a0d1c1a482fd026908ee003823b047e10742319100847f0c0411dc67f0a76001c0ca823b21ee3a5c6a485dc8477030c29d855f0d42197434c86370c52198c07e81f104ea22d44c8895503eb0dcc71282f9069a42bc1dc4195800e329c04b417b830a42fa0b2c41d08c5040e1df87ef1f0903e62ae906e812f07d407c8097000e0a7c0c28c7b113a02f614f80bc812f025c0fa8f0c812f07d407c809720b614ec2b0869f0cd61b9c0b282c50f660c943d740978b2a025a07cc0f903ea040c0038e71220103e622e810303ea14ec634815d0a3e14ec2b0869f01f2025c2c78595116a05864b690ef12e1040e07c81f50a76158434c866321ee117408181611bf221d20b0c53b064d040e31b853b0a3503e604b83f1000d02f60c5826a812f05840fa853b0abe1a6434f86970d42191c335863f017a03e4081913f21a622743a682450c86025c891912f1ad642042a8846502f6)) (q (ReplayFast.packedGroup 6 0x76c17781f70e5a1b0c00680130a321d241a4c17d1ce213141a44749870a0284516901d174d14661c287490ace07de177851903b6001c3bb82dd070a07dc52a8c11183a0c5c604451983b611cc26b83850a32344c199832101421eb473884c48f5b0e143b082dd0f5a1d1e607874718351eb67008db3123a0bfc15f8eff0d463b4449545198f5a159c28c472d89723b9a28cc76105da076c36185191a260e1426080a1145a0ffc1fa82671ce214a43e2451988e607de689851903ee128a28ccd13096607dc132c8ad04d507de294855704ca0fd40fb41db83b60bc428c87511f81146689681db05e2004c1758d130e5a1f742c880070eee0ba416e8519061a13f23eed0131d3e02360be8e7101191cb60ed872d09f20bac17890991a260ba417582f1061a127c63b83f71ce22ae2396c1db1a260ba417882dd0e5a001c27a8777061a146673085188e5b1cb43b0c18514f11cb63968e7103b60bc417582e904ce14a455c472d8e5a344c1ff84c50e511cb60ed849909810bc6173912c83b7076c178872d0ea314341a8472d85e2076c36185970e5a13d425c854b09ea44b423788ae8e5b3b6c896850988e6040432142f183b60bc42c8912d002641540ed82f11fea0cbc0038d1305ba1ddc3a8911b0e5a1d8428487d985fe301a3a8c1db225a0cbc0038d130eee0bc416e83ff1806303418b85090a1a306a178d12d065e0cb427a85970972152c3a841db83b6099c297852d05e107de1c281f685e30bc489647d788e63a7a3d8c46f16ed1eb61c2874994ae06fc13541db8d86076c13387490b2209ac738912d001a1eb47ec812309f639d40d3811b01b91eb63a48591097213ea3a4c26b0e920e1c0fb47499a260fd436181db04d6057413385291ce2446c8968d1305da0b743d687490f621f141c384ea8f8b407406c80d70222049c1f247b19c021ddc6d982ff187a36b23a4c4b70a1a1d223d6c4fb070a1d240df81648e931d2405041db9bb6076c13347ab8f5a26020fbca57037e28b20edc6c3225a00343d581db00261ec416e838703ed1ec626981ec83ef295c5168d07038a06d40df8e4103ee1fda3d5c7ab0d86049c68f47ab9a261eac1fb47ad91ce0b3449447ab8a521b0c89682ed001a076c1f24799941a280c50447298712118a339c67322022764394874d06ea30b23bacab518120c7460e476389822ec228cc3f50876178460f44799c021ddc6d982ff077218ec31e86670d42157c28c84788e9f1d343a789f88ec3001c2fe442f885e3a921f5d14107d611b413581731d3d1d462378c81115d0d260d181ce83b3300c5d783490e9a07643a7c2f905fe274a3a6c2fb05fe26fa396c72d105d1ca688089d92186434a389c76b0e521db43898d930edd1d260d38e748e8f0c5c6034743924202a451044c798262ebc2638c228e5b0afc4a14725a18624ea38ec77714aa2f4218dcc1715620c6c606470d8a52411a37ec54b1efd1bb625c85968d87376c36145c38b862ac2373c59107fd1a1e122884b02021a1a36fc4b715aa11b480984f110791b4e398841f0e651b164d0837512a91b0e651889c8d772ac418c8c0c8d0f14b4321884a8d0b1f74160894a8cdb38dc392466b8a5214bc09690de8c0b10ec3024643865e136a317c4df149518165fa85e193c2178451c841b144917f642682bf129117e64fa82f9139d12760e9849d039117d685883fe8b87305c18e8c028a37101c55f450795ca2bca275c4eb083b107418c831d181513ae6008aab06362ffa210c42114f50c9e275832689ef11b41d144a98aae11b41eb84a889db0e1423144eb89d62a0c06284f687472b441d1801489d7031c27584ec89ef299c53544ed95d20c6457544eb8196032456f831915c1138e1a88d7d01411316015826a892b0bfc45f4463985e311c18e8ac488572a2c53d442196720c74599441d955a0c5c557440986ea0dec20489cc87b710743b183750e850c9e1ed832714ee29d220ec37306f61d22204c16f13920dec45d43eb865e3bea1f1cd0f02c90f2e4e589db14162cc4520400980122b121cbc12922050db668584d88693281c17c89d680132c3406380088677118426f866c864f0c7418c8b34863f0efc67e85270a560c4c0d28faa86032fc455382fd863a2f6a0b2cbdf02ca2f545504195878a2f9a0b7c16f03290b4e29682f08217042c5eb41d9927e0764416424183b220ba11fc7db05822522113c37313b5065650b8a43084e28a20b7c5c3144628a20b2ce111c7d042e551831917c1037e1ba82f906160c7a06acf4b0ac1033633a84f71061025e4a9830312c9001e04b88f10216025c01d809702c60334003813d10e20354066858f20b6025c0ca80cd000e037c1f68c3d0ac21a6433a816f02ca3f220cac59501990596471832311d1037e06f810b8bea035206fc09702c60334003813d01be025c438803a81bf037c06680970b1e24442b086990c6e2394473886711c503560038097019a035447681650811035604b80cd01be042c4768163007603540b2c5351631042e476856504821a647b288f881bf001c1f880cd81be025c0038e71019a0eaa06fc0df012e19fc475885b058a23343cc40df821617d406f410b812e23ac0b180970cfe042c2b286a10cba238c42d88e5057a23746a7882511d1042e06f809702160eac37e81628217025c00380c30aba) (ReplayFast.packedGroup 6 0xe5e2368c6b094213620f3c08908f2020414f81bd03ce0c9e13483270d0e0e22193c02f00ae0e220f3cd6b05ba079c2758cd702761f9c091832683cf35ac134846d0932091c0f384d8814b0b7405287770b8502961f5857c81130e8c1cb8089014a11e46738deb073a0c3c89c43a3810211e404480a519ce028418f90b0872f11e404480a5085e020219ec41d18420f6419e83970f8902261d1808905ba0204150829f011a0294083847887470204150829f0822022404682dd014a11e4454841d08c60cf41ec848e872f10840638ab2867b12146034107889e3082044c411014a11e4040829f054209146b5817302fa060c0448107190e048c39e833d07f6046c536433d87460cf4228842a867b31e40908a6c820f02240408d6b034a0914150829f0822029423c823f072e1154536873c811302041508d6b02fa06940c18173048a0a7c052846307f608fc1d18e13190e041c0918089067a01741a986728823029423c8081000e1044217cce7085d126e66b848f88a610aa217c46d077e149c1ce8fab034a42c2208c00701020a840528479053e0f5c16e808d083a0b7404082a1053e02344548c2107b20a7c22984110e4d10761fd8c2087af020414f82a1048a35ac0b98183034a13dc11f84ab1a1e1c6424f8d1684ef118c05083d707f508fe25483fa814b020405281bd216103ee24c861a814b03ec23c844f014903265828aab01962d8a052c08105420a7c23c81bd036603ec05282690a5a35ac04683fb05ba0324771841d09ba023411f8beb216635c43428541198d032604082a1053e11e40de81b301f602941348249048e35ac1fd849907b20c34064808d05ba1dd43e2848f113a09dc3a78aab018e2ca213bc35900b20052064c3fb061a0924123801507b20f4c6b582dd011a0f0c21e87750f8a00bc44e845300b2345c3a78c83180a2aac5b18b2908020da40648624814b0fec2ab8d6b011a001c23682690a5e08d42178c6108920f9405285ab04ed10be1fd8269061a212c6b5842f092f2fac3929106885f2f2402c889c86671d0c3b640fb810206cc0de81c308f20a8414f8abd1ad60b7404680fb03da125c24c849b0666001c3a78c02866735ac04682dd03da345c30d8c83066610ba07dcd6b04d2129444e80fb0415129604682dd113a084402c884b1cae12640f6448f8ed61db4270876e890b1d9c17f875288f3020415085968857141c2158a6e88232acc5728b6887d70b742e18db31c023d4c17f81d70a0227721e5c3cb0e9e30aa1a4cd7d0622004c3eb4265830a34da120c3030f7907de6d98e0105fe393a0f6c6bb1805037627a800705ba0372046c71f1b66023423c41db85f60bfc4a641d791c60b34492414187fe308206ec7770ec502360498cd6810302342ca8ca3011a164c04080dd09ea001c16e871c81bb099c361912d001a09ac030c17d21721a1c03040819946099c16e808d0b261b0c0a080811ce204f408c81130246037480e83eb000e1ddc5e74081a25a02040a0808d0b26075c67e83fb17ed075e0a0808d01021b0c1358e75034e092406082dd087a03f409d8ad719ae2acc5b48b2d0bd22c220e5c2dd19ae30820a0c6c3011a05040e5912c828309ac09e81408397092404080c109720b7404686c31bb609ac0df81a90396001c11e83fb1c8219b20e5c00d0d0e04ec03081188103099c04686c3039644b404680810e1a0c3422784c5014102068968081011a164c259852d0aae0c341324081811a1b0c24c808103970fb470f40818a5e155c040852f0aae04ec227844907ca048c08a8d0702c90236651808c831f03d41d38333082d0236896808d031e076c0e581d71b0a03ec7fa41d7831e076c04681cb002607b400382dd1a2631bc2c887770bfa10440eb8ea70fb212120ebc3f5180609045d741cb88e607dc26b8d8503960b9c822408d831e0d24009808d03b607dc0f6800703ae12ec25f84b705ba344c2fe8411090a0bfc288835105ce2ffc275910b091e06d45cf4485940e28042748a0e882330245d9824185fe09021a4c013031e02340ed81f703da075c25d84bf096e001c16e8d130bfa1d346048bad10ae442c274881c83ef0034008801303ce0db2046c4b70119075e25d84bf096e1ddc8088e011a2636f46d9418f83b6063c72b86c300260bbc0fb81d705ba1f745e84241940e09044a142f18f3227fc4fe41d78d86076c0c78e57000e1ddc672801305de07dc0eb42ef82fa17ba0ebce012022247488b81d7103907de0ed86ed1d4e063c72b800705ba07dc3bb8d1307ea30820fbc46f0e5a0bc47e0418f85de07dc175818f090a344c17882e90026076c252841106920b740f68c07184a1f442fc82ff13fa1e62208cddb082112960fb82eb05e2076c26b42ef83ee0bac0c786c31a260bc40ed82dd061a0e1426b8007094a0fd417744a5861a344c175800d0a9631dc25283f71ce209ac09c8fd9034e048c06e418f9bb6076c0fb82f11a2614643a482e905ba076c0c78ce51a2610441c2826b037e1f7a208cdb31c021eb420891151c161a8a3efc7750fbb445440e84df22151f165838a65063a2c123d6c91d1dfe0afc88a86a3103a447c7d2892a8e930bac26b451985d60b7418684b9070a0fd426b800705df1ddc1e58c1683ef07dc13382d38a5e0b4a0c7c00705ba1ddc2608a55031e446c1ff8c2283ef))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0438f8f4912be03ec6fd834b218e4042074c081053e017402682a101ba05f41188ff5014e1ddc700814104ae03a416690b31e92075c782814108463c7c3e587aa81d31ddc0a08cd70aca1a8432e815703e2237436886cf01d20b3c07e8f490b3e0b240eb85c70266041a0abd003084a392a083c44508860de42e040e991ba0b3c36786d10eee14d4700814119ae1594350865d027e1c7c0988f89197e11146ba87ab083215cc7cd892b16ae0e842698d551a7e075c6a48db2814f020415080e9133203a402e80dd046205f47fa81d50102013414f8211009626444cd892d11d61b94371873311ae41847a4897512a61f2c4c182390a6a1aac62f8cb304f61a6434b80a70c2a18a430782ab04f21014203821f212205241a5845b08be066418285fe81d3017406e823102fa0204150804d053e03a439e88f5137224dc11c82c10b4a1ed44bf8f4912ba1f2c4c68da311ea32bc35a865d1ee103a602680dd00ba08c40be8211020e012c07489a512be23dc62c86990c5203ec6fd834b218e26b207dc303047a25c2074c04d0d56363407490b311ce1f2c78f40e981020a7c02680dd00ba08c47fa817d04221aac6c6815719661a8432e86970c1e1a6430a841f083214d462f82a1020e07540f882dd09fe095c07d80fd036e08e413d82ab04f2029c10f80e90bbe178c2f985a104522dd46db8bc7038e2a5a0dbc9290f9624aa07dc13f220e06dc16082390f520aac0728e5f01f506de3cf86d10d9e04c45a980670889055e393872f0f961b4a083c05b2166316434b8c5d020e1aac62f8caf0832137461b88a082831d544cd40dd80ba013436f8349047a037207dc3ff03b6300a06ec04d01020a8416e805d053e07dc1ff8141038e144418d404da15a0174139805d009a16b411e80dd01020a8402e8595053e0ffc4b789a305fe35ac0de8c2e81bb013402e859502ae30f42b1869901f606dc0e581d9187a158c34c863712ce261406e8d3b1c9907663318df112d222944a641cb848a076402e41b7809a01742ca8081039635ac0de81b7070e145a0e5c2451cae35ac052d1451e7501360ab805d039613f4132804d0102018e1508088809b01340f48157187a158c34c866303b901360f48081053e01742ca813f048a02943ce8d6b037606f4031842b009a2b3a0f4c05d039609140ecc72109a61d420e5c08105420764040805d0396165402e81e902ae020414f82a11ad605cc0c181b71cca0ffc28b83871cae0c4425541e9a1d602020eed12f114a27620abd0ad03ba01740ab85ac83bb42b40ab808105420766003808882db07a439041578102017425b84f1202611b425381a51ad501760ec805d030a020415081dd03da055c739906d038605b20f6c1d901020a840ee8007014107763b0805c83b31fa402e4157800e3b72083c93905821eda07dc24503f6409a06ec967130a218c4c840c98ac21a648808ce3225d02960918129056d028649b82c10f69023602c802e81131ed4163882080bb020414f82a10112130402e800709ea037452a82451ad62c3c0dd817d190e1cf40468ac880bb11e402e8081053e03ec02e847901020a8404484c1053e08f4052817d1ad6041c16e80a108c6055c1fd83d90935029602e823d08f20204150808909820a7c05281730306098c0648a2b05ba07dc18888a8819311cc13b80c909560fec22890ed1645032623980c8814b13046b582dd03ee0c9c0ab405d81020a8404484c100ba001c27a80dd14aa029456481cb837635aa052c08901020a8402e80dd048a0a7c0038a5509ea13046b58b0f02fa321c39e808d8246031c59f405d81020a7c052808105420224260829f00ba05f46b5826905ba14b40bb808d115203266be909880bb032404082a10112130414f81cb00ba1e54006818321320c446b5852b05ba0efc04688a88397130427180630a3d032604082a10112130423c81cb02fa09a4064852d0e52113c27d90590141072e26081cb01920e220e5c4c1014235f41a9889d1ad6072c673831e8397130433941579566301c18e8c1a81932f241ab8d7d0955022623c8081053e022406480fb9a0e04ec08c40c981020a7c04480a5838206ec68382110a3d0226044847901020a7c150823d014a05f406480fb020f1154438838881f7118c05083fb08a60c3408c805519a9032604082a1014a05f46b582dd011209a40f8823d0916095c0e181b31e9203ec00380c881f705f404081c31e9206cc11e829f0542084481c80551096041c1fd838901f5041e42584ad061a3f9416940fb8a5a14a438680fb14ad03263bb874f15562e045cf8bc31b6e050c10a8740814b022423c80810542072c00380a50192055c16e8777020d055e00380810542079a064c0a50112072c003823d01020a7c15080c905ba1ddc19e8746819308f4040829f054209146b58173030628ac2378276814b022423c81cb000e08f4040829f0542070c0de81b31ad609a416e87770a5e14a40ab80a50192212c227848b03da2e145e28ba3175e126417384c703b903268a1844f03b102966b582690a5e14a40ab80070eee0b7427584990e2602948a18a59109502963bb82dd014a1d3c22980c883cf002c4d141cb811208f4040829f0542079c1eb8397064e05cc0c181a504c613dc11f800903950e5e236823d053e0a8413b80a1048e098c1cb82330399) (ReplayFast.packedGroup 6 0x7d42968525053202d4468828c84370cdc0fa41f7839604ec0fb81ed801207b473441c38386030453c81cb001239a4243852b08d611a40f78055002a0f8422483111d9d07d6243846b1a8a01540f741c3839607b4060848703ea121c234852b0912115422983e11a8a015410881c3038a34620fbc48703ea072a0e0c1c3038107d6089811901e201546a241ed8182092c53c80091e42159434b8c5d0d3219d44f288291edd07a607c81ca83cf376466481dd89ba3f6a0ecc0091df907360048e968397030400481cd14f23bac74d913b0aca1a6434b867518ba072c7c681d51a4e3b2a0e6ce550141072e7758efd1d361e4c89d41c1890e12240d78288817702ec1f6867c836f02ec07041ab8256397a0d2c3db17d906160ea8d268307002401d417d801239a20b9c1e5145505b62ae8434810f1a7c2d386990c52021a0adc2c50ee5041e16287f281ff0dcc3dd40fb84361aa2060ca79000d029e2ab8ed4810f19e48418321010d02860048f0c810f13746ab40818a62056c629406389e63f8a030c46d0c3501764ae89b106462632026c4df06463bd200dc3231bd9002665a804d0b16018c0268551001209146518d6b02fa01740de81a5190e006c0788c8519f237f43d8401b814e002604080630012090c00d82930c0244b2004c107001203fc00d804d010e163c21983dd009a021c2c78d7300c205f42fa408780c6013407d858d001208f4030817d20b609a412380a1010e0bbc0604087809a018c86580868037006c040c2a10b160202083c0091ce23b7200dc01b001203fe6ed8edc8037028407f829300c60024083816d046a098c0e5896f12ba018482d801b134626c4181845d11ea18644bf416d9a8e018200dc0630526006c0264087810e40a2052c0a51c59018e031861100c6162c026406382da42b40b6818502e600240f3816d00c606141228d6b03063cec0788d0b190a190c1589134830b05b4053d0ad014d05ce0c281f482db028403180ffa1960182064cdfd06ad018e0318ca300c60324040ccb5010103260318ddb0b160182060c38507fe0f2a04ac9e906162802044c37b06ea1ee2031c08902fa35ac04a806305260f54026409580120a84044817d052606ac739823d01fd022604480951ad606ec149804d03560a7c150858d0b1e0302044c0951ad605cc122816d052601342c782a1012a00246b580c9011103fe4d188f5135625744b78937131a0c0c22d854504720e446eb40c187fe13b2031c293009a1634004829305420a7c0d5806302fa09a412480c1020e0702031c06303560a4c14f82a10012041c07f8185012a000406481b683970a7c15083fd21e107061fe81c106662cea0e0c38507fa272c62341b787f6072a031c06302fa35ac149829f04d2092406081ab009a163c09f81b7038213420e5c74f185d06ce18189c083570a4c026858d037a0a84134852d0333121c26040a18012028207fcd6b0129029e004808880c7002403140958542018676e800980c2376c0309073000e013400484f302fa025472b80a71c5a06ac108805919a9029e04a806120e6001c026800909e63d34236855102fa070c0d9861b0422016425684f6812b01848398007009a00240be801b810e40a4134852f086e006a043d09b08da154427981b30c362a146418acd0866006e8738125082500260308ddb03b2021c00d8008810f018483980a68037432c0304009833201848398007009a07642c7855d053e05f409f80090aa633fc858801b038210e46b582690a5e021c1ff809516da2b145868b4b189635f407f84071885006e030817d20e607340ec400980c241cc026858f053e04fc0cc855d02fa07c412b81cb07f207740e081ab17122db45d28ac5003636dc03880090be238ea0eec06120e6076414f819902fa073681c8c51039a084402c804083b301846ed806120e601342c681e9053e077411e806120e60134003858f02fa1574134852f0a5a07643e585532172081426d8c8301290766030817d20e607620f4c55d00c241cc026858f053e08f41fc81e90382070c27641e980c241cc14f817d03ba0766108903900aa31448748199833207620eec1cb00c205f46b58199092d07662ae84c0839705dc03041b788561c9a0ccc06120e60662030c0610e8a01840ccc761000d0376092812d08250186030824301ba099a0abd06b118634a2066c50306d60332030c04d0b1e0182052cc6b2061018600380dd014a09ac133914100c10296003855d014a227206ec23d01b9041e14980fb8b1e0132074c55109e6345c68788b881bb0a4c003855d01ba43e46a8912081bb01342c780a4814f163402640a59946029c6b580c9009a01740de81bb1ad6060c0ae82451b06029476b89690e6e264c2b290c312ae3c0479d90091bfe10aa052c2451b0635ac482804d130a2644476873518b21a5c31f889f12ee233c05240c9830605cc1228d83009a43c451588cf07f9029e651804d075614ec6b5815d019201760de81a51c59013604082a100ba013405381851a6e001c76e80a700ba3c641ca40a780ba1654053804d00ba020415080071dba3fd474a81d502fa26c414f873d0eee268c47a89b9126e26642a0823905823ae42d287b509ba13a44bf88b3135612b413440a78102017402682a101ba05f41188211014e1ddc70085650d3218a402580e91272)) (q (ReplayFast.packedGroup 6 0x27c44f589f282b32c84551826d1c6e2bf46cf807b02b10f5623d870709ce1bfa1e5c37b1c110eee2958eb518a50ede20f8cad1b990cce2ad83328757414c6af43a38a7a3fca1cbc41b1c110e561c58c46871306fc24341078002041a0abc55f0d3e169c0ab4383896611947698f1486ab108c1aa4379a14e12021aac4411b163bba1a9c4e719250d2e2738a508693398c3bf433da0c63bd219bc24b021d0cce1278f82855702fc09090711ac1093612682aa8637153c18d4331a0120cc20d5c12303550cc60d08287156e0372193cebb14d10c961c98cda863f0e6c834431b8a5e3aca189c3130fe20afc43743138586202a182c24b1a6908ee2ac81a104750b4e0b5865106490b364ef8303141d013e2aa804e844f272c1138a408593092c16c8d34855705c43e4427b9aaa049c7fe426b87e631da133c1a11e85091e29a8f24847712dc3c741d38466074a0e8c51506a9070e70a850d1cad067e02c8e6482e73ddc00a413980aa42e2066c3850b320f6c61540b789c20332027c2d91cf1005e11888c4801f038405b805b03e2003c27f800701fa15740048231116623142c682dd0272144443682a700822a9c5df8adb179e085c00b804e827302dc70a80e0822f03b408b40b783a205f4004800f02e60e0c2ae80b7054e14447118bf6816f003c0b9850d01c2001c00781730a220e0c0e182650aca1a5c72b8311027214ac05b83bf033d02de295852d0a4a11d40fd80b70f120f940698854833f157421d83f5033e312a0e8c58d001d070e23684f1027304e4133417381c2001c0e18f7b001205cc73441c3865e0d420b9cfcb02e61c820cfc8a70586091c41c40e988aa3852007c0e101d2003c077c13b10e103a600780ef08aa03a413d81c3000e03840be88551d323f2c0f2872081df03a413d81c30aba038400782ab059200247bd8e99033e163c09d855d054e003c00380e108ae04ac077812d03ed03be16e8bcd1c822474161885a81d3001c2ae80e1001e0aac23b82c900120a9c13d80e921c6113c22981191a0e08cc16681d081d3003c13d83e70aba0aac00482a701d20b4c1ac40e981c2001c2ae800f05560b2413d80e90a120f9c004836b061e111c077823b09ba0c1211dc26b0abe1a5c31f869f0b4e140c11d8882860b22e4177c527077d0b4e68383e306a10b36236800906a205941978e5b1b4212740f28190859300241538477214a114c23b84c1089e046468384e283a3002411981d103a50ace07882ba8557003c1f8827b801209ea007c009001d0a86197801483a308cc0c8819f03a1003e070851d001d0a7e0b8829382fe3992007c00701c2159434f86a10b4e19743f58e6914260dec2228503025e137442a8e5702e628ac007836c81d3386c074428984c202643854281807e31c4438427b8aca1a646f88fc281b7036c438426790aa09dc13340fb954e03ec56d427999423fc211dc4af058608ea13bc0f1022509ce1fe90a484d714ec3fa42679cae13640f28014848f15ec1234265866203da077c33101de1052124c6a10cba1a7c2d386990c5234bc09a423b8e222004420827f106d07de1248b7281c3002407041cb83c6038c0b1c10f0396058a070c00703ee03847868e9b2176038c849913a82c7094c3b240e183ee001c0708e9b0476058a071c1e31ca642140e580591f9640ec071423b9dfa14ec2b0869f0b4e3c3476581e3039608ec62f85050596088c69a82b3057108ee78684dd09ce3f7c89d40e18b1a3c342ca826503ee038474d8eab000e099c1658efd0d56107c11d426783c6072c7be8d350572143c15940e190d2158434b8c5d1d363bf443d800710f2038442d426583ee001c786823f1d35098e19883a119e6049c6aa424983ca038a123c8470ff620cc3b4883a848713747ef41dd9c3207746f3423f866241747b6852b218108f632784ee83ef00240fb4239848a043a0fbc5dd02ce057417d8da708fd07be17d847e82f709440f741678012020c87b8167001217720b3c00902f607dc0b34229884e1efa0fbce9b1e1a0bec81e8e1d1dd6017c74b417b83ee3ab47868e9b02f6430c74b805f1dd608a416c8f8d03aa0bec7828e2f1a8108a67758efd0a6a279a0fbce9b1e1a05ec0fb858f1dd63bf429a8dab0606339c74b421b86060eda030c55509e6068403041f78496421469a903b1ca505ee0fb817b0bb907de00480071e1a3a6c72981e300be088c74b83031bf644ec818903320f63bf426e8da51d9507d622d8f8683e71f94163878683df11d463e413d88e204f20f4c3c30c19072e239864283870e741dd41c18012220a09ec2512279041e08382c31f01041e083878080bf078c02f800d1ade04f42968f071ab504f619a905c8183198c060410f83c61c82070ccaf1c320b2c26e8f7c81830c0c0f940b58432168a041cd891f0a072c0fb81e914f2070c09e80c10aba121c24488d90a5614b423481c103de07d405a83ff07ea0a6430187f9036a020a05ac38507c20c4c05a8d0714ad02d614c80b50c06043c07041c1890e11a446c848905b22dcc02a81c1042107de53c813d03db002433f41c3827a05b40e5413d8b1e3e140fb81cb03da07a40e18a790012086c09e848711b2429c0f78d07143a158434f85a70d3218dc2ae83fb050237bc52b836b0a0620ac27089a6827b07dc0e581ed14f2030409e84870912) (ReplayFast.packedGroup 6 0x1bc5c88077067e2e3c5cb807d078601b409b86310bb20c741c0861f152213fc21680291a0e15c467083ef0b2d01f6037809e80a701bc0298b9080df01f4028ce3d172a2e3c5cb805100de0f4c1de406f9c7a0f6a028c025169e38f45ca807715ea007c5cc843f1c921794036835b171d00965cb802515a601441a7909480a32e545c78b97063a2a4406c805080db2e3c5cb85cf062e04dc5c84051804a341c5694025971e2e5c1f18051004a2e440368317172901b606c84510716386c373402587c62e5c1e98b99004a01bc0368b94804b01445cb80d907c60f6458d83c3171e2bd401280fd020a34145a08b95068a02b2028caf500a201a6082811b1681014654880691bbe009600e83e315ea2e3c0128b97212a0cfc02885b7026d0f8e5cb8af502362d04082801d03fe343c6ef41ff88a203640ff83fc87b72e3c5ca835b862e027e6878b9080fb0d3c038c3db172901b620c8d0f026e17442dc806d02362d3c038806b07ca2a44569838700523382036c2e718fe35f46878db915ba0f941a78b4f15a61144034806d07162a445c581c50f1d00765ca8af5003a007c5c7831d0d262a442dd85cd173601f40df809f04be2dc203ecaf500f601f458d8123168104de57a801f07860f647aa8b1a815b2bd400f8f550ba2046c2dc8e39169d014e8168b9680430cfc57a8321069e0f945c78ad30b7616f403581090b9a174c2f58137071600845a0835b0246343c58d83c31ed100860358af5021204dc1b5801f00fa17ec0108053075a20fc0568b1b01ae1b9a1adc12717222bd400f8b9907c63d541ad4137803e10f409b43e595ea0cfc1a78e3915a50f8e1e2835b82462c6a171cb95171e2e5c1f08b8f087a2e5457a801f1a1e0c3c5c9800d00920d6c1a08c7100822d3c06b80770d2a2c6c5698033116203f409b86910b1e179c2f686230c660b8c1c084c309ca13fc27c8b9c87c30c74548428f973a08645c5422b8a222e6a00fc01f172a0a3c5a780c3172e114471181ff88a216441c5401f851e2d3c57a801f1522031c08e8b1a803f34245c78ad300de030c1a28317063a2e445488b9b037e01040e28b71001a2e2c0ff801f1cb616fc5ce85a1043208aa147c28f07c22c6a1dec31717210a3e5cd83bd1522030c0df8d07038a2dc457a8ad317160424147812917190f860628af487bb042462a8f6887b70c5c5c743d789fe31ca1dec0cb15e90cf622e805b06b20dac19e43a982ba34da1d1c4f517f90d2607a81e306910dbe0c0808281e703cc1d48ffc835f099400041a5835e1cda074c87101d2069428e4367873a0e7c3b2434995863a12198c541083e29ca18dc53f09c23e7a0cacbfb032a2c9a180c5450a7a248a122c2450e410bbe211868882ab0554390427b802a211446d427386923daa137c32109ba355c44041b787de06da135c13f15cd08ee0038f8f1a4d077614d8f2c831b0a941354179831a05e400a40ab80f602aa0e9c2151c5506be3d78131132506ae1df84b7035641fc00341ab847613c425b81ab0dbe08c428b81af053e3d220d7c595070d06ae004846d096e404c278855d0b2a003c0d58ca71a1e0bbc25141aba0262b541538bf70dfa0ff483e84d507a636a20d2c59120dd064e162879a8323356c296905c82df0af446f41598a2a0e2a0a5c2c50fa9024634c86970c8e31740ee408d8a9a15ba027c499062900c60188037153900661b4836717c5000e011855d07fa000c5cb804f0aba0ff40178018809f2fdc1368d07038a06fc56c8bbd16fa08541b7402f823a047c143401995fa2d741368aa3003216bc2e78d01005e2c82011c0030046013c2c6858b07fa3a6c06e838b1a31008e04680910045037668390b8812331dc3028d7315fa0cc43824023811a000c04886050046033618a8be08123164418d8899077a2bf40488d07038a06fc85c8f5904221bda048c3bd15fa0f5c048900901ba0a1a048cafd07ae04fc1ea87170e1e2fe4066827b09e902361fe800306363f52001c0030aba0ff45fb81b5035e052c2ae83fd17ee06bc0da813f16ba2ef45518afd02b200be091868b168d000e001858d00060234118802f0b220ff41188bbd0c0a35cc57e826f0e0902367a08002804735cc57e80950eba0c2c3ad4003834209cc0c8858b011a000c01183850601000e01181a104e606d40d7800301220fdc0a5c26f1779024680480910ace35ca048c38508760f7451b8aff081205ba001c1a9035e06d40d0813f070a000c1fb870f0349000e18a813f012206ac0014091870a0242011c023011b06b4017c1a7207d008e0d08273004622641fb819d052606840ce827311320fdc7ea808d18a5008e0d781a91e9204fc0da81f10342064c01783f7148a2d7457e870f16fa2a8c5de879d0dfe11ec0118073007a116c2da83a2805f06a40da819d033e00ba048c43b027e052c57c90051cb2229c3ab9007012106460d082730322074c44c83f704e6153c1c283bf0a5e4224872419183a6064468383da83a706d40d783e107ee2ef40e9826fa01205620e9c13f0e1e2bf413786f6832306740e9819107b70e2c1ac4003870a2be41368ad707b62a845dd8b7b163e01ec00143e1834213042a781a9036a06741df852f18a642247869143070a05921eec43b070a0f6c3ab8bee805f00bc732436f86de38aa1ebc43b17ea1d5c45380990eb2))) (q (q (ReplayFast.packedGroup 6 0x10c033434d80863e6a116c0430459028e02180a2868f010c2cd4339808617220cdc04303350c4e0218cea805300a44d242c786f6224a139d0a9136d090e0048fc28427164c4c141e18b16263a07cc09904c102161e8808481ab160c26b40498a920024189858704e5011e02180d4808b0af40e0404383c239f41a6833901f21bc40218049008e0d6c34c86970cea317402286f51ab21bbc16383050596317c7578242808b0d6c34c86750c8e0ce407c86f1008601140248009068e092c1648f8d21aa1bbc11d81df0dc234b43758d1b0dd21b641dd82128673078473e82570086001c19c8b2f0dd10ce602186cd0a76001c022804901c2158434c8647068e0d243708d1b081e1b641c98e1b0db903e62ca8043067203e41d486e9030604cc3608009066e0d1a07cc6ef06b61a6433a8d2d01f10ce61b186ef06ca03e63748043067203e435e43659ba235ec69643638dca0ce435e804306c61ba40c181330d82002436482bd0da2092c2c683491a6a1bd437082cb15e10d8e0f08b2f1cf90d6e2b2804286ab106c62783930a860c2c429404383c20b1402186bc869b1af419cc2c503c1090e12186ea80871bcc2c980430d82002416186c880870b1c8658043069a0d5419c81e301da2b2a1aac04301da133a1a6c0431aca0b1a1a3ce7f0d91010e2c5804283b7078c16d82b88087164402d80430dca1bc402d81db058f1b4415e81e180121b220edc34903b61b52021c04900861b940f086270de2349436a41e18dc2191402280491a9a1bd20edc6ef0dea012402180470ca634920c1c0e1000e003c04b8191058e076c0c1853b01c20bec1b985610d321a84314865d069a3894025812f0231076e099800f101e038404b800f000e064600a83be82733db40928190802b0e7c1cd839d03c204e400a4097801e001c04b81db129a239417d853b06e637ec2b189690d321a7c3148109068e431c4b641db801e076c6ae4097801e025c6ae8964847b0d244a88c9f047a313a1a7c92906870af4184c00910ed0b1e00487ea847b0394190819083fb002446441e98692254420f804f0a5a102a0e2ccb30d4219742118f710d2e18fc7d086ab044214d41e381c513da184c1848364826700240f4813303e23c820f4c1e9057e0b0c004886a83d307a470d8009026607a46b782c3114e1aac16581fd1b8e0ada0fec1e9058621ec6b780e510ee327c43c41e9826607c40048f21192e3f0a099c2c3068607a42b286a10cba1a7c2d380090ae20b1c0f8867f0d921b1c261834f10e616340e09083026a3a04384904b0432400c09981fd0b923b5c11e434f801207c473485650d42197434f85a7001e15542c682d91f1a3e440e081e501e20d141b58056868b140c6c3844080af0d441ac805705410d0e00481f11e1907a600481e88683118434e816a867b232c455889b01be2242196ccfb04210b9664d80e121ed0786009847503c20b92187c0151f9640aa0a7c14f00290c0656b828e85cb0cd426d42e390ba21ea0f4c2c310f5054632a81e91449053e0a8814f1e0e32220f9c1f305861de2155ca79037a1ab2039c0f500e50a9e6e888808047157444c829b097a008a14bc009054d0a3e004879684570414757418b83160a5a0ffc30b186907d61bd8354836f0a740db41c58a7239da0b8c11f055504f60b8813c835f12f435641578a6e055a09bc46116dd04262d3862d0cce37cc17d845903cd02f632380bc820b116c27386af0d621acc33186650b4e29a471483170a0503de2c583a281ab29a433186830cc231742738eaf212e3bbc7f78504816b139c6d240ad80120b1438a409f89ce07d432885028123122424084690a4101f6004807d0b2a06bc786407d81ee08c403e832d0eca0844105805903be005203ec07d04a607ea03ec0f7047e00247b0407397520aea038c4e1067901be04283be80db0fa4046406b9a0e0442034c0e906dd014e16b8b5a80a3316c34c86371d7d013e1c880908053109c4c240258a6e0354249402180aa083200fc5370601007600e8a91005200945a780211726012457a801f171e013c1e1805317320d8c18e8b9b172e2e541ec845116360e2c03d806b0a2633640398b8a809f013c5ca8029061e0ba418a8025169e2e6c5cb845107160efc036404f971e0f8400ecb97009e00945a78af501b2341c56980690039013e0128b4f172e114406c838b0dce386c0ff4029804a2d3c08e8b91004a2d3c58d804f005200845c98b9100a2174431182e500a62e642038b41004a046c5a74053804a04845a7405196362bd400f8f54809f0f140908b98805300845c98b8f06862b4c6ef8025169e00a46388b96804b2e3c029805115a600945ca843f00ee00845c9836300920d0418e8a911a0e0c5c5cb8b9b1722035c0e281bf16362e2c01980b5173a013c09b83ef0bb218cc1eb905680a72e5c227805280db12d41fa406b8a26142c1474025972e2e640128b9100e22e64223805384560e2a028caf502120072012c02507a60b8c1e9830f05d20084028858b197210ea028c3d3061e0ba41df83f4804b0f4c223838b061e33f42c883f48043014c0288ad3004a2d3c57a8109003a2e5c71e80211bbd014e0128b4f00a22b4c57a8109003a01ac5cb801f1a1e0f0c1ec8137163617441ee85b9087a0f941c3405180a20d3c5ca8025169e014c5cc843f06ba) (ReplayFast.packedGroup 6 0x37e4aa89770836436462740958aaa0124003822b012e154c29980950ac61a6435086470cba037c784814b076a25da0a5c5550092025c4c240df8a4a121c2aa8049000e1ab42a885530a9214941fa831501ab06bc0de810a812b01242aa80d50012149404a40d5812e264204acea90fd5012604a80d50a9214940248ea91345035606a80df044a15242a889ab0aa614cc0fd838f12fd03560a5809501aa08ac2a485511356154c4b281ff13d1052e2a4858d1369037e04a82250a9215540c9858702dd03562a48551135615542a980d51212243c481858d01be248206ac14b044a08dc04a85490aa226ac0f38227009208042c381eb01aa0b1466182410fb508061c782bd04022522113c54912dd07ae292852903d507fe1698a0683cf02542928ea90091052e11280950a92154c16287cf0b0e251a04ac5490aa614942b889ef012a052c63a89e9142a271c17c88250762287c31d858d0c5a169c0f38a20829702542a485530aa226ac2c683f5062a0e1411381fe81ab116c2308a4e812b02542a48553044a15444d585550a66052c2c680d4829727bc0a58a19122a28f418582370675052e4f7814b121e287c11b834082970dec1698a07072e28ca06aca5b148224845108a3508c208dc34740958a9215444d58553012a0fd418a858d144228d4520830b0a4a106c1aa832101aa30e204ac5490aa615440a5896509fe0fd404a831506f60e2c61a414b8296154c2a4897e83f708dc22d8e8d19d218d412f83b2829707ec2a485511356089452f8239147603a40a542398a9215444d58a5f04722cbc51742398a9215444d5841b0795080622d82370a46080431e825f1b1d08ae29285271c2e160c6aa42258012152444241fb8a92002479f41eb9a6a161469c41dd9cd6327c44f86a7203d06be1c486ac83171e443564185944e02f44b2416983f63d820b0c69718ba1a6433a913b1dfa20a47754129804a25a4121905b020b098c4b68105129a0cc405a896f0aca1a7c2d386990cea090c012896912ce05a40b08965210613740048875057a249c0948fdf12e225ac7c690d503aa124468e4169820a02d44b785650d32198c12187a502ce05741608dd1124e3a5c11c896a82c3002443a826312da0cc405a896f0aca1a7c2d3826d0dae0af4464858f12e204a46d2850318be392c10b8079045504a6121802512d2098c4b684dd09c20e8a082c009048604144b3802502c1041643a82bd124e3a5c131896d016a25bc2b2869f0b4e1a643318243004a25a470a818906d605742818dd1075102d601289690662002414d81a1119207740948f44804b090c131896d004a139c4b8800910ea137c4b58353066100960c2802512ce0cc405a896f020a062c4644105830a02d44b78263020a122c19881af09ea05a414d81eb175506be05a896f004a06bc4b34185848604144b88263004a259c4b681851b6a1abc35986750b4e2cbc4b58505044600944b3826312da38cc0ea8f0a830b0cc412582cb1a6a0ad44b581d508c2132c33a8683044a085c0c2422584c614144b64185866209b4154826312da04144b8824b059634d44b58461056a075426586710d663bbc168861d0cea1a0c36b906b00f20d7419c40b5820a25c4198826d04c625b436b856518be1a7c16585a703fa0aa412580b5102234d415a818512d502d63c580b51f5a085c112822b86ba0d6c16841058b1625bc131896d0aca1a7c2d3850304c625b42c7837b12c90096198826d04c625b422d800910ea08ac4b785651dae0b0c34f85a7020a0094282850300f2074c10a85f6820b04144b8800910ea098c4b683310586204426f896b06a70b2445e422b878e0416131896d09ce116c36b8009020a08ac43a8eef05960d4c2c9896f0aca009405a82c30d3e08742d3834d1f590d4e198800912ca107c74b88c916b6258a198c10912de164c131896d021225bc47283bb12d215144b2837b03fa0cc44b083bd08320d4c1e3433184c625b44b2837b0662259c084896f077625a404f83c6877b0734131896d12ca0dec084896f077625a46d48963077a0f1e2c58970877b107c80a4331848604244b788e5077625a42a2826312da0ef44b88b2f0b2625ac4b282d306f60d4c4b08331083215346fa8962877b30cc084c0070486042459789668213098c084896c8777098c4b683bb12ce0ef44b7810991ca14ec007894d0ac21a7c0848006877b162c004826312da164c4b2837b0776259c47289710a820ef44b5826312da21d41618811057a249c74b8fdf0692137478d8962877b23942a0826312da0dec22e8dc309c20cc477a84190846258c190859d12c10eee0048620875313741d1cfdf12d5098e2c6824304c605741d4818112cd098e2ca896512e20eec2118961083e258c20c859112de0e8c13180070ab637d2131c2630f96059a1ddc591001221d44b783a312e21aac72582cb09ba41dc7be88bc87530ea42c8896e87530e8c76b8968874700242c68875074625ac464907b1e5d0e8e7e184c312e2416c4b3845d0b2225bc1d1800702ba12dc0d0823120810e8e750896e82d305a44b5405380a63c321c3c9a51d6e267a1c0c1a1024640d21b7c165089e042a1b2d05b0cfd041e083880c86c70be4043431b96b639a2137c4271f660c6c1378c4c86b7187419c4147868e391a021c043028d04d6021813480cf)) (q (ReplayFast.packedGroup 6 0x1bc4c1837b0b16263c0fa89730a9a3e2c2b4839480df164c002406d8092002482d8d5280930124002806d13160dec1094049809201b44c54049930a04144b980050b16263c0248f97016a12541094049813e261c002858b027a02d402488e912e61cc4054898f000a01bc25c8593130610ec7dc8b3c820b26140028105016a04f600282ff013e261c25c8bdb0ad630ba082ccb10009027e002858b131e027c082815f12e5012609e8973000a16444c58049130e164c4c181f503c104f60028591131601244c3859313060dec09e8899097a2614082815f996202d209ec005053616444c5859313060dec0248987001221e41f783e90e6202d404c8105130a12f45804105800a078417f9096809300140248e311309012600282a3000a084c0028477001210f41bd810512e6079405a818d0091041621e8477001221e4002829b1f2a1cc402480b505fe026457b409b89c23fda036c5910009012625c829b00da000a002c049131e16340024049800a07742b8804901662612024c98d01360124002409b820a0b0c04d41058012095400288151caa0412099c05b049607446f1832d01da0b5c8284105849626342b2869718ba1a6433a81331052261c4c28133131a159434c86750cc600140ee81ab02be04142d989508267077409e898d0ae200142ca80b3102a04cc4c2417780b621b41e085951c4504f609e898d000a386c4c489730b2a260c6c68177059621e41828616827b04f44c68565000a07740fd8595130a262449581291306441486181e883f70af404d413d931a01a40ee4005931a077409e8069027a263400285650d3219d433181dd130a2624201815f12a106660d08559052104f6793809a800b262c0fd898d027a07f40ff8cb30d32026c16188150402003c4a880050182317c26686ab020a13744c38e1b1fbe0af46b4400591d2263416581990009080604d82c3102a0cdc30b41ff801221e40ee898f058620540be861683fb07ec4c2413d82ba07f44c681fb0136261476b82c3130e185c40a813d052507f64c6802d131e14d40fd8009130a21e40948dad05860c0c40a8617039625420fdc009131a07740348d5283d732cc34b8c5d0d3e169c29a8d7f112e3cac44482cf0699079e12582d71f31079624a81e083bb002417a409783ca0944783809683b709b4070800921ed066600381e30572038c0768166801701c4005419792ca1bec43d416f82de13a426f8a52830b291c3178a4882df0d2c526410d8cee03561c88834814b0b1c43d405789c219dc358810c809316540c1402d8b1a00b40048ecb00ae0124016808780123bac74d823b2275015e2ae802d010e015a04ac1bb038e120a043c02d00122cbc786406388ce035453c40498092021c232809509e6018c6ab878305ce343c05281e5014e037e0c38486814b021c04a80df0966029206fd05b010d0256043858f00120d92043c02d001243dc01680091aa23a5a02bc00905ca021c786402d81be001c2c6855d005a025423384831b12015a04bc2511829015e80d8198805b025c06f8007032e163c2c6816f191200b4008838b00ad00b60b78197191200b416d8b72812f037c0b78185012e065c04a81871fb1025e06f858f012e05bc0c28009010636520cbc0ed02dd025606f858f012e05bc04a8185800e05f607681da82df05f4034858f01be025c084c009211d037e2c68fbf01be163c00482e3119a39a206fc009021207f4004858f02de0b8c06f90c3211e1594350865d0d3e169c00490fd2096420c09784dd1fc636c4103811882df002404181928297002408440df81be01a40b740df82de1594350865d0d3e169c34c86470b1e0124004858d01be3e3416c8f9121aa07540728185029627444c8834506ee25520a5c58f0252052c2b286990cea191c004887b1102430c4468f4f1b5e137420c82f71115052e2b286990c6e03040a589591b9a097c63341858012163c0b7858d01be435416c85650d42197434f85a70d3206140cb896d0c6e198c7a38df91461065e0248df1032e25920c2c0090b1e05bc2c680df21aa0b642b286a10cba1a7c2d38699009206144d0819786f60d1206fc0df21f9064e84788c9218604220b7c58f03d9052e6f8898481bf159434f85a71192423c86180df02ba0624084c27510e5037e2b286990cc60a9c6e88cf48137002443c409580123652043c2c91d3501262c780490aaa04242aa8049012e15442a98009012a052c27f808701360cf4463409b8092155404b8087132201242aa8097012a021c29985630d32191c31b85530136037c726409b8092155404b8087058a0af42a9809b142225142c387cc813701242aa8097010e14cc2b18699012a065c4aa4087801214cc024814b0ac602542aa808710f6001c1b18872810f025402485330296158c34b860f0d32191c31b8555000e154c04383b31dbe026c0b782bd0586096c0ee819320020924597881683bb254c3d18925047a203a0c9c6cb049223aa0b7c975129e1b6c1244087810605741c78261075e25d4043894e8297154c0b7814b071e16344be416f8b1a07020a5c0490aaa025c04a814b0aaa154c1bf86370766026c2c6898b0f660af42c38934829715542a985330296163404181c102ba158c13082c50d2e18fc15e899712fa0774479414b8722154c29985630d3218dc32383b11322) (ReplayFast.packedGroup 6 0x14ac107805518a60674040401580a6018402b852f03aa0d9c13480e1008a038c2b2806100ae0e6c0028053001e005434c86750d2e0e64297838d01d6117422d8881057a33d402680970ffa0b644d940eb9b92220412c804d0a72182a070c5650d32198c0f78044812f269c0cc893280af0efc0304045812e003c03080531c36011407080070aca092c34c869f0d36198c32380eb1ba2015c0ae816712be3e4486a80e5000a40bc26e8d9d083232a44a740eb801e2564070c47701d600ea022c061001e014c079804501de03840b385651c36057434c86631ba2256c2ca895f129e25644a990fb060903be007895b00c2386c02280f3001e16540d5818312a601344af895704963e8407784e901fd01160798061001e011470d80fb0356257c4a7895719661a5c62e859512a6108c2ba8d6f01ff254c0e2800481f7003c4ad4045801e03ec022893c81f70384007806101e61594350865d1c36257c49287a3129e0af443982950b2a1cac7c4895281e7003c2c6895a81df0e6c82f40e388ee00ea04bc00f0295015e29a80568117085c1a64087920a0012007c00f00c3159434c8df1025101660458f48801f014c0438061001e025c029808700c2038c6778d6f077e3f141cf8059029d038e02980870422082c02c81df1cc9025e1258097040a1c8204bc35706b23bdc227815881170f0470a844f0a2a1472043c0870aca1a6433a866300a6025c071845d1ba205740458e9081c7018467a8086812f0b14043406180c2014c0bf800f049a057404b90cb0aca1a6404387c705fe39943d0409781d6003a030c05301c6018404b819f2109018604382571d36014c079808704ae016c842806121f9038e02980ef010e095c0718e9a81df014c079802d0aba03bc2cb40f3810e095c02982311e92442474d40db9d36092c11f8160816f00b44694087801e159434c86630012036c153815d0cea2204029845d011602dc00280871d36092c77e81610e9615640d081c1052216541658af110f5021e2b286990cc60024153815d0cea2204029845d01163a6c125858d1f220b640e08381010d02de05b8d6f005902de2b286990012036c440869f0b4e03cc03e81c1016e221a079c0090aca1a6433180db054e057433a888100a611740458e9a81b7002406d800f1d3603ae19b805281b7014c2b286990aba01840e0817701b603cc00280bd04c5036e1188f4903861d92030c05300b6003c12685650d3e169c19f81f108ee157427f80eb005a386c2c7806107820ff426080db0502030c07d40eb89fe014c2ae859700b606241ab813b02fe0a84075811480a7002423b803b0aca1a6431b8e6901fe3f0c0298f47000903fe07f8e1b021d03fe0048f0d1cd2112c002858f01fd043e0c180091e1a39a41e6810f063e0012087c0090fd6060c73480ff1f26327a07fcf211966043c734847719ce03fa087ce6903061fac2b2824b083e0dc419440ff879a1ff4125803a8137383c002406d934209f44b6404d80da164407f810f12f601b40af804d12ee11744be813d0136253a0afc58b1301043e4be815f027a253c036859312ea0ddc1a1892903c60d240be83371302239c0878fb90a8214b426c84dd192501360af8b2f01fe0d3c09e894f12fa058c4ba837712f601b4718897908c205ac26f804d0d063bd400286750642132c0ea807282c7164c036413d827a057e40982c3061104f609e897701d203fa09ec13d130201b40048877057a0b0c162892910261e9c2c8897d029a01c44bd414d80b6078c0b19084827b162c036c97f029a25dc09e8129005a091c1a785650d323d4c4a78637116a3d1c036897a827b053409e8976829b03fc0048877058601a4409413d8aba0c244bf80ff027a25ec2b2845d0d32198c33a82c31bee3744409815d01160bec4a7413d92fe0b0c40980f7066e43fa07fc7a700120b1443b4011815200ec0c08010813f026480582608023029c07b802d0aca1a6431b803b015205740048129013e03fc1618f0d1cd2001c233818702ea28ac008818f000a103443982a1020b15dc84c40ff85121f82052c1810151022605282c5011203fc3e940f78152202401d40a9800e29e401d40a7800e00ec25d86ad007501be1bd84671966323c415869f0fea106420f84230b4e0014281827909ba07cc79980a71edd014640987f70ffa109c6608804807701bc070803b030601441cd843080a301bc09482ff030600ec2c7809f01c215740078d4912be02a407b8051129d03de2c783ed10a20b740eb8c028153163c14b8bd707f6214416e81d71795027e29a853b11ed00ee0378005007600b40948f470c7a1a846598c5911ed00ee037818307e20024037800501c2001c00781910306339c7b9855f0d2e18fc04f83610306339c1e6803b04fe3c8204fc58f030501be037809f1c3625da04fc8ed0a76027c4c885630d2e18fc34c864700de001c05480b59ade0012054c41b0726313c65b86130642267480989a0813f00246ca806f11da076c2ae80071c360fc42ca89770b1e402414b8735134a19a40549061089e2c7c49781cb0d8901be004855d005a001c4b382e51b2a423c1a4806f000a1a6405e8637081a2552037ccb30ee101b61328004809305340d14005800a01242c8898b00da261c037858b0ad6159c4c784e70d5a03da037c005009216444c5806d130e)))) (q (q (q (ReplayFast.packedGroup 6 0x370200dc45d001e020400d40698012047c02b81251a210186030800500120282030c59503c601a4052800900ae10042b8807d00c10296158811f014901a608f82b100d20296688809e80d3002403480a183c60ac4096913280d3002402b81e3001216542c6807d00d1020e0048082813f002402b409d80ae01f670d809d010601f421d8f611db5027670d8e55000e0114028804d012f00f417d88490169023e73d8004800f001c4d1408b800e0542043c0071355020e003878c8103001c1664079800e25ba02ec00700b901be00385e080db001c52a4069800e2b8a032c00703f1018e0038da280c3001c3af4059800e3cfa02bc0071935014e0038a1880a3001c4cc404f800e26d2022c00712b9010e0038884807b001c4d84015800e23d2008c0071371003e4ef80078022001c1d68009001e43dc786818120b639545978083227601b40ab8eea8023001c004800f002200546ca829f00b100ee6508004805305bc0c240158206001a008c00701ee002400880290aaa00540348f8508ce037c0ba8c53007500a60038e1b0022001c07b8029002a119c1c18315055606bc1b74015802a02f2014c01502da02f200ac011000e03dc19b8015073e0e7404b85211f0900561df8006802300540038011073603dc004800f20d2423a00ac011000e00240348dc7168639a2008c00701ee002400880691f0a05d40c38c53002a00a401dce69005b092c2984029802201a400380f70aca1a5c62e86990cea002429485550ab23dbc7348f211052279200ace35000d0046002800f000e03dc2b28009211e386c12589770ffa00440728f911349004600380f70aca1a640078009211e092c70d89770ffa0e4c3238c9f081e26442c789d506462942003c007002a01a40e68015000e00a40c085650d3218dc0418069014a416c008802d001202646e680db000900a600a80070aca1a5c62e869f0b4e01a401481f1002200b401d82c503b21adc0218015000e01a40148011058a2cbc380403b800e00540348e5500521c0c00840078052003c39a803d0012003c87b80110a6a0114662800500760054016800f0b2a02f41a480f5000e380c165838713410116007896680770024007803d007643da01ec02d001e269201dc015001e004429a803b017a0d240028cc512cd00ee6598699001200ec0c98007196601141258057010d00ee00a8011005a02dc1188de31e92057404f8cdf00a62592014c015005a157401480a51caa00ec2cb80bb1d5100ee014801500d204a401681d9009a3af401680150052416c50e8181062a159434c86370252004405282990aba0e3c6458ea911b212247a884590a4a014434683f5089e09745bd831716f100a6004800f21ee00a400882bd002a003c4978337007500a600882bd005a0024007892f134a267c003824b0a6a32cc14c86990d2e19d462e8829133a068479689e3059625dc3558d7f083200a474389a0802b018c01e826d002208dc29d8015005a002416182bd0ac61a5c3079001009e041c04081eb014e1df2027c03d0a76004411b85630d2e183c800826d0152057407c8015009e0b0c16280090fd6203c05382491425013e01e853b0ac600441368015012e00b474184670d2e3174054818702ea00241d58005009e1faa01ec03d002a07b2028c299021600fc0da8172807b025c53c801100a2018c0308535012e00540ae8261013a023c2b28699013e119c34b855d0d5a06bc0c581bd0352007401e8bd707fe0fd44f187c0807b00d41d782f302920d1c0a385b100ca085401e8a9480c73cbc0084051812e02a40c38175002a00b400880090aba014416187f510061fec000906f00de2002028c15b0021005604b8595001239a478680110586005423380df00c204a40168cb30d2e31740318fcb03ee0b2c62f902109ba176c7dd87ed15a20144002406388ce063c0028063101e0cbc082401580c214d42ca8011001232cc34f86970b4e31741618a131e521afc00a4061805a3a0c008c0110012003c87b801100123a6c03c81810aca1a5c62e86990cea029482d8061001229e41258881105221fa03cc0110141018e17c85a880c300b40ec8011805a0044059800900d23c82008c009016601a47e180b300d200b403080e101c6001407580ef00f2119c06f857711b21ab453c90991afa018c0d481bd05420fb4199801080f300240e088811966138444b8ec30d3e317c10b84290b4e3cac3f086c700f2001c15f808a81df00240028cb30d3221cc31b840c81d7038c00280b300c207040048cb30d321a5c43b864718ba09ba071c0b3001201840e080e308321e2c7618881001202cc03484670aee3dba071c0090382038c4408cb30d2e317429a80690012130c6bf82cb0636001a070c0b3001201840e0887b0f860014070841901c63bc444040e388ce037c46c827881c300240e0887b0a6a184a05ec00f021102ce004800f10f90186004802d001e018443e40978012003c6ca408b867209b468a408191021dec1618001100d01862ae80b280af1a6c007841f0ffa3cc420580571c36270c1918a1a80af27d419189ba80a7003c03e8007000a159412581330d321a6c1908169017a3cc474489fa808b003c4c840159f7a35fc44b808b1e55003e00780450aca1a64331801502ce05740f7401581c2057402b805300c20054293852f01c6) (ReplayFast.packedGroup 6 0x2c84720821d00fe0d7c073831305520df40a0401f80e6011401e8009062a02041e0801509f6048408f811d004600440d18e4117ea42d400f4081808a01e600a838a80c7011400a838b00f201cc18a8a2c802f010c83280628023295c51681bf11b2071c0da801702f60b74040801117ad005e52b8a2d038e06d400b84f5045d02066068c17062e300a008cdb305fe3802003c011000d008e011800680fb06dc0034079811a001a039cc77000d01be749800680db0fbc003406b8ad2001a034c54f000d01962a6800680c715bc00340618ad6001a02ec3f3000d01661528006800b002402e80630252019402c86570c6e001c02a800510fa01e438a856b00aa2cdc585867d018e02545604005800e312417f83b1077239341c682a50e2a024c3c2805f0009016600380650a9a0184004805d00c631242228441025e106420f805901360f7c1f7806c80cb001c030800900c604a47d1885b009a108c177838f0882137432b86590c6e19041d88fcd07920c1c138866f091a21fc25882ff10f9018e003805d00e600240308055160e2cac031803300f610f402a80c3018e03145578b65037606c409f8c0117062e8407e81210236050c0518c191692177c20f900e80bb0474003807d00e60024030805500ba02040948c4901360e4403280c3024601a4413812b06422dac62280cb0ada01ac03740818256306202ec0550832107c04d8c4900ba2d9a03ec00700c210f402a80d1054a01b6004887500c201b438a407380e601e600382a500a901ce0048f3910ea018421e8715027e01b63c2813101262bb2002cd1f00090196032800680d30edc094406580aa018e152871480c3002400a887a80bb001c14d82a5024604ac039405b85fe0c9a02ac00717da159c5f8405380520bfc17840518ace001a027c0070b2609aa025c29b000d009623d8024808b16440034043897a001a01ec58b000d00ee5ee8bf3062e2f9a012c13f0e362b9a00fc9791226108c48f401b8972001a00bc4bf000d00562c980078036001c0414011853a2a9c2c8829d0b260e2c17e8bf0801f1a0c340867518ba0092003c09f000e3efc0074007801e005c003805b0afe005407882b1055e004200acec5000f003c00b8581001e163c007801f0012010c2c68055002a001c02f800500760174787830e800f001c0228323009e01440948391060619e4315865f0c72399c12f821a802b0154003801f0012010c70d808f002a014420d804c802f005c007858f0b1a147200bc01f001e00240218055000e012c01e801700a6017c15b852f00c20012029c58d00a616242a88085010d014e0038419002b117400a8045009a08dc19185470649005e2c68e1b0b1e0bdc20c8017008a04a4181808a807b00f40ea8055000e007c22e800f0012010c265867b0c9a018c17b841900a6005a031c055000e007c22e803d03aa132c33b84c3001e00240218015008a013432d858f071e014404b812880a7005402284c91b9e0272025c055000e007c22e803d03aa137426586750d06003c2c6858f00a2013c8418044807b03b415c401f801e05f401e400f81da003a008d0c501921d92007c7e700fa0154003804b007a007c02f80110b2e003c15c8e03056e075429785290a5a018c00283211e2610647af8d1d010e19c400a8f5d0d6615046b1404b803e017c0f182b9001e165a00fc01f00a6012c0f182b9001e013a025c07d003e004402a8007007a01940078e6f00960294737804305720754701845d1a3a0054086812880cb013c029c4ff0b2d007e2cb80e500fa0114007801100aa001c028801f007a117402986490c9619c46e481d51a620ad4021804b049601e406a8014803f107c007907b1eda3df418280870642137400f8ee51a99014e1918d4d1d8e3f5c0298e1b12c900860f180650a061c2426e82230042433a02ac081086a416c03480811caa2cbc01e80e9010e01b40228461002208a402a804d19ce04a2034c0811caa017c034844d0b2d02067df8b2f0012395401e804301420202052c3230089028607480450b1e416c0438461009e014400a84df104a132404ec1291c360132045c323009e01e4666864b00a218b433c408180c201a602f80690076001429582ed0101021626f804e810305e4243406980be01a203ec05b022d01ce042800480df2b1c28d8a7e800b104c0024069882a0012031c4170009018621b800480bf03d4002405d874e001202cc3a10009015e0a9815480ab118429e813706460e4433b8dc51df2333a025c58d0b2a01f2012d0191b2e35fa00dc00900b1005e2198004801f163400780170b2a002404e401780c2003c00d8017004a0d2409c8f7506690096695805e803744141228056801f0184788858d001201a403085950596003c1d2801115aa021c003845b02ba14f40228025060611f402b8661069231740318578801f0574004806900c2047c165803d1caa001c02b801b010e003c07280f500aa0012007c03d001e004402e8cce801f11740398321022a333c025800f010237b200dc00900ae018400d812d1d09006e034815d007a395400380050036039402ac079008a0e440d9401b8012015c030811f0576006c02a811080cb094c159401b800a00f472a800708ba16540ae806900c20b2c11a824b1f9608c4106804b00360194186866a80cb001403780650116)) (q (ReplayFast.packedGroup 5 0x30c5388a9b00a6130c18a8017153600cc1b4826d02ca2a741c282e1078a0cfc05785d10ba6188c2e2832b14c21e5454f40018092005c0348045002200a402e80c301ae03640268001007e007c1258e5321120a2c14680530032004c09281b5164a2d845df8b4517b20f1403a8dba803f07c4014801101ae011402b8315006a06d400f8037045a2efa01bc033006e2c7201ac017003a3ea401a84d71af201541168bb7062e2ee202bc01700d23a5414682ad050d00fe026820b000300a400880d70b96015c014801101b200fc0048e6904ee000202bc01700ae079c6354057802e01a47d48ab7005a4032026c029009a0844008803f01ae005c034805718d604047bb827a80af005c0348ee8809b00a400880d9023200241048f0c805f04fc00486ff005d00a6008802902060fda023cb5916be0f145884029802e0024001402380a2004200bc0171f5e005c023804300460f0c1bc4023802a00a402a801700ae01340d38043007a011400a84fb1fd6008a026c01700ae0604021804500bd011e02b801700860134008806d008a060402d804680bf08cc303405b9f5e005a02bc0170093010c2444047809208cc3ff402f834a2b9a014c0450715009600880091c3601b40124017802e011400a800900523b2c509851d070a256c1b980548053011400a801706f6007e1c58054802f00f40228015001221ec4cd8eab057a26443f58997125a005c1c2895306ea015200bc99700e205344ca40118022020402a401397ce014c5e94011802e01cc022803d0012004c00f8e1b002a008c008899b10f625944cb86e3132223ac17f82c3008d004601e804506f626dc00f837b06e600f402280730026005401480231c36004400b80090a7a256c47989a1110604a4139823708b60b0c17f82c51bae207c3d9839100be3442014c01500e60114011801f00ca004c00b8073008a00f402b8bcd05ba13ec0178d7d06220bac174904f00522fe2017c03d008a01cc00984fb005e42d202bc01f007a386c00a805700260dac0398045179a00bc27d90b51afa0d444de8bd680af0dec4cd805b12c900be16e80570345008e4d4837b1325007e039801e802701cc009801f97ae0c5c0664013802201f4022801506d600240098d0721b60d640444011808a01e400880c300c601cc02a8013019e06fc0da801d16fa2c840a1801f062a0f0c2ea811f1799007e0398045007a13ec117400186da0002008c063008a00541c58055002200bc0da801395460c745eb4011808a007c00a838b00aa04fc01e807309f6386c1e1801103464024011401180260c440084023823e04fc07e811b003a00f45e68b4717f2) (ReplayFast.packedGroup 4 0xdec6ee802785fe04a200ec1ad002200040368d070012084485c8f0c801b00341758310801b00640068a8d002200041e7801700de35f41ec804500320f0c136831105be003454d8a7114c6009c019807b016217441a38143028a007454990991d2900360088001062200340368040803f02640944019808a005c03480190022000400f831119f2092c03683d90072340c180401f8022015418e801e8033004400c8319003f01445ed4019802201445f2401382e2005a000c017002200a400080390059000600080290022366c02284fb002e01141c580550186048409680b9024e3f7401b8013035a06d401d8067177d004e00b826d15522a0454c8a7114fa0d7c03b82210c110006000804509f5000600b8045002200a413680010026035c0df81a701b2007418a838b1fd601544bc8195008e006410f80770335004e00080170052001c5528aa9008606e454a80130172005a000c017002200a4000801f005b0144003401f802e01a400880290012035c06c81ad1f522adc143802d024a044c74d4001802e004401480c304da00045548bc116fe035c5938b030156175c66881d3003a06d45fe400180920044014801700d209b40008aa503922a541b482190026034c14182851502422454c807500620ce430e82d480270114008802900ba))) (q (q (ReplayFast.packedGroup 3 0x1ac000400d80c20002003c0590001000e0258001807a005400b8001001a001c0068001008a005c0d0801b209a073c00182671e8a093c58a8e75040608cc35282e70ec9000e0008017001202fc7d78002800f006c003400d8002004400680dd01ae036400b81a1022604947ee400d808a0e2c022800d00123b2a006c05500120dec756400180220004036800d00560064009400d80320034009c023154d0036008800100da341c00b801d0666003404890b9004900360008043001a0094008806d1a0e004c08c4025802200040368e1b005e00940278af7004e1e72012c001008a0094008806d1c36002438b819707aa) (ReplayFast.packedGroup 2 0x4c002803d0e7e05340058738802700240018005001a03f438a87350e560054399801302521ae406086570d0604d200bc3771fa2008439c400d80061cea002c0030df202b4001c0090026000c00f800c8007220c009801510f600f4001837b110e0e2c002400d801a2c32009c00d0781004600187228003)) (q (ReplayFast.packedGroup 1 0xa3c00685411d3a2cbc16284590a5a1ce437c800f002a03a439980170e55003600180108017000c0048360800b000c004836100060a3c00680030e6a) (ReplayFast.packedGroup 0 0x228001000e001401e800300121c5439f873b0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26811 : (runProg 6 (evenMask 217) (s26811,get4 s26811 0) p26811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h74 h79 h84 h96 h98 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u94 := (R u30 Z1500 30)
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
  have good : Claims4 f s26811 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5219,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u30 Z1090 30),Z5781,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2295,(R Z7771 u98 98),Z2295,Z2295⟩,Z3519⟩,⟨⟨(R u1 Z404 1),(R (R Z5348 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,(R Z6783 u28 28),Z1373,Z1373⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3826⟩,⟨⟨Z654,Z5461,Z654,Z654⟩,⟨(R u36 Z1728 36),(R (R (R Z7135 u28 28) u52 52) u74 74),(R u36 Z1728 36),(R u36 Z1728 36)⟩,Z2888,Z4747⟩,⟨⟨(R u84 Z903 84),(R (R Z5624 u32 32) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2054,(R Z7531 u98 98),Z2054,Z2054⟩,(R u128 Z3247 128),Z4936⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5245 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),Z5814,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2406,(R (R Z7792 u44 44) u52 52),Z2406,Z2406⟩,Z3653⟩,⟨⟨Z462,Z5379,Z462,Z462⟩,⟨(R u84 Z1435 84),(R Z6843 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2658,Z3863⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5506,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1871,(R (R Z7253 u28 28) u44 44),Z1871,Z1871⟩,(R u57 Z2947 57),Z4798⟩,⟨⟨(R u84 Z952 84),(R (R Z5640 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2121 121),Z7600,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3326,Z4969⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5289,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨Z1256,Z5850,Z1256,Z1256⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7834,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R Z543 u67 67),Z5400,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6874 u44 44),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R Z2713 u100 100),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z811,Z5547,Z811,Z811⟩,⟨Z1925,(R Z7322 u28 28),Z1925,Z1925⟩,(R u57 Z3031 57),Z4849⟩,⟨⟨(R u84 Z1013 84),Z5718,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R Z7696 u28 28),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2188 u74 74) u98 98) u110 110) u122 122)⟩,Z3382,Z5016⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5319,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6721 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z2518 57),Z3775⟩,⟨⟨(R Z595 u74 74),Z5430,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u1 Z1663 1),(R Z7046 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2827,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z873,(R (R Z5608 u32 32) u96 96),Z873,Z873⟩,⟨(R u7 Z1990 7),(R (R Z7451 u28 28) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4882⟩,⟨⟨Z1056,Z5753,Z1056,Z1056⟩,⟨Z2239,(R (R Z7750 u28 28) u44 44),Z2239,Z2239⟩,Z3446,(R (R Z5195 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5232,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),Z5785,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7775 u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R Z436 u74 74),Z5363,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1389,(R Z6789 u44 44),Z1389,Z1389⟩,(R (R (R Z2612 u98 98) u118 118) u122 122),Z3830⟩,⟨⟨Z663,Z5471,Z663,Z663⟩,⟨(R u36 Z1767 36),(R (R Z7143 u52 52) u74 74),(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R u128 Z2909 128),Z4768⟩,⟨⟨Z907,(R (R Z5628 u32 32) u96 96),Z907,Z907⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z7562 u44 44) u52 52),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R Z3263 u125 125),Z4944⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5265,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5820,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2415,(R (R Z7801 u52 52) u98 98),Z2415,Z2415⟩,Z3672⟩,⟨⟨Z503,Z5383,Z503,Z503⟩,⟨Z1447,(R Z6847 u28 28),Z1447,Z1447⟩,Z2663,Z3875⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5512 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1893,(R Z7257 u98 98),Z1893,Z1893⟩,(R u121 Z2957 121),Z4824⟩,⟨⟨(R u84 Z1000 84),(R (R Z5644 u32 32) u96 96),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2128 121),(R (R Z7650 u28 28) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3337,(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5296,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),Z5854,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u128 Z2486 128),Z7847,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3737⟩,⟨⟨Z551,Z5404,Z551,Z551⟩,⟨(R (R u30 Z1521 30) u32 32),(R Z6883 u52 52),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u1 Z825 1),Z5575,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7365,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z3045 121),Z4856⟩,⟨⟨(R u84 Z1017 84),Z5725,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2212 u44 44),(R (R Z7708 u44 44) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3388,Z5020⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5326,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z6741 u74 74),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,(R u121 Z2541 121),Z3782⟩,⟨⟨(R Z621 u15 15),(R (R Z5435 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z7074 u74 74) u98 98),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2836,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R Z885 u20 20),(R (R Z5612 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1997 7),(R Z7459 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u128 Z3115 128),Z4896⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5759,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2271,(R Z7754 u28 28),Z2271,Z2271⟩,Z3471,Z5201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5237 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5790,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7781,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3575⟩,⟨⟨Z452,Z5367,Z452,Z452⟩,⟨Z1393,(R Z6808 u28 28),Z1393,Z1393⟩,(R Z2634 u52 52),Z3839⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z5480,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7192 u28 28),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u128 Z2921 128),Z4781⟩,⟨⟨Z915,(R (R Z5632 u32 32) u96 96),Z915,Z915⟩,⟨(R u57 Z2089 57),(R Z7590 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 (R u126 Z3301 126) 128),Z4948⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5277,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1221 84),Z5832,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u79 Z2431 79),(R (R Z7814 u44 44) u98 98),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3689⟩,⟨⟨(R Z519 u15 15),Z5390,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1487,(R Z6852 u44 44),Z1487,Z1487⟩,Z2694,Z3883⟩,⟨⟨Z771,(R (R Z5516 u32 32) u96 96),Z771,Z771⟩,⟨Z1905,(R Z7267 u98 98),Z1905,Z1905⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4830 u32 32) u96 96)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5648 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7658 u52 52),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3352,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,Z5308,Z269,Z269⟩,⟨(R u121 Z1279 121),Z5859,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2498,Z3756⟩,⟨⟨Z578,Z5410,Z578,Z578⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6955 u44 44),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R Z2745 u61 61),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u65 Z845 65),(R (R Z5600 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z7419 u44 44),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,(R u121 Z3055 121),Z4865⟩,⟨⟨(R u84 Z1021 84),Z5740,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2219,(R Z7740 u28 28),Z2219,Z2219⟩,Z3424,Z5029⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5339,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1353,(R Z6754 u28 28),Z1353,Z1353⟩,(R u121 Z2548 121),Z3789⟩,⟨⟨Z631,(R (R Z5439 u32 32) u96 96),Z631,Z631⟩,⟨(R Z1706 u98 98),(R Z7079 u74 74),(R Z1706 u98 98),(R Z1706 u98 98)⟩,Z2852,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨(R u84 Z891 84),(R (R Z5616 u32 32) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z2038,(R Z7491 u28 28),Z2038,Z2038⟩,Z3211,Z4921⟩,⟨⟨Z1076,Z5767,Z1076,Z1076⟩,⟨Z2281,(R (R Z7761 u28 28) u52 52),Z2281,Z2281⟩,Z3489,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5241 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z5800,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2401,Z7788,Z2401,Z2401⟩,Z3602⟩,⟨⟨Z456,Z5375,Z456,Z456⟩,⟨(R u84 Z1428 84),(R Z6839 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2645,Z3859⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5495,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1822 36),(R Z7211 u44 44),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u57 Z2939 57),Z4794⟩,⟨⟨(R Z940 u20 20),(R (R Z5636 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u121 Z2112 121),(R Z7594 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3317,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5284,Z141,Z141⟩,⟨(R u57 Z1248 57),Z5837,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u79 Z2446 79),(R Z7827 u44 44),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3710⟩,⟨⟨(R u79 Z525 79),Z5395,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z6861 u52 52) u98 98),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u84 Z2701 84),(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u79 Z785 79),(R (R Z5520 u32 32) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z7285 u52 52),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,(R u57 Z3021 57),(R (R Z4834 u32 32) u96 96)⟩,⟨⟨(R u84 Z1009 84),(R (R Z5652 u32 32) u96 96),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7690 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3373,Z5005⟩⟩,⟨⟨⟨Z292,Z5313,Z292,Z292⟩,⟨(R u30 Z1293 30),Z5868,(R u30 Z1293 30),(R u30 Z1293 30)⟩,Z2507,Z3760⟩,⟨⟨Z590,Z5414,Z590,Z590⟩,⟨Z1592,(R (R Z6997 u28 28) u44 44),Z1592,Z1592⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R (R Z5604 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),(R Z7446 u28 28),(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,(R u121 Z3059 121),Z4869⟩,⟨⟨Z1032,Z5749,Z1032,Z1032⟩,⟨Z2224,(R (R Z7745 u28 28) u98 98),Z2224,Z2224⟩,Z3430,Z5043⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5344 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),(R Z6760 u44 44),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3806⟩,⟨⟨Z644,Z5454,Z644,Z644⟩,⟨(R u36 Z1723 36),(R (R Z7130 u28 28) u74 74),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2875 u87 87) u103 103),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨Z897,(R (R Z5620 u32 32) u96 96),Z897,Z897⟩,⟨Z2045,(R Z7524 u28 28),Z2045,Z2045⟩,(R (R Z3234 u61 61) u64 64),Z4928⟩,⟨⟨(R u30 Z1081 30),Z5777,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2291,(R (R Z7765 u28 28) u44 44),Z2291,Z2291⟩,Z3500,Z5214⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5221,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,Z5782,Z1103,Z1103⟩,⟨Z2306,(R (R Z7772 u44 44) u98 98),Z2306,Z2306⟩,Z3545⟩,⟨⟨(R u65 Z424 65),(R (R Z5349 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z6785 u98 98),Z1381,Z1381⟩,(R (R Z2608 u118 118) u122 122),Z3827⟩,⟨⟨(R u30 Z655 30),Z5462,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1729,(R (R Z7136 u28 28) u74 74),Z1729,Z1729⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4748⟩,⟨⟨(R u84 Z904 84),(R (R Z5625 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2070,Z7534,Z2070,Z2070⟩,Z3254,Z4937⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5246 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1182,Z5815,Z1182,Z1182⟩,⟨Z2407,(R Z7793 u44 44),Z2407,Z2407⟩,Z3663⟩,⟨⟨Z465,Z5380,Z465,Z465⟩,⟨Z1436,(R (R Z6844 u28 28) u44 44),Z1436,Z1436⟩,Z2660,Z3864⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5508,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1879,(R Z7254 u28 28),Z1879,Z1879⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4800 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5641 u32 32) u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2123 121),(R Z7601 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3328,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5290,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1265 121),Z5851,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7838 u44 44) u52 52),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3722⟩,⟨⟨Z546,Z5401,Z546,Z546⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6876 u52 52),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2719,Z4253⟩,⟨⟨(R u1 Z814 1),Z5549,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1931,(R Z7343 u28 28),Z1931,Z1931⟩,(R u57 Z3032 57),Z4852⟩,⟨⟨(R u84 Z1014 84),Z5719,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z2189,(R Z7697 u98 98),Z2189,Z2189⟩,Z3384,Z5017⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5320,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1316,(R (R Z6738 u28 28) u74 74),Z1316,Z1316⟩,(R u57 Z2524 57),Z3776⟩,⟨⟨(R Z596 u74 74),(R (R Z5432 u32 32) u96 96),(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R u1 Z1666 1),(R (R Z7049 u44 44) u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2828,(R (R Z4441 u32 32) u96 96)⟩,⟨⟨Z882,(R (R Z5609 u32 32) u96 96),Z882,Z882⟩,⟨(R u7 Z1992 7),(R Z7453 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4886⟩,⟨⟨Z1058,Z5754,Z1058,Z1058⟩,⟨Z2240,(R Z7751 u28 28),Z2240,Z2240⟩,Z3447,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5233,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5786,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7777,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3560⟩,⟨⟨Z443,Z5364,Z443,Z443⟩,⟨Z1390,(R Z6791 u52 52),Z1390,Z1390⟩,Z2613,Z3833⟩,⟨⟨(R u30 Z664 30),Z5475,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1773 36),(R (R Z7163 u44 44) u74 74),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2910,(R (R Z4771 u32 32) u96 96)⟩,⟨⟨Z908,(R (R Z5629 u32 32) u96 96),Z908,Z908⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z7578 u28 28),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u128 (R u126 Z3291 126) 128),Z4945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1205 u20 20),Z5821,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2423 u15 15),(R (R Z7808 u44 44) u98 98),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3674⟩,⟨⟨(R Z514 u15 15),Z5384,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1473 u61 61),(R Z6848 u98 98),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2664,Z3880⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5513 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1894,Z7260,Z1894,Z1894⟩,(R u121 Z2961 121),(R (R Z4827 u32 32) u96 96)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5645 u32 32) u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2131,(R Z7651 u28 28),Z2131,Z2131⟩,Z3339,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5297,Z247,Z247⟩,⟨(R u121 Z1274 121),Z5856,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2487,(R (R Z7849 u44 44) u52 52),Z2487,Z2487⟩,Z3738⟩,⟨⟨Z557,Z5405,Z557,Z557⟩,⟨Z1553,Z6920,Z1553,Z1553⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u1 Z827 1),Z5586,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7393 u44 44) u52 52),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3046 121),Z4862⟩,⟨⟨(R u84 Z1018 84),Z5736,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2213 u44 44),(R (R Z7733 u28 28) u98 98),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3390,Z5022⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5327 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z6743 u74 74),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,(R u121 Z2542 121),Z3784⟩,⟨⟨(R u79 Z626 79),(R (R Z5436 u32 32) u96 96),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1701 65),(R Z7075 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2838,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R Z886 u20 20),(R (R Z5613 u32 32) u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2030,Z7480,Z2030,Z2030⟩,(R u128 Z3116 128),Z4899⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5760,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2272,(R (R Z7757 u28 28) u52 52),Z2272,Z2272⟩,Z3472,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5238 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z5793,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7783 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3579⟩,⟨⟨Z453,Z5370,Z453,Z453⟩,⟨(R u84 Z1422 84),(R Z6819 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2635 u52 52),Z3840⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5489,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z7198 u44 44),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2923,Z4782⟩,⟨⟨Z917,(R (R Z5633 u32 32) u96 96),Z917,Z917⟩,⟨(R u57 Z2095 57),(R Z7591 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 (R u126 Z3302 126) 128),Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5278,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5833,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2439,(R (R Z7815 u52 52) u98 98),Z2439,Z2439⟩,Z3696⟩,⟨⟨(R u79 Z520 79),Z5391,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1490,(R Z6854 u52 52),Z1490,Z1490⟩,(R u84 Z2696 84),Z3884⟩,⟨⟨Z776,(R (R Z5517 u32 32) u96 96),Z776,Z776⟩,⟨Z1914,(R (R Z7270 u52 52) u98 98),Z1914,Z1914⟩,Z3018,(R (R Z4831 u32 32) u96 96)⟩,⟨⟨(R u84 Z1005 84),(R (R Z5649 u32 32) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7659,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3353,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z5309,Z270,Z270⟩,⟨(R u121 Z1280 121),Z5861,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u128 Z2499 128),Z3757⟩,⟨⟨Z579,Z5411,Z579,Z579⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z6961 u28 28),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,Z2761,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),(R (R Z5601 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1973 u98 98) u118 118),Z7435,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R u121 Z3056 121),Z4866⟩,⟨⟨(R u84 Z1022 84),Z5741,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2220,(R (R Z7741 u28 28) u98 98),Z2220,Z2220⟩,Z3425,Z5039⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5341 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R Z6756 u98 98),Z1355,Z1355⟩,(R u121 Z2550 121),Z3801⟩,⟨⟨Z632,(R (R Z5440 u32 32) u96 96),Z632,Z632⟩,⟨(R u36 Z1714 36),(R (R Z7080 u52 52) u74 74),(R u36 Z1714 36),(R u36 Z1714 36)⟩,Z2862,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨(R u84 Z892 84),(R (R Z5617 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z2041 36),(R Z7508 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3231,Z4922⟩,⟨⟨Z1077,Z5773,Z1077,Z1077⟩,⟨Z2284,(R Z7762 u28 28),Z2284,Z2284⟩,Z3491,Z5207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5242 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),Z5803,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2402,(R Z7789 u52 52),Z2402,Z2402⟩,Z3610⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨(R u84 Z1429 84),(R (R Z6840 u28 28) u98 98),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2647,Z3860⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5496,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u36 Z1825 36),(R Z7217 u28 28),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2940 57),Z4795⟩,⟨⟨(R Z942 u20 20),(R (R Z5637 u32 32) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2115 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319,Z4964⟩⟩,⟨⟨⟨(R u36 Z159 36),Z5285,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u57 Z1250 57),Z5841,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2448 u103 103),(R (R Z7828 u44 44) u52 52),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3712⟩,⟨⟨Z529,Z5396,Z529,Z529⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6865 u44 44),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u84 Z2705 84),(R (R Z4069 u32 32) u96 96)⟩,⟨⟨(R u79 Z788 79),Z5538,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1922 u69 69),(R (R Z7288 u44 44) u52 52),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3022 57),(R (R Z4835 u32 32) u96 96)⟩,⟨⟨(R u84 Z1010 84),Z5711,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),(R Z7692 u28 28),(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,Z3375,Z5009⟩⟩,⟨⟨⟨Z293,(R (R Z5314 u32 32) u96 96),Z293,Z293⟩,⟨(R u30 Z1294 30),Z5869,(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u57 Z2509 57),Z3761⟩,⟨⟨Z591,Z5417,Z591,Z591⟩,⟨(R u79 Z1595 79),(R (R Z6999 u28 28) u52 52),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z859,(R (R Z5605 u32 32) u96 96),Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z7448 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3060 121),Z4874⟩,⟨⟨Z1044,Z5750,Z1044,Z1044⟩,⟨Z2236,(R (R (R Z7746 u28 28) u52 52) u98 98),Z2236,Z2236⟩,Z3437,Z5045⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5345 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z6762 u52 52),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3808⟩,⟨⟨(R Z650 u69 69),Z5455,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u36 Z1724 36),(R (R Z7132 u28 28) u74 74),(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R (R Z2876 u87 87) u103 103),Z4744⟩,⟨⟨Z899,(R (R Z5621 u32 32) u96 96),Z899,Z899⟩,⟨(R u36 Z2047 36),(R Z7526 u28 28),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z3235 u61 61) u64 64),Z4933⟩,⟨⟨Z1082,Z5778,Z1082,Z1082⟩,⟨(R Z2292 u100 100),(R Z7767 u28 28),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3501,Z5215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5222 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5783,Z1105,Z1105⟩,⟨Z2308,(R Z7773 u98 98),Z2308,Z2308⟩,Z3546⟩,⟨⟨(R u65 Z428 65),(R (R Z5350 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6786,Z1384,Z1384⟩,(R (R Z2610 u98 98) u122 122),Z3828⟩,⟨⟨Z657,Z5467,Z657,Z657⟩,⟨Z1731,(R (R Z7137 u74 74) u98 98),Z1731,Z1731⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4749⟩,⟨⟨(R u84 Z905 84),(R (R Z5626 u32 32) u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z7535 u44 44),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3255,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5260,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1198,Z5816,Z1198,Z1198⟩,⟨Z2409,(R Z7796 u52 52),Z2409,Z2409⟩,Z3668⟩,⟨⟨Z493,Z5381,Z493,Z493⟩,⟨(R u84 Z1440 84),(R Z6845 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2661,Z3866⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5510 u32 32) u96 96),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1885,(R (R Z7255 u28 28) u52 52),Z1885,Z1885⟩,(R u121 Z2955 121),Z4811⟩,⟨⟨(R u84 Z998 84),(R (R Z5642 u32 32) u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2125 121),(R (R Z7628 u44 44) u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3333,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5291,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1268 121),Z5852,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7843 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z547,Z5402,Z547,Z547⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z6879 u44 44) u52 52),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2731,Z4255⟩,⟨⟨(R u1 Z817 1),Z5553,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1937,(R (R Z7354 u28 28) u98 98),Z1937,Z1937⟩,(R u57 Z3033 57),Z4853⟩,⟨⟨(R u84 Z1015 84),Z5721,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2207,(R Z7701 u44 44),Z2207,Z2207⟩,Z3385,Z5018⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5321,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6739 u74 74),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u121 Z2535 121),Z3778⟩,⟨⟨Z599,(R (R Z5433 u32 32) u96 96),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z7051 u52 52) u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2829,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z883,(R (R Z5610 u32 32) u96 96),Z883,Z883⟩,⟨(R u7 Z1993 7),Z7456,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4888⟩,⟨⟨Z1067,Z5755,Z1067,Z1067⟩,⟨Z2241,(R (R Z7752 u28 28) u52 52),Z2241,Z2241⟩,Z3469,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5234,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5787,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7778 u44 44),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z444,Z5365,Z444,Z444⟩,⟨Z1391,(R Z6796 u28 28),Z1391,Z1391⟩,Z2625,Z3835⟩,⟨⟨(R u30 Z669 30),Z5476,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1805,(R (R (R Z7168 u44 44) u52 52) u74 74),Z1805,Z1805⟩,(R u128 Z2912 128),Z4774⟩,⟨⟨Z909,(R (R Z5630 u32 32) u96 96),Z909,Z909⟩,⟨Z2083,(R Z7588 u28 28),Z2083,Z2083⟩,(R u128 (R u126 Z3292 126) 128),Z4946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5271,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1206 u32 32),Z5825,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2426 u15 15),(R (R Z7810 u52 52) u98 98),(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3675⟩,⟨⟨(R Z515 u15 15),Z5388,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1484,Z6849,Z1484,Z1484⟩,Z2665,Z3881⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5514 u32 32) u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1902,(R Z7263 u52 52),Z1902,Z1902⟩,(R u121 Z2962 121),(R (R Z4828 u32 32) u96 96)⟩,⟨⟨(R u84 Z1002 84),(R (R Z5646 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2136,(R Z7652 u98 98),Z2136,Z2136⟩,Z3341,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,Z5301,Z267,Z267⟩,⟨(R u121 Z1276 121),Z5857,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u128 Z2490 128),Z3739⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5406,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1566,Z6926,Z1566,Z1566⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R (R Z5598 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7407 u44 44),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z3047 121),Z4863⟩,⟨⟨(R u84 Z1019 84),Z5737,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2214 u44 44),(R (R Z7737 u28 28) u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3415,Z5023⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5337,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z6744 u44 44) u74 74),Z1341,Z1341⟩,(R u121 Z2544 121),Z3786⟩,⟨⟨(R u79 Z628 79),(R (R Z5437 u32 32) u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1703 65),(R Z7077 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2848,(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R Z887 u20 20),(R (R Z5614 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z2035 36),(R (R Z7484 u44 44) u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3117,Z4901⟩,⟨⟨(R Z1074 u69 69),Z5761,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2275,(R (R Z7759 u28 28) u44 44),Z2275,Z2275⟩,Z3475,Z5204⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5239 u32 32) u96 96),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1135 7),Z5794,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7785 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3591⟩,⟨⟨Z454,Z5371,Z454,Z454⟩,⟨Z1423,(R Z6829 u28 28),Z1423,Z1423⟩,(R Z2637 u52 52),Z3854⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5492,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z7200 u52 52),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,(R u128 Z2924 128),(R (R Z4786 u32 32) u96 96)⟩,⟨⟨Z935,(R (R Z5634 u32 32) u96 96),Z935,Z935⟩,⟨(R u57 Z2097 57),(R Z7592 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u128 (R u126 Z3304 126) 128),Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5279,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,Z5835,Z1235,Z1235⟩,⟨(R u79 Z2440 79),(R Z7823 u44 44),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3707⟩,⟨⟨Z522,Z5393,Z522,Z522⟩,⟨(R (R Z1495 u94 94) u125 125),Z6855,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2697,Z3885⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z5518 u32 32) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1919 u69 69) u103 103),Z7273,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u57 Z3019 57),(R (R Z4832 u32 32) u96 96)⟩,⟨⟨(R u84 Z1006 84),(R (R Z5650 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z7683 u44 44) u52 52),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3357,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,Z5311,Z290,Z290⟩,⟨Z1282,Z5864,Z1282,Z1282⟩,(R u128 Z2500 128),Z3758⟩,⟨⟨Z580,Z5412,Z580,Z580⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6978 u44 44),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,Z2764,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R Z5602 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7440 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u121 Z3057 121),Z4867⟩,⟨⟨Z1023,Z5742,Z1023,Z1023⟩,⟨Z2222,(R (R Z7743 u28 28) u98 98),Z2222,Z2222⟩,Z3427,Z5040⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z5342 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z6757,Z1358,Z1358⟩,(R u121 Z2551 121),Z3803⟩,⟨⟨Z635,(R (R Z5441 u32 32) u96 96),Z635,Z635⟩,⟨(R u36 Z1715 36),(R (R Z7097 u28 28) u74 74),(R u36 Z1715 36),(R u36 Z1715 36)⟩,(R Z2872 u103 103),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u84 Z894 84),(R (R Z5618 u32 32) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z2042 36),Z7513,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u30 Z1078 30),Z5775,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2289 u100 100),(R (R Z7763 u28 28) u44 44),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3493,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5243 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z5810,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2403,Z7790,Z2403,Z2403⟩,Z3611⟩,⟨⟨Z460,Z5377,Z460,Z460⟩,⟨Z1430,(R Z6841 u28 28),Z1430,Z1430⟩,Z2649,Z3861⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5498,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u36 Z1831 36),(R Z7250 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2941 57),Z4796⟩,⟨⟨(R u84 Z945 84),(R (R Z5638 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2117 121),(R Z7596 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321,Z4965⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5286,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1251 57),Z5848,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2454,Z7831,Z2454,Z2454⟩,Z3713⟩,⟨⟨Z535,Z5397,Z535,Z535⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z6867 u52 52),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u84 Z2707 84),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z797,Z5539,Z797,Z797⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z7290 u52 52),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u57 Z3029 57),(R (R Z4836 u32 32) u96 96)⟩,⟨⟨(R u84 Z1011 84),Z5714,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R Z7693 u28 28) u44 44),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,Z3376,Z5010⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5317,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1296,Z5871,Z1296,Z1296⟩,(R u57 Z2512 57),Z3762⟩,⟨⟨(R Z593 u74 74),(R (R Z5418 u32 32) u96 96),(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z7043 u28 28) u74 74),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2825,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z864,(R (R Z5606 u32 32) u96 96),Z864,Z864⟩,⟨(R u7 Z1986 7),(R (R Z7449 u28 28) u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,Z4875⟩,⟨⟨Z1046,Z5751,Z1046,Z1046⟩,⟨Z2237,(R (R Z7747 u28 28) u98 98),Z2237,Z2237⟩,Z3443,Z5056⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5346 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R Z6769 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2585 u54 54) u58 58),Z3823⟩,⟨⟨Z652,Z5459,Z652,Z652⟩,⟨(R u36 Z1725 36),(R (R (R Z7133 u28 28) u44 44) u74 74),(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R (R Z2877 u87 87) u103 103),Z4745⟩,⟨⟨(R u84 Z901 84),(R (R Z5622 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z2048 36),(R (R Z7527 u28 28) u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u128 Z3242 128),Z4934⟩,⟨⟨(R u30 Z1087 30),Z5779,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2293 u100 100),(R (R Z7768 u28 28) u52 52),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3503,Z5216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5231,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z5784,Z1108,Z1108⟩,⟨Z2310,(R (R Z7774 u52 52) u98 98),Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u65 Z430 65),(R (R Z5351 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z6788,Z1388,Z1388⟩,(R (R (R Z2611 u98 98) u118 118) u122 122),Z3829⟩,⟨⟨(R u30 Z658 30),Z5469,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1765,(R Z7140 u74 74),Z1765,Z1765⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4750⟩,⟨⟨(R u84 Z906 84),(R (R Z5627 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R Z7542 u44 44) u98 98),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3256,Z4943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5261,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5817,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2413,(R (R Z7799 u44 44) u98 98),Z2413,Z2413⟩,Z3671⟩,⟨⟨Z496,Z5382,Z496,Z496⟩,⟨(R Z1443 u96 96),(R (R Z6846 u28 28) u52 52),(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2662,Z3868⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5511 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1888,(R Z7256 u28 28),Z1888,Z1888⟩,(R u121 Z2956 121),(R (R Z4813 u32 32) u96 96)⟩,⟨⟨(R u84 Z999 84),(R (R Z5643 u32 32) u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2126 121),(R Z7639 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5293,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),Z5853,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2485,(R (R Z7844 u44 44) u52 52),Z2485,Z2485⟩,Z3735⟩,⟨⟨Z548,Z5403,Z548,Z548⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6881 u52 52),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2735,(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z5557,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7358 u28 28) u44 44),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3034 57),Z4855⟩,⟨⟨(R u84 Z1016 84),Z5723,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2210 u44 44),(R Z7703 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3386,Z5019⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z5323,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z6740 u74 74) u98 98),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,(R u121 Z2538 121),Z3780⟩,⟨⟨(R Z620 u15 15),(R (R Z5434 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1698 65),(R (R Z7072 u28 28) u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2830,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z884,(R (R Z5611 u32 32) u96 96),Z884,Z884⟩,⟨(R u7 Z1996 7),(R Z7457 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u128 Z3114 128),Z4892⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5757,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2269,(R Z7753 u28 28),Z2269,Z2269⟩,Z3470,Z5200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5236 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5788,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7780 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3572⟩,⟨⟨Z450,Z5366,Z450,Z450⟩,⟨Z1392,(R Z6802 u44 44),Z1392,Z1392⟩,Z2632,Z3837⟩,⟨⟨Z680,Z5479,Z680,Z680⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R Z7172 u52 52) u74 74),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R u128 Z2913 128),Z4778⟩,⟨⟨Z910,(R (R Z5631 u32 32) u96 96),Z910,Z910⟩,⟨(R u57 Z2086 57),(R (R Z7589 u28 28) u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 (R u126 Z3293 126) 128),Z4947⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5275,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5826,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2428,(R (R (R Z7813 u44 44) u52 52) u98 98),Z2428,Z2428⟩,Z3677⟩,⟨⟨(R Z518 u15 15),Z5389,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1485,Z6851,Z1485,Z1485⟩,Z2693,Z3882⟩,⟨⟨Z758,(R (R Z5515 u32 32) u96 96),Z758,Z758⟩,⟨Z1903,(R Z7265 u98 98),Z1903,Z1903⟩,(R u121 Z2963 121),(R (R Z4829 u32 32) u96 96)⟩,⟨⟨(R u84 Z1003 84),(R (R Z5647 u32 32) u96 96),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2145,(R Z7656 u44 44),Z2145,Z2145⟩,Z3351,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z5307,Z268,Z268⟩,⟨(R u121 Z1277 121),Z5858,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u128 Z2497 128),Z3754⟩,⟨⟨Z577,Z5407,Z577,Z577⟩,⟨Z1571,(R Z6944 u52 52),Z1571,Z1571⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z5599 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z7413 u28 28),Z1954,Z1954⟩,(R u121 Z3048 121),Z4864⟩,⟨⟨(R u84 Z1020 84),Z5739,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2217,(R (R Z7739 u28 28) u52 52),Z2217,Z2217⟩,Z3422,Z5027⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5338,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1352,(R (R Z6746 u52 52) u74 74),Z1352,Z1352⟩,(R u121 Z2547 121),Z3787⟩,⟨⟨(R u79 Z629 79),(R (R Z5438 u32 32) u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1704 65),(R (R Z7078 u44 44) u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2851,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R Z888 u20 20),(R (R Z5615 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z2036 36),Z7489,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3121 u122 122),Z4903⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5766,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2278,(R Z7760 u28 28),Z2278,Z2278⟩,Z3488,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5240 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z5799,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7787 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3598⟩,⟨⟨Z455,Z5374,Z455,Z455⟩,⟨Z1424,Z6830,Z1424,Z1424⟩,Z2642,Z3858⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5494,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u36 Z1819 36),Z7203,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2927 u118 118),Z4793⟩,⟨⟨(R Z938 u20 20),(R (R Z5635 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2099 57),(R (R Z7593 u28 28) u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u128 (R Z3315 u96 96) 128),Z4951⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5282,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),Z5836,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u79 Z2443 79),(R Z7825 u52 52),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3708⟩,⟨⟨Z523,Z5394,Z523,Z523⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z6859 u44 44) u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u84 Z2699 84),Z3973⟩,⟨⟨(R Z780 u15 15),(R (R Z5519 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z7283 u44 44),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u57 Z3020 57),(R (R Z4833 u32 32) u96 96)⟩,⟨⟨(R u84 Z1007 84),(R (R Z5651 u32 32) u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7689 u28 28) u98 98),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3372,(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,Z5312,Z291,Z291⟩,⟨Z1288,Z5866,Z1288,Z1288⟩,(R Z2502 u110 110),Z3759⟩,⟨⟨Z581,Z5413,Z581,Z581⟩,⟨(R u79 Z1591 79),(R Z6988 u44 44),(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5603 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z7443,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,(R u121 Z3058 121),Z4868⟩,⟨⟨Z1027,Z5748,Z1027,Z1027⟩,⟨Z2223,(R (R (R Z7744 u28 28) u44 44) u98 98),Z2223,Z2223⟩,Z3428,Z5041⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5343 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1362 u28 28),Z6759,(R Z1362 u28 28),(R Z1362 u28 28)⟩,Z2560,Z3805⟩,⟨⟨(R u79 Z641 79),(R (R Z5442 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1720,(R (R (R Z7129 u28 28) u74 74) u98 98),Z1720,Z1720⟩,(R (R Z2874 u87 87) u103 103),Z4734⟩,⟨⟨Z895,(R (R Z5619 u32 32) u96 96),Z895,Z895⟩,⟨Z2044,(R Z7518 u44 44),Z2044,Z2044⟩,(R (R Z3233 u61 61) u64 64),Z4927⟩,⟨⟨Z1079,Z5776,Z1079,Z1079⟩,⟨(R Z2290 u100 100),(R (R (R Z7764 u28 28) u44 44) u52 52),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3498,(R (R Z5209 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5244 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z5812,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2404,(R Z7791 u44 44),Z2404,Z2404⟩,Z3613⟩,⟨⟨Z461,Z5378,Z461,Z461⟩,⟨(R u84 Z1434 84),(R Z6842 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2656,Z3862⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5502,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7252 u28 28),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u57 Z2945 57),Z4797⟩,⟨⟨(R u84 Z947 84),(R (R Z5639 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2119 121),(R Z7597 u98 98),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3325,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5288,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1254 57),Z5849,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2463,(R Z7833 u44 44),Z2463,Z2463⟩,Z3716⟩,⟨⟨(R u79 Z538 79),Z5399,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6872 u52 52),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u84 Z2710 84),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5545,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1924,(R Z7292 u52 52),Z1924,Z1924⟩,(R u57 Z3030 57),(R (R Z4837 u32 32) u96 96)⟩,⟨⟨(R u84 Z1012 84),Z5715,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R Z7695 u28 28) u52 52),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u110 110) u122 122)⟩,Z3378,Z5015⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5318,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u30 Z1305 30),Z5872,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u57 Z2515 57),Z3763⟩,⟨⟨(R Z594 u74 74),Z5429,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1659,(R (R Z7045 u74 74) u98 98),Z1659,Z1659⟩,Z2826,(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z871,(R (R Z5607 u32 32) u96 96),Z871,Z871⟩,⟨(R u7 Z1987 7),(R Z7450 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4876⟩,⟨⟨Z1054,Z5752,Z1054,Z1054⟩,⟨Z2238,(R Z7749 u28 28),Z2238,Z2238⟩,Z3445,Z5193⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z5347 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z6777 u52 52),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3824⟩,⟨⟨Z653,Z5460,Z653,Z653⟩,⟨(R u36 Z1726 36),(R (R Z7134 u28 28) u74 74),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2878,Z4746⟩,⟨⟨(R u84 Z902 84),(R (R Z5623 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2050,(R Z7530 u28 28),Z2050,Z2050⟩,(R u128 Z3244 128),Z4935⟩,⟨⟨Z1088,Z5780,Z1088,Z1088⟩,⟨(R Z2294 u100 100),(R Z7769 u98 98),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3505,Z5218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26811 ok26811)
