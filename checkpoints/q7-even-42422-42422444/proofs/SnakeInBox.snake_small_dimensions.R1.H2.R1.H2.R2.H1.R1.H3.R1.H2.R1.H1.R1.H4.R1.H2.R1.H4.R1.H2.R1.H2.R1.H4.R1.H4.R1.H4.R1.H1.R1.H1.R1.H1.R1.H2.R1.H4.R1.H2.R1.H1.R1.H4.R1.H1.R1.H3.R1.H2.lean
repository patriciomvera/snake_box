import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s22417 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 7084369473998944649260) (lf 286725) (lf 286725)) (node (lf 106115557171377) (lf 1026940568922259546) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 891803990382395424) (lf 16040911015) (lf 16040911015)) (lf 3539325)) (node (node (lf 14026940557) (lf 1026920777309929524) (lf 14026940557) (lf 14026940557)) (node (lf 113813212455107) (lf 137999849668640) (lf 113813212455107) (lf 113813212455107)) (lf 1728691) (lf 139647037456436)) (node (node (lf 2886000675) (lf 8486421108292781178934) (lf 2886000675) (lf 2886000675)) (node (lf 14295916739) (lf 130849265942536) (lf 14295916739) (lf 14295916739)) (lf 17249067233) (lf 10201415704)) (node (node (lf 1466419) (lf 8486457146985404858440) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 7453232284685629177876) (lf 6241869909) (lf 6241869909)) (lf 3211591) (lf 109964048269376))) (node (node (node (lf 1597579) (lf 8486367059599694495788) (lf 1597579) (lf 1597579)) (node (lf 15235375299) (lf 1144050653250650218) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164705535475754) (lf 7453250308979743342630) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 1026904286984699928)) (node (node (lf 46732801155093) (lf 981894675969933364) (lf 46732801155093) (lf 46732801155093)) (node (lf 44535388872717) (lf 1130512369932877872) (lf 44535388872717) (lf 44535388872717)) (lf 17114800375) (lf 1116998269764829248)) (node (node (lf 127005875364007) (lf 9371981917422762115126) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916693) (lf 999907975236206600) (lf 14295916693) (lf 14295916693)) (lf 3547567) (lf 8412616101106624823320)) (node (node (lf 9076653869361651925158) (lf 9150620998433449492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 8781532965983954173972) (lf 69825498701915) (lf 69825498701915)) (lf 3391829) (lf 13422641224))) (node (node (node (lf 107762072780933) (lf 918828889097732140) (lf 107762072780933) (lf 107762072780933)) (node (lf 125907840311429) (lf 1103496267310956556) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114718415) (lf 882809992917844030) (lf 17114718415) (lf 17114718415)) (lf 14630838362)) (node (node (lf 12416393365) (lf 1026937269984591924) (lf 12416393365) (lf 12416393365)) (node (lf 990906280989769868) (lf 909804095508938760) (lf 990906280989769868) (lf 990906280989769868)) (lf 17249018041) (lf 981896878281670732)) (node (node (lf 7315234859) (lf 8043735284817523802176) (lf 7315234859) (lf 7315234859)) (node (lf 2040033) (lf 1071933684510277644) (lf 2040033) (lf 2040033)) (lf 3178789) (lf 112161729380396)) (node (node (lf 172627486720042) (lf 9371927886321861476428) (lf 172627486720042) (lf 172627486720042)) (node (lf 1585320401457250336) (lf 891803990382395414) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424613) (lf 139652204838996))) (node (node (node (lf 112711552868493) (lf 8486511174787770613804) (lf 112711552868493) (lf 112711552868493)) (node (lf 1646665) (lf 134703462531094) (lf 1646665) (lf 1646665)) (node (lf 811091) (lf 999913478834339920) (lf 811091) (lf 811091)) (lf 981879286095626284)) (node (node (lf 120958896734348) (lf 1144040757645852724) (lf 120958896734348) (lf 120958896734348)) (node (lf 14027448525) (lf 111055640641544) (lf 14027448525) (lf 14027448525)) (lf 2089087) (lf 123154631311456)) (node (node (lf 12819226795) (lf 1026926275271098432) (lf 12819226795) (lf 12819226795)) (node (lf 51133398212635) (lf 999880487445118996) (lf 51133398212635) (lf 51133398212635)) (lf 3506485) (lf 15301640244)) (node (node (lf 140200686117047) (lf 8412724220483030745172) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 999906875724562454) (lf 15504007363) (lf 15504007363)) (lf 3252619) (lf 139653412798566)))) (node (node (node (node (lf 1161964990027153412) (lf 8264961094718503436332) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1153027620096901296) (lf 8486529217773582450784) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892581) (lf 891809487940616224) (lf 1892581) (lf 1892581)) (lf 3473791)) (node (node (lf 1543675923) (lf 900825483422728244) (lf 1543675923) (lf 1543675923)) (node (lf 927853687049044106) (lf 134702925594656) (lf 927853687049044106) (lf 927853687049044106)) (lf 958549) (lf 918834388870463542)) (node (node (lf 12013887651) (lf 8412670160794827784246) (lf 12013887651) (lf 12013887651)) (node (lf 1728659) (lf 108863999754248) (lf 1728659) (lf 1728659)) (lf 17249018049) (lf 7379472332187444281368)) (node (node (lf 12282388643) (lf 8412697192288196706376) (lf 12282388643) (lf 12282388643)) (node (lf 6241820749) (lf 7231889370199221420052) (lf 6241820749) (lf 6241820749)) (lf 3162443) (lf 123158187999296))) (node (node (node (lf 7158066364012550996100) (lf 7527172396562072010796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 46734143692867) (lf 16441851912) (lf 46734143692867) (lf 46734143692867)) (node (lf 7315742821) (lf 999900283486847014) (lf 7315742821) (lf 7315742821)) (lf 1143997877296545816)) (node (node (lf 10268876933) (lf 1117002666804314164) (lf 10268876933) (lf 10268876933)) (node (lf 100344827939109294114897932) (lf 138001864130628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2089207) (lf 954873081225707592)) (node (node (lf 1400875) (lf 8412616123096857378880) (lf 1400875) (lf 1400875)) (node (lf 9003002017000365523092) (lf 666609712141336588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227913) (lf 9150503878454858579992)) (node (node (lf 1107989974220161190) (lf 9372062992111659581512) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140202833862863) (lf 747682203089190934) (lf 140202833862863) (lf 140202833862863)) (lf 3539285) (lf 119860458373196))) (node (node (node (lf 145140366778372) (lf 8265096202707324796972) (lf 145140366778372) (lf 145140366778372)) (node (lf 8412634141899923931268) (lf 1103489670777962516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958097) (lf 999903583229689918) (lf 1958097) (lf 1958097)) (lf 15301959780)) (node (node (lf 119857170497674) (lf 1026940568519524404) (lf 119857170497674) (lf 119857170497674)) (node (lf 14027448519) (lf 792714901499052040) (lf 14027448519) (lf 14027448519)) (lf 893021) (lf 1144026464867303500)) (node (node (lf 103915460059277) (lf 9150539929242110165056) (lf 103915460059277) (lf 103915460059277)) (node (lf 2039961) (lf 828759097855049740) (lf 2039961) (lf 2039961)) (lf 3162407) (lf 125355869110316)) (node (node (lf 1414164371210584090) (lf 9371954907919625748556) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101321425) (lf 104465953177622) (lf 15101321425) (lf 15101321425)) (lf 3359083) (lf 136354072559706))) (node (node (node (lf 7527046280383705464964) (lf 8486529189186280128556) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 44535120437257) (lf 138003608223766) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 7674728344649111994430) (lf 2007267) (lf 2007267)) (lf 94567060553772)) (node (node (lf 778273) (lf 8043645207327418089526) (lf 778273) (lf 778273)) (node (lf 15101206733) (lf 84664543035400) (lf 15101206733) (lf 15101206733)) (lf 1720444884563640382) (lf 139647305891946)) (node (node (lf 16040583343) (lf 1116998268758081600) (lf 16040583343) (lf 16040583343)) (node (lf 12765570287955625001034) (lf 792714901499150356) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3359035) (lf 17046683700)) (node (node (lf 139650863194294) (lf 1026937270387376212) (lf 139650863194294) (lf 139650863194294)) (node (lf 59930162520133) (lf 936859778536783894) (lf 59930162520133) (lf 59930162520133)) (lf 3449251) (lf 819749693805723692)))) (node (node (node (node (lf 1335429) (lf 9150404810258172526636) (lf 1335429) (lf 1335429)) (node (lf 5570617411) (lf 9371981940512506298464) (lf 5570617411) (lf 5570617411)) (node (lf 2040037) (lf 114361557975072) (lf 2040037) (lf 2040037)) (lf 83571943833624)) (node (node (lf 1812127763) (lf 1008911876090232884) (lf 1812127763) (lf 1812127763)) (node (lf 1679437) (lf 138002265882656) (lf 1679437) (lf 1679437)) (lf 2007253) (lf 1008906381418037302)) (node (node (lf 6778429485) (lf 9150566945342316298294) (lf 6778429485) (lf 6778429485)) (node (lf 51132995625029) (lf 130854232637448) (lf 51132995625029) (lf 51132995625029)) (lf 3162371) (lf 1026904284635496472)) (node (node (lf 1387172460461703188) (lf 8412724213885960978504) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810651) (lf 882806691967041556) (lf 1810651) (lf 1810651)) (lf 3457357) (lf 136352327729216))) (node (node (node (lf 73733) (lf 8412616112101741101100) (lf 73733) (lf 73733)) (node (lf 55531042086981) (lf 16844587016) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693613) (lf 909828291207708714) (lf 7315693613) (lf 7315693613)) (lf 1138740)) (node (node (lf 3691192343) (lf 1008918473160097844) (lf 3691192343) (lf 3691192343)) (node (lf 121509793849541) (lf 134705074077790) (lf 121509793849541) (lf 121509793849541)) (lf 2023607) (lf 1008916276754251848)) (node (node (lf 783720904639398026) (lf 7822338327135587500096) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 2023647) (lf 7305577262904345001996) (lf 2023647) (lf 2023647)) (lf 3178765) (lf 9150593950447406153752)) (node (node (lf 105565532897432) (lf 8486457149184428113996) (lf 105565532897432) (lf 105565532897432)) (node (lf 17114587343) (lf 999883785980035094) (lf 17114587343) (lf 17114587343)) (lf 3490139) (lf 136353133035596))) (node (node (node (lf 1663115) (lf 9371900847131911159852) (lf 1663115) (lf 1663115)) (node (lf 56629748359235) (lf 134701314785302) (lf 56629748359235) (lf 56629748359235)) (node (lf 2105521) (lf 936856486981271620) (lf 2105521) (lf 2105521)) (lf 16644104312)) (node (node (lf 14832328845) (lf 1144034160575987764) (lf 14832328845) (lf 14832328845)) (node (lf 16040714443) (lf 1071938082556772360) (lf 16040714443) (lf 16040714443)) (lf 2056381) (lf 1035944471588290644)) (node (node (lf 846773498580123788) (lf 981890278997311552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16711852185) (lf 81366008119316) (lf 16711852185) (lf 16711852185)) (lf 3244331) (lf 139649520484396)) (node (node (lf 1564735) (lf 1117004865827848268) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 114361557975062) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3285391) (lf 15033253984))) (node (node (node (lf 1695889) (lf 9150620983040286703660) (lf 1695889) (lf 1695889)) (node (lf 13490512069) (lf 1130496975293464602) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 8191291225207982391364) (lf 2023651) (lf 2023651)) (lf 109960223064116)) (node (node (lf 516119) (lf 9150449851752004452406) (lf 516119) (lf 516119)) (node (lf 14027399313) (lf 96760244731912) (lf 14027399313) (lf 14027399313)) (lf 140204310388927) (lf 100065759117336)) (node (node (lf 20401618993) (lf 8043699260418551283784) (lf 20401618993) (lf 20401618993)) (node (lf 122610245001371) (lf 936830091722489876) (lf 122610245001371) (lf 122610245001371)) (lf 3522875) (lf 116560447045686)) (node (node (lf 1581121) (lf 1117009263874359380) (lf 1581121) (lf 1581121)) (node (lf 134155788370116) (lf 882790193923620890) (lf 134155788370116) (lf 134155788370116)) (lf 3187075) (lf 954857684640104492)))) (node (node (node (node (lf 1335431) (lf 7822284272944942678060) (lf 1335431) (lf 1335431)) (node (lf 15235326147) (lf 1117018059967381604) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084363) (lf 936856480001851424) (lf 61030211084363) (lf 61030211084363)) (lf 918817895927611416)) (node (node (lf 14161191059) (lf 1116998268757737524) (lf 14161191059) (lf 14161191059)) (node (lf 51132458688581) (lf 138004682096672) (lf 51132458688581) (lf 51132458688581)) (lf 8121147447) (lf 1116992772475125814)) (node (node (lf 161635054706722) (lf 8486529194683838267446) (lf 161635054706722) (lf 161635054706722)) (node (lf 12544308438262509879316) (lf 999903577189629960) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3293443) (lf 8265006119719660945432)) (node (node (lf 105015777091763) (lf 8486529204579442917448) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832804045) (lf 1071957876316946452) (lf 14832804045) (lf 14832804045)) (lf 3342673) (lf 119860189937736))) (node (node (node (lf 565253) (lf 8043699245025388494892) (lf 565253) (lf 565253)) (node (lf 125908377182403) (lf 138001997414408) (lf 125908377182403) (lf 125908377182403)) (node (lf 201218077835366) (lf 855785096081817648) (lf 201218077835366) (lf 201218077835366)) (lf 13422911560)) (node (node (lf 13745439023113) (lf 1117004865827602484) (lf 13745439023113) (lf 13745439023113)) (node (lf 121510062301325) (lf 1103496271471706186) (lf 121510062301325) (lf 121510062301325)) (lf 206716307161204) (lf 109960223342664)) (node (node (lf 1417261) (lf 8486421113790339317824) (lf 1417261) (lf 1417261)) (node (lf 1745097) (lf 882782497342144524) (lf 1745097) (lf 1745097)) (lf 3195157) (lf 11543150636)) (node (node (lf 1116998273120780440) (lf 8265123241897275113548) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332689952801) (lf 107756703186966) (lf 53332689952801) (lf 53332689952801)) (lf 3490145) (lf 125358553464916))) (node (node (node (lf 1207006484530044932) (lf 981879283881033772) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 179227241013314) (lf 16443179030) (lf 179227241013314) (lf 179227241013314)) (node (lf 958547) (lf 936857586492899398) (lf 958547) (lf 958547)) (lf 900814492534374444)) (node (node (lf 120956615032972) (lf 1117015860944044084) (lf 120956615032972) (lf 120956615032972)) (node (lf 1712209) (lf 96760244649992) (lf 1712209) (lf 1712209)) (lf 2007261) (lf 1035947770123173978)) (node (node (lf 11879702695) (lf 8486511185782886891584) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 882786895388655636) (lf 1794139) (lf 1794139)) (lf 3309873) (lf 13690830900)) (node (node (lf 69823350956087) (lf 8412697198885266473044) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 999903577189629974) (lf 7181492323) (lf 7181492323)) (lf 3391859) (lf 136354743648356))) (node (node (node (lf 1695879) (lf 9372062976718496792620) (lf 1695879) (lf 1695879)) (node (lf 1663051) (lf 1130517866014703642) (lf 1663051) (lf 1663051)) (lf 2056403) (lf 123154631229492)) (node (node (lf 53330676293657) (lf 7822338321638029361206) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107603027) (lf 108856349032456) (lf 6107603027) (lf 6107603027)) (lf 9445881521099733975230) (lf 119856968712216)) (node (node (lf 12953460909) (lf 9150503904843137646664) (lf 12953460909) (lf 12953460909)) (node (lf 9224362949183415074970) (lf 6494001592850987663380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440961) (lf 126456051843126)) (node (node (lf 106115691421881) (lf 8486511200076538052698) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 8191210137324945391642) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3416479) (lf 1035922479140732972))))) (node (node (node (node (node (lf 548869) (lf 7527091331768779194412) (lf 548869) (lf 548869)) (node (lf 141300197695665) (lf 1117012562409242714) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577781959) (lf 936839987327189024) (lf 16577781959) (lf 16577781959)) (lf 3359103)) (node (node (lf 14027202705) (lf 1035927976698888244) (lf 14027202705) (lf 14027202705)) (node (lf 120410416455883) (lf 138000118136864) (lf 120410416455883) (lf 120410416455883)) (lf 9224480056518695862450) (lf 864791193073483830)) (node (node (lf 11476983971) (lf 918834386655871030) (lf 11476983971) (lf 11476983971)) (node (lf 14295916691) (lf 765703198936973320) (lf 14295916691) (lf 14295916691)) (lf 17249067201) (lf 136349643374616)) (node (node (lf 3691421747) (lf 954873079279550536) (lf 3691421747) (lf 3691421747)) (node (lf 6241869901) (lf 8191102047635353419796) (lf 6241869901) (lf 6241869901)) (lf 3293511) (lf 112163071557696))) (node (node (node (lf 1335443) (lf 864785693569187884) (lf 1335443) (lf 1335443)) (node (lf 8338874188302428700867) (lf 137998104625160) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13355938164705535279146) (lf 855785095410728998) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1035911486239457304)) (node (node (lf 10182981044251920580612) (lf 1008916274136809524) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100344827939109294114947140) (lf 1103496269726875696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2040055) (lf 1144019867529101376)) (node (node (lf 819750800901554310) (lf 1144014369366818870) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832804037) (lf 936859778536783880) (lf 14832804037) (lf 14832804037)) (lf 3383707) (lf 7822338305145354944536)) (node (node (lf 1107989974287311026) (lf 9371981927318366765128) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101321435) (lf 7674737328758622568468) (lf 15101321435) (lf 15101321435)) (lf 3424597) (lf 136352864600136))) (node (node (node (lf 1368199) (lf 9150503889449974857772) (lf 1368199) (lf 1368199)) (node (lf 125908377182341) (lf 134700106694676) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114718383) (lf 891817192172601406) (lf 17114718383) (lf 17114718383)) (lf 14630871130)) (node (node (lf 12349284500) (lf 1035944469373550644) (lf 12349284500) (lf 12349284500)) (node (lf 990904631520952460) (lf 936825693675814920) (lf 990904631520952460) (lf 990904631520952460)) (lf 2039993) (lf 1008918476045942860)) (node (node (lf 3288702989) (lf 8265096213702441074752) (lf 3288702989) (lf 3288702989)) (node (lf 1843353) (lf 747674506507845644) (lf 1843353) (lf 1843353)) (lf 3195173) (lf 116559775957036)) (node (node (lf 172627486720026) (lf 8412724216084984234060) (lf 172627486720026) (lf 172627486720026)) (node (lf 1585320401323032608) (lf 936839987327189014) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3457381) (lf 123159932829786))) (node (node (node (lf 11610988677) (lf 1008900881645305900) (lf 11610988677) (lf 11610988677)) (node (lf 44535120453701) (lf 138002265882646) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 1071971072872398928) (lf 679987) (lf 679987)) (lf 1008900883591462956)) (node (node (lf 270363) (lf 139646433312820) (lf 270363) (lf 270363)) (node (lf 14027448521) (lf 114354578178056) (lf 14027448521) (lf 14027448521)) (lf 69826975227999) (lf 1117015861950873696)) (node (node (lf 16040452267) (lf 1035933474525855808) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 1071938082556788756) (lf 52232909905995) (lf 52232909905995)) (lf 3522869) (lf 15435874356)) (node (node (lf 140200686117039) (lf 1008922871877861460) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 1071964470836232214) (lf 15504007331) (lf 15504007331)) (lf 3375481) (lf 16643981418)))) (node (node (node (node (lf 1106053) (lf 8412535047308448284716) (lf 1106053) (lf 1106053)) (node (lf 1597507) (lf 1026943867457142880) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 104465953177632) (lf 15504023753) (lf 15504023753)) (lf 3506559)) (node (node (lf 1812111379) (lf 918839882200645684) (lf 1812111379) (lf 1812111379)) (node (lf 981897982156300426) (lf 138001460477984) (lf 981897982156300426) (lf 981897982156300426)) (lf 958517) (lf 954863185621057590)) (node (node (lf 15235113123) (lf 9150539923744552026166) (lf 15235113123) (lf 15235113123)) (node (lf 14698569923) (lf 111063023042568) (lf 14698569923) (lf 14698569923)) (lf 2105569) (lf 8412490000317058220056)) (node (node (lf 12282388627) (lf 981894677043822664) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 7231916391796985692180) (lf 15101305051) (lf 15101305051)) (lf 3195211) (lf 125357211287616))) (node (node (node (lf 1089541) (lf 7822320301741961707564) (lf 1089541) (lf 1089541)) (node (lf 46734412161093) (lf 16844505096) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742797) (lf 828759099868315690) (lf 7315742797) (lf 7315742797)) (lf 11543830572)) (node (node (lf 14295441557) (lf 1144024264971190324) (lf 14295441557) (lf 14295441557)) (node (lf 114912724082885) (lf 134703463465030) (lf 114912724082885) (lf 114912724082885)) (lf 17114783927) (lf 954873081494143048)) (node (node (lf 7181017131) (lf 8486403099391829803072) (lf 7181017131) (lf 7181017131)) (node (lf 1827027) (lf 666609712812425228) (lf 1827027) (lf 1827027)) (lf 3260681) (lf 8043735262827291246616)) (node (node (lf 106115288719513) (lf 8043735291414593568844) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967070927) (lf 855768595756695574) (lf 14967070927) (lf 14967070927)) (lf 3359067) (lf 123158993305676))) (node (node (node (lf 1155211) (lf 8412670155297269645356) (lf 1155211) (lf 1155211)) (node (lf 8412670170696942895236) (lf 137999044263958) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958065) (lf 1071961177267748926) (lf 1958065) (lf 1958065)) (lf 15436144742)) (node (node (lf 10403094669) (lf 1035947767908483124) (lf 10403094669) (lf 10403094669)) (node (lf 14966989007) (lf 101165002031112) (lf 14966989007) (lf 14966989007)) (lf 208914994790492) (lf 981901276059746388)) (node (node (lf 103915728511117) (lf 9371900858127027437632) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101239497) (lf 855785093665898508) (lf 15101239497) (lf 15101239497)) (lf 3227943) (lf 126455380754476)) (node (node (lf 12953559213) (lf 1026932872340865100) (lf 12953559213) (lf 12953559213)) (node (lf 17248821471) (lf 107764488110102) (lf 17248821471) (lf 17248821471)) (lf 3391851) (lf 139652607492186))) (node (node (node (lf 1187979) (lf 1026915280154820652) (lf 1187979) (lf 1187979)) (node (lf 1477224663142154308) (lf 138004682096662) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007251) (lf 7674737351848366751806) (lf 2007251) (lf 2007251)) (lf 94567328989228)) (node (node (lf 221207) (lf 8265006136212335362102) (lf 221207) (lf 221207)) (node (lf 123709085556881) (lf 101165404733448) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884563509310) (lf 1144050653854679160)) (node (node (lf 1450033) (lf 1144019866924957760) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625000986) (lf 101165002129428) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391803) (lf 105565330604086)) (node (node (lf 139650863194286) (lf 9150611997831264501844) (lf 139650863194286) (lf 139650863194286)) (node (lf 6778806341) (lf 999913472794427414) (lf 6778806341) (lf 6778806341)) (lf 3473785) (lf 864785690750517292)))) (node (node (node (node (lf 1597573) (lf 9371765739143089799212) (lf 1597573) (lf 1597573)) (node (lf 13356277955) (lf 1117015860944126048) (lf 13356277955) (lf 13356277955)) (node (lf 1876169) (lf 122058139484192) (lf 1876169) (lf 1876169)) (lf 819738704125280280)) (node (node (lf 5570256915) (lf 1026926274868150324) (lf 5570256915) (lf 5570256915)) (node (lf 44535388921925) (lf 134704133701664) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 1035927978913873974)) (node (node (lf 6778429445) (lf 9371927874227233570870) (lf 6778429445) (lf 6778429445)) (node (lf 46734814781461) (lf 882809985133166600) (lf 46734814781461) (lf 46734814781461)) (lf 3187075) (lf 8264961083723387158552)) (node (node (lf 1499191) (lf 1008916274808094792) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 891813891221798932) (lf 15101305045) (lf 15101305045)) (lf 3490125) (lf 139650862661696))) (node (node (node (lf 1409392645) (lf 900814490588217388) (lf 1409392645) (lf 1409392645)) (node (lf 117111478853827) (lf 16443179016) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315497005) (lf 999900283755282474) (lf 7315497005) (lf 7315497005)) (lf 12214919222)) (node (node (lf 1252030384833749010) (lf 1026932871938015284) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 112713566560397) (lf 1130514569895690302) (lf 112713566560397) (lf 112713566560397)) (lf 2039929) (lf 1008916277022687304)) (node (node (lf 95669055742090) (lf 8043699256020504772672) (lf 95669055742090) (lf 95669055742090)) (node (lf 2023623) (lf 76967961608204) (lf 2023623) (lf 2023623)) (lf 3195149) (lf 1026904285038542872)) (node (node (lf 136352328261814) (lf 954875278302806092) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621479630) (lf 91262015504406) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3318163) (lf 139651667968076))) (node (node (node (lf 1155085) (lf 8265123224305089069100) (lf 1155085) (lf 1155085)) (node (lf 179225227747394) (lf 137999849668630) (lf 179225227747394) (lf 179225227747394)) (node (lf 1712305) (lf 999906881764573252) (lf 1712305) (lf 1712305)) (lf 16644137080)) (node (node (lf 12684796045) (lf 1026943867054456884) (lf 12684796045) (lf 12684796045)) (node (lf 16040714439) (lf 84664140349448) (lf 16040714439) (lf 16040714439)) (lf 2105589) (lf 1117009264881107028)) (node (node (lf 103365704237196) (lf 9150566950839874437184) (lf 103365704237196) (lf 103365704237196)) (node (lf 15101141145) (lf 765693303332192276) (lf 15101141145) (lf 15101141145)) (lf 3178801) (lf 12214255668)) (node (node (lf 4362592311) (lf 1144026463994724428) (lf 4362592311) (lf 4362592311)) (node (lf 1859683) (lf 122058139484182) (lf 1859683) (lf 1859683)) (lf 3309935) (lf 136354475212896))) (node (node (node (lf 1433739) (lf 9371981911925203976236) (lf 1433739) (lf 1433739)) (node (lf 1646791) (lf 1130500273828397082) (lf 1646791) (lf 1646791)) (node (lf 2023635) (lf 8191291226307494019142) (lf 2023635) (lf 2023635)) (lf 112159514787892)) (node (node (lf 778263) (lf 7527172402059630149686) (lf 778263) (lf 778263)) (node (lf 15101206673) (lf 12348293128) (lf 15101206673) (lf 15101206673)) (lf 140203773386943) (lf 109961363914776)) (node (node (lf 11879702701) (lf 8412634141893413404744) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029675210) (lf 999880487445200916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3350935) (lf 119858981978166)) (node (node (lf 175926223028272) (lf 1144030862041235540) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 891797393312579610) (lf 1892455) (lf 1892455)) (lf 3219847) (lf 981879282806980652)))) (node (node (node (node (lf 1597575) (lf 8043645201829859950636) (lf 1597575) (lf 1597575)) (node (lf 13624729795) (lf 1144039658134257764) (lf 13624729795) (lf 13624729795)) (node (lf 59930565173323) (lf 999906875724562464) (lf 59930565173323) (lf 59930565173323)) (lf 954846692946640920)) (node (node (lf 12013756563) (lf 1144019866924613684) (lf 12013756563) (lf 12013756563)) (node (lf 59928551710789) (lf 1130512369261789222) (lf 59928551710789) (lf 59928551710789)) (lf 8523800679) (lf 1144014369970962486)) (node (node (lf 161635054829607) (lf 1026920777712959542) (lf 161635054829607) (lf 161635054829607)) (node (lf 102762974726246480931749908) (lf 909834881834975240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3318163) (lf 8412580072309605793816)) (node (node (lf 105015777091751) (lf 1026930673317609544) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810645) (lf 7305766418486741418004) (lf 1810645) (lf 1810645)) (lf 3277139) (lf 123158724870216))) (node (node (node (lf 10000375941) (lf 8265060173910305767468) (lf 10000375941) (lf 10000375941)) (node (lf 125907840344261) (lf 138002668584968) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114718439) (lf 882806693846089776) (lf 17114718439) (lf 17114718439)) (lf 13691314252)) (node (node (lf 18143619768329) (lf 1144026463994478644) (lf 18143619768329) (lf 18143619768329)) (node (lf 121509793800333) (lf 76967290437640) (lf 121509793800333) (lf 121509793800333)) (lf 25233924212) (lf 1117002667811340360)) (node (node (lf 3288703019) (lf 918839884214009920) (lf 3288703019) (lf 3288703019)) (node (lf 2040021) (lf 891789696731103244) (lf 2040021) (lf 2040021)) (lf 3277077) (lf 100067101294636)) (node (node (lf 136352328261784) (lf 8412697194487219961932) (lf 136352328261784) (lf 136352328261784)) (node (lf 53332555735073) (lf 108856349032470) (lf 53332555735073) (lf 53332555735073)) (lf 3514795) (lf 126458065109076))) (node (node (node (lf 1207006484530044932) (lf 9150566939844758159404) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 15503777987) (lf 134702925594646) (lf 15503777987) (lf 15503777987)) (node (lf 974947) (lf 999907981276201030) (lf 974947) (lf 974947)) (lf 900814492802809900)) (node (node (lf 120958896783508) (lf 1144037459110920244) (lf 120958896783508) (lf 120958896783508)) (node (lf 53331750395977) (lf 12348211208) (lf 53331750395977) (lf 53331750395977)) (lf 2007229) (lf 1035947770391609434)) (node (node (lf 12819243183) (lf 1008911876761583680) (lf 12819243183) (lf 12819243183)) (node (lf 52233044189259) (lf 891794094777614356) (lf 52233044189259) (lf 52233044189259)) (lf 3375413) (lf 14227767348)) (node (node (lf 8523341879) (lf 8486484175180238897236) (lf 8523341879) (lf 8523341879)) (node (lf 15504023779) (lf 891820483057057814) (lf 15504023779) (lf 15504023779)) (lf 3424627) (lf 139653278580836))) (node (node (node (lf 1695919) (lf 918834384642424884) (lf 1695919) (lf 1695919)) (node (lf 58829979623499) (lf 1130525562596212762) (lf 58829979623499) (lf 58829979623499)) (lf 2056371) (lf 125353654517812)) (node (node (lf 1335331) (lf 8043699250522946633782) (lf 1335331) (lf 1335331)) (node (lf 12470404363979179180050) (lf 111055640723464) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 9445881521099197104318) (lf 123155503644696)) (node (node (lf 11879686289) (lf 8043735289215570313288) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956382669815962) (lf 828753600833699860) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522881) (lf 12214681654)) (node (node (lf 106115691421873) (lf 9150593986731289870426) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007367) (lf 792724797103849504) (lf 15504007367) (lf 15504007367)) (lf 3441021) (lf 94565113954348))))) (node (node (node (node (node (lf 286739) (lf 7822239236948668891180) (lf 286739) (lf 286739)) (node (lf 1153027620231151800) (lf 1144034160576118874) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 101166478606368) (lf 15503777959) (lf 15503777959)) (lf 3383707)) (node (node (lf 114361021636748) (lf 1116992771199516724) (lf 114361021636748) (lf 114361021636748)) (node (lf 120410282221763) (lf 138000520839200) (lf 120410282221763) (lf 120410282221763)) (lf 991349) (lf 900819990092513334)) (node (node (lf 12013854883) (lf 9150503894947532996662) (lf 12013854883) (lf 12013854883)) (node (lf 1794259) (lf 104465953177608) (lf 1794259) (lf 1794259)) (lf 2105593) (lf 139648178307096)) (node (node (lf 434227) (lf 9150539933640156676168) (lf 434227) (lf 434227)) (node (lf 6510321749) (lf 8781397857995132813332) (lf 6510321749) (lf 6510321749)) (lf 3342663) (lf 116561118134336))) (node (node (node (lf 1597587) (lf 9150449846254446313516) (lf 1597587) (lf 1597587)) (node (lf 1613893) (lf 81371712356360) (lf 1613893) (lf 1613893)) (node (lf 13355929156955920744490) (lf 882806693175001126) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 83571944275992)) (node (node (lf 10268876947) (lf 1026930672914726964) (lf 10268876947) (lf 10268876947)) (node (lf 100344237589254090412032012) (lf 134702926594110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16712130743) (lf 918844284206678088)) (node (node (lf 1035923583015338118) (lf 9372062982216054931510) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832803989) (lf 999913472794427400) (lf 14832803989) (lf 14832803989)) (lf 3178761) (lf 8412634115505134338072)) (node (node (lf 1107986675685277862) (lf 1117002666804592712) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140202833862875) (lf 8191264177221939052564) (lf 140202833862875) (lf 140202833862875)) (lf 3473749) (lf 139651399532616))) (node (node (node (lf 1630343) (lf 9371864818334892130348) (lf 1630343) (lf 1630343)) (node (lf 8412670172896167502018) (lf 137998641578004) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1144045712428351662) (lf 909831590682116158) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 15033491552)) (node (node (lf 1269787) (lf 1117009263874179124) (lf 1269787) (lf 1269787)) (node (lf 990906280989720716) (lf 81365337014280) (lf 990906280989720716) (lf 990906280989720716)) (lf 2089211) (lf 112159515033676)) (node (node (lf 7315267629) (lf 8412670166292385923136) (lf 7315267629) (lf 7315267629)) (node (lf 2040009) (lf 891789696731185164) (lf 2040009) (lf 2040009)) (lf 3227941) (lf 119858310889516)) (node (node (lf 172627486654490) (lf 1008918473831350348) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101321437) (lf 909820588183601174) (lf 15101321437) (lf 15101321437)) (lf 3506533) (lf 125358956118106))) (node (node (node (lf 13758472325) (lf 9150593961442522431532) (lf 13758472325) (lf 13758472325)) (node (lf 40136939708425) (lf 134704133701654) (lf 40136939708425) (lf 40136939708425)) (node (lf 13651122103079349665842) (lf 1071978769453793374) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1008900883859898412)) (node (node (lf 270359) (lf 1144050653250650164) (lf 270359) (lf 270359)) (node (lf 15101206735) (lf 122052099096584) (lf 15101206735) (lf 15101206735)) (lf 69826438225983) (lf 1117015862219309152)) (node (node (lf 12819226791) (lf 9150620994035402981440) (lf 12819226791) (lf 12819226791)) (node (lf 52232909905947) (lf 8191048004439824875540) (lf 52232909905947) (lf 52232909905947)) (lf 3359031) (lf 868404)) (node (node (lf 140200551833775) (lf 9150593983432754987092) (lf 140200551833775) (lf 140200551833775)) (node (lf 1035953273856082082) (lf 936857579513495574) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408249) (lf 17046683754)))) (node (node (node (node (lf 1138821) (lf 8486322023603420708908) (lf 1138821) (lf 1138821)) (node (lf 5570601027) (lf 9371972933313251541088) (lf 5570601027) (lf 5570601027)) (node (lf 2040039) (lf 107764488110112) (lf 2040039) (lf 2040039)) (lf 3539327)) (node (node (lf 3422724115) (lf 954868679756480564) (lf 3422724115) (lf 3422724115)) (node (lf 981896882577490058) (lf 134703328296992) (lf 981896882577490058) (lf 981896882577490058)) (lf 2040053) (lf 954863185889493046)) (node (node (lf 1017911383730471075) (lf 9371900852629469298742) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14698569875) (lf 114361557975048) (lf 14698569875) (lf 14698569875)) (lf 2105537) (lf 774702705905336344)) (node (node (lf 100067571941522) (lf 9150566955237920948296) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853205) (lf 7305703368091958116372) (lf 14832853205) (lf 14832853205)) (lf 3293515) (lf 126456722931776))) (node (node (node (lf 872488965) (lf 8043681230626878980140) (lf 872488965) (lf 872488965)) (node (lf 55530505183301) (lf 137999044263944) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315742765) (lf 855785095679164458) (lf 7315742765) (lf 7315742765)) (lf 11543863340)) (node (node (lf 14295408773) (lf 954875276826345524) (lf 14295408773) (lf 14295408773)) (node (lf 121510062301387) (lf 114361558278224) (lf 121510062301387) (lf 121510062301387)) (lf 2023655) (lf 981894678989979720)) (node (node (lf 1342130966025822242) (lf 900825485704495168) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1728711) (lf 6124985642184786214924) (lf 1728711) (lf 1728711)) (lf 3293449) (lf 8412670144302153367576)) (node (node (lf 136902151184567) (lf 8265096220299510841420) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587355) (lf 891797393312530454) (lf 17114587355) (lf 17114587355)) (lf 3391835) (lf 125358016593996))) (node (node (node (lf 1269899) (lf 954857686116761644) (lf 1269899) (lf 1269899)) (node (lf 8412670172895966150788) (lf 16441933846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040730801) (lf 891820490707484740) (lf 16040730801) (lf 16040730801)) (lf 15436177510)) (node (node (lf 12684845205) (lf 119853881704500) (lf 12684845205) (lf 12684845205)) (node (lf 13893198023) (lf 909808493555515400) (lf 13893198023) (lf 13893198023)) (lf 2105595) (lf 981901276328181844)) (node (node (lf 103365905588394) (lf 8265123235300205346880) (lf 103365905588394) (lf 103365905588394)) (node (lf 15101239449) (lf 882806691430170636) (lf 15101239449) (lf 15101239449)) (lf 3309863) (lf 11543593004)) (node (node (lf 1581245) (lf 9150611993433217990732) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 108863999754262) (lf 141302345490641) (lf 141302345490641)) (lf 3441003) (lf 125359358771296))) (node (node (node (lf 1187975) (lf 9371972904725949218860) (lf 1187975) (lf 1187975)) (node (lf 1477224663142137864) (lf 137999044313114) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2007219) (lf 8191246189211708604484) (lf 2007219) (lf 2007219)) (lf 1116987274648551468)) (node (node (lf 516123) (lf 8486367065097252634678) (lf 516123) (lf 516123)) (node (lf 14027432081) (lf 999883785980035080) (lf 14027432081) (lf 14027432081)) (lf 1720444884026638398) (lf 94568200896536)) (node (node (lf 167130062790700) (lf 9372062987713613070400) (lf 167130062790700) (lf 167130062790700)) (node (lf 12765570287955624935450) (lf 891794094777696276) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3440955) (lf 109963377180726)) (node (node (lf 1144019871287656622) (lf 9371972926716181774420) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 13134604257418382426180) (lf 747682203089240090) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506553) (lf 900814488306352172)))) (node (node (node (node (lf 1138823) (lf 7379562415175108132908) (lf 1138823) (lf 1138823)) (node (lf 13624713411) (lf 1144037459111002208) (lf 13624713411) (lf 13624713411)) (node (lf 2040009) (lf 130854232637472) (lf 2040009) (lf 2040009)) (lf 864774700399067160)) (node (node (lf 10403094675) (lf 1035933474257109044) (lf 10403094675) (lf 10403094675)) (node (lf 59928820162635) (lf 134705073340448) (lf 59928820162635) (lf 59928820162635)) (lf 8523817079) (lf 100064887128118)) (node (node (lf 1315106069726642180) (lf 8412724203990356328502) (lf 1315106069726642180) (lf 1315106069726642180)) (node (lf 51132995510293) (lf 891817184522125320) (lf 51132995510293) (lf 51132995510293)) (lf 3195139) (lf 9150404799263056248856)) (node (node (lf 34638307581975) (lf 9150593976835685220424) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 909828289731313684) (lf 15101305037) (lf 15101305037)) (lf 3178833) (lf 112163608428616))) (node (node (node (lf 106501) (lf 9150485875051465343020) (lf 106501) (lf 106501)) (node (lf 117111747289283) (lf 16845832200) (lf 117111747289283) (lf 117111747289283)) (node (lf 1957999) (lf 1071957877793341482) (lf 1957999) (lf 1957999)) (lf 12886007872)) (node (node (lf 1253401) (lf 1035940071326974004) (lf 1253401) (lf 1253401)) (node (lf 121510062301381) (lf 1103496270666399806) (lf 121510062301381) (lf 121510062301381)) (lf 206716307161204) (lf 1026930675263766600)) (node (node (lf 94569476931722) (lf 8265060184905422045248) (lf 94569476931722) (lf 94569476931722)) (node (lf 135254830104774) (lf 747674506507763724) (lf 135254830104774) (lf 135254830104774)) (lf 3244301) (lf 9150611964845915668504)) (node (node (lf 1116998273120780440) (lf 9150539935839179931724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843297) (lf 96760244731926) (lf 1843297) (lf 1843297)) (lf 3408225) (lf 119860995244116))) (node (node (node (lf 147337511018500) (lf 8412697176895033917484) (lf 147337511018500) (lf 147337511018500)) (node (lf 1468229558448218178) (lf 138000118136854) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 17248690353) (lf 1071964475802632260) (lf 17248690353) (lf 17248690353)) (lf 94567328546860)) (node (node (lf 14832279693) (lf 1035951066443415604) (lf 14832279693) (lf 14832279693)) (node (lf 16040845519) (lf 2147663880) (lf 16040845519) (lf 16040845519)) (lf 2105565) (lf 1144030862645379156)) (node (node (lf 103365905588364) (lf 9371927879724791709760) (lf 103365905588364) (lf 103365905588364)) (node (lf 16711753881) (lf 792714901499068436) (lf 16711753881) (lf 16711753881)) (lf 3211569) (lf 12885426228)) (node (node (lf 532543) (lf 9372062994310682837068) (lf 532543) (lf 532543)) (node (lf 6913040483) (lf 891817184522125334) (lf 6913040483) (lf 6913040483)) (lf 3482023) (lf 139653010145376))) (node (node (node (lf 1695883) (lf 1116987273641803820) (lf 1695883) (lf 1695883)) (node (lf 1646789) (lf 1130512368456482842) (lf 1646789) (lf 1646789)) (lf 2023603) (lf 116557561364532)) (node (node (lf 778303) (lf 8412616117599299239990) (lf 778303) (lf 778303)) (node (lf 8265082710607389065360) (lf 104457765650440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445881521099734106334) (lf 112160387203096)) (node (node (lf 12953460911) (lf 8486421118188385828936) (lf 12953460911) (lf 12953460911)) (node (lf 9224371956933029675162) (lf 1071938082556870676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375425) (lf 123157516910646)) (node (node (lf 175926223028256) (lf 9372062998708729348180) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 999900282681540634) (lf 61029808136231) (lf 61029808136231)) (lf 3375485) (lf 1008900880973856812)))) (node (node (node (node (lf 1204363) (lf 8265006130714777223212) (lf 1204363) (lf 1204363)) (node (lf 14161600707) (lf 1117019159479009382) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 936857579513495584) (lf 61030076604459) (lf 61030076604459)) (lf 981868290710913048)) (node (node (lf 945853788618653843) (lf 918844280247222324) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 42336231399437) (lf 1130517866820010022) (lf 42336231399437) (lf 42336231399437)) (lf 8523800631) (lf 900825487650652224)) (node (node (lf 100617059360931) (lf 9371972910223507357750) (lf 100617059360931) (lf 100617059360931)) (node (lf 12544308438262509764628) (lf 936856480001851400) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326211) (lf 7527172385566955733016)) (node (node (lf 105015642841255) (lf 9150611991234194735176) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810637) (lf 7453367392674450538516) (lf 1810637) (lf 1810637)) (lf 3342675) (lf 125357748158536))) (node (node (node (lf 13221601413) (lf 8412634126500250615852) (lf 13221601413) (lf 13221601413)) (node (lf 125908377247941) (lf 134705073340424) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911055) (lf 909828291610361904) (lf 16040911055) (lf 16040911055)) (lf 14228185172)) (node (node (lf 18143619751945) (lf 981901273039798324) (lf 18143619751945) (lf 18143619751945)) (node (lf 990906280989769924) (lf 76967961526280) (lf 990906280989769924) (lf 990906280989769924)) (lf 2040055) (lf 1144024265575612488)) (node (node (lf 26941055131661) (lf 9150503900445091135552) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745049) (lf 909804095509020684) (lf 1745049) (lf 1745049)) (lf 3277079) (lf 105564659515436)) (node (node (lf 4228210715) (lf 981896876067078220) (lf 4228210715) (lf 4228210715)) (node (lf 1585320401457348688) (lf 114354578259990) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375461) (lf 14227947604))) (node (node (node (lf 11611021453) (lf 9371927868729675431980) (lf 11611021453) (lf 11611021453)) (node (lf 15503843527) (lf 138001460477974) (lf 15503843527) (lf 15503843527)) (node (lf 974931) (lf 1071965575314260038) (lf 974931) (lf 974931)) (lf 918828891312324652)) (node (node (lf 120958896783500) (lf 1117018059967332404) (lf 120958896783500) (lf 120958896783500)) (node (lf 184724396580940) (lf 107756703105032) (lf 184724396580940) (lf 184724396580940)) (lf 1810621) (lf 119856096428122)) (node (node (lf 16040468655) (lf 9150593972437638709312) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189211) (lf 909808493555531796) (lf 52233044189211) (lf 52233044189211)) (lf 3391797) (lf 14630469684)) (node (node (lf 1040447) (lf 9150566961834990714964) (lf 1040447) (lf 1040447)) (node (lf 15369789635) (lf 909834881834975254) (lf 15369789635) (lf 15369789635)) (lf 3473779) (lf 15435907174))) (node (node (node (lf 927837190414745734) (lf 954863182198259764) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1486237360156401730) (lf 1130534358689366042) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 1859795) (lf 9329000500)) (node (node (lf 319523) (lf 8265060179407863906358) (lf 319523) (lf 319523)) (node (lf 1745107) (lf 114354578259976) (lf 1745107) (lf 1745107)) (lf 17249067257) (lf 125354526933016)) (node (node (lf 12953460881) (lf 8265096218100487585864) (lf 12953460881) (lf 12953460881)) (node (lf 1810525) (lf 7010510426915794632724) (lf 1810525) (lf 1810525)) (lf 3547567) (lf 136351656640566)) (node (node (lf 106115691389105) (lf 9371954915616207143002) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 101166210138144) (lf 15504007335) (lf 15504007335)) (lf 3473789) (lf 1116987273641361452))))) (node (node (node (node (node (lf 548899) (lf 8043600165833586163756) (lf 548899) (lf 548899)) (node (lf 1153027620231151792) (lf 9372063002007264231514) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870067985174806694) (lf 891806189405683744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 1204243) (lf 1144014369366392884) (lf 1204243) (lf 1204243)) (node (lf 120410416439491) (lf 16443179040) (lf 120410416439491) (lf 120410416439491)) (lf 958565) (lf 900819990360948790)) (node (node (lf 15235080355) (lf 8265096208204882935862) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 107764488110088) (lf 1728707) (lf 1728707)) (lf 17249018081) (lf 774702702281457688)) (node (node (lf 450611) (lf 9371900862525073948744) (lf 450611) (lf 450611)) (node (lf 6510321741) (lf 828755799856988180) (lf 6510321741) (lf 6510321741)) (lf 3457353) (lf 119859653066816))) (node (node (node (lf 1597603) (lf 9371810775139363586092) (lf 1597603) (lf 1597603)) (node (lf 42336097181763) (lf 134700106678280) (lf 42336097181763) (lf 42336097181763)) (node (lf 13355938164155175485482) (lf 909828290939273254) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1116976279532273688)) (node (node (lf 14295408787) (lf 1035937872303685684) (lf 14295408787) (lf 14295408787)) (node (lf 100344827939107644646129676) (lf 134703329247300) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114783975) (lf 918844284475113544)) (node (node (lf 1035927981531652230) (lf 7822320312737077985344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295802005) (lf 1071978764487606280) (lf 14295802005) (lf 14295802005)) (lf 3211529) (lf 918817893981454360)) (node (node (lf 1107989974287311014) (lf 1144024264971468872) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 17114603743) (lf 8191291198819703324692) (lf 17114603743) (lf 17114603743)) (lf 3490133) (lf 116561923440716))) (node (node (node (lf 145137145552900) (lf 8043735273822407524396) (lf 145137145552900) (lf 145137145552900)) (node (lf 7822338331541218279556) (lf 137998641659924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105583) (lf 936853188446388286) (lf 2105583) (lf 2105583)) (lf 15301927012)) (node (node (lf 14698111123) (lf 1144030862041055284) (lf 14698111123) (lf 14698111123)) (node (lf 14027448523) (lf 81366008102920) (lf 14027448523) (lf 14027448523)) (lf 2056411) (lf 1117004867103031372)) (node (node (lf 97318390292621) (lf 954868681233039424) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646745) (lf 828755799320117260) (lf 1646745) (lf 1646745)) (lf 3260709) (lf 123156845821996)) (node (node (lf 172626681348122) (lf 9150593979034708475980) (lf 172626681348122) (lf 172626681348122)) (node (lf 123710025212113) (lf 936845484885409814) (lf 123710025212113) (lf 123710025212113)) (lf 3457383) (lf 14630600794))) (node (node (node (lf 13758734477) (lf 9371954890327439704108) (lf 13758734477) (lf 13758734477)) (node (lf 44535120453641) (lf 134705073340438) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 7305793463174249873470) (lf 2023669) (lf 2023669)) (lf 1026915282369413164)) (node (node (lf 516129) (lf 7822284278442500816950) (lf 516129) (lf 516129)) (node (lf 14027432137) (lf 130849265860616) (lf 14027432137) (lf 14027432137)) (lf 1720444884563640414) (lf 1117019160485757030)) (node (node (lf 16040452263) (lf 9371981922920320254016) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 765693303332274196) (lf 52232909840411) (lf 52232909840411)) (lf 3522871) (lf 16643981364)) (node (node (lf 105565935550638) (lf 9371954912317672259668) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 999907975236206614) (lf 1876069) (lf 1876069)) (lf 3424633) (lf 139654620758136)))) (node (node (node (node (lf 1204357) (lf 819749697295401004) (lf 1204357) (lf 1204357)) (node (lf 5033746499) (lf 9150621011627589025888) (lf 5033746499) (lf 5033746499)) (node (lf 1892553) (lf 108863999754272) (lf 1892553) (lf 1892553)) (lf 10201653272)) (node (node (lf 5570207763) (lf 981890277923356724) (lf 5570207763) (lf 5570207763)) (node (lf 981897982089117834) (lf 134703462531104) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007269) (lf 981884783653765174)) (node (node (lf 6778429475) (lf 8412697182392592056374) (lf 6778429475) (lf 6778429475)) (node (lf 1744981) (lf 122058139484168) (lf 1744981) (lf 1744981)) (lf 17248821441) (lf 9371720692151699734552)) (node (node (lf 3557187605) (lf 9371927884122838220872) (lf 3557187605) (lf 3557187605)) (node (lf 14832853197) (lf 855785094202769428) (lf 14832853197) (lf 14832853197)) (lf 3391821) (lf 12885770304))) (node (node (node (lf 1409359877) (lf 8265042159511796252716) (lf 1409359877) (lf 1409359877)) (node (lf 55531042054213) (lf 16441933832) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693645) (lf 882806693443436586) (lf 7315693645) (lf 7315693645)) (lf 1105972)) (node (node (lf 954846693886673028) (lf 981896874993221684) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 114912724082829) (lf 134704134553680) (lf 114912724082829) (lf 114912724082829)) (lf 16577781943) (lf 981894679258415176)) (node (node (lf 96218878664867) (lf 9150485886046581620800) (lf 96218878664867) (lf 96218878664867)) (node (lf 1827015) (lf 7231790286609372577804) (lf 1827015) (lf 1827015)) (lf 3326217) (lf 8412697165899917639704)) (node (node (lf 136902151184537) (lf 8412670172889455689804) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202699612367) (lf 936833390257324054) (lf 140202699612367) (lf 140202699612367)) (lf 3440987) (lf 13691076684))) (node (node (node (lf 1400971) (lf 9150539918246993887276) (lf 1400971) (lf 1400971)) (node (lf 8412670172896167501956) (lf 16844587030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2105553) (lf 909834889216999492) (lf 2105553) (lf 2105553)) (lf 1138794)) (node (node (lf 12684845197) (lf 1117012562409111604) (lf 12684845197) (lf 12684845197)) (node (lf 14966972619) (lf 999880487445102600) (lf 14966972619) (lf 14966972619)) (lf 2056413) (lf 1008922874092453972)) (node (node (lf 96768634470540) (lf 8412697187890150195264) (lf 96768634470540) (lf 96768634470540)) (node (lf 16711852233) (lf 999900281742016524) (lf 16711852233) (lf 16711852233)) (lf 3195179) (lf 136350985551916)) (node (node (lf 1548461) (lf 9371972922318135263308) (lf 1548461) (lf 1548461)) (node (lf 15101305041) (lf 111063023042582) (lf 15101305041) (lf 15101305041)) (lf 3457387) (lf 126458870415456))) (node (node (node (lf 1433745) (lf 1035922479409578028) (lf 1433745) (lf 1433745)) (node (lf 114912455614661) (lf 1130494776270176282) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056439) (lf 7674755369545411149892) (lf 2056439) (lf 2056439)) (lf 100064618266676)) (node (node (lf 778267) (lf 864791191127326774) (lf 778267) (lf 778267)) (node (lf 15101206729) (lf 91262015504392) (lf 15101206729) (lf 15101206729)) (lf 141304358756543) (lf 10200973336)) (node (node (lf 20401496108) (lf 7822338331533634011208) (lf 20401496108) (lf 20401496108)) (node (lf 12765561280206010400794) (lf 909808493555613716) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3473723) (lf 112162400469046)) (node (node (lf 139650796011694) (lf 9150621005030519259220) (lf 139650796011694) (lf 139650796011694)) (node (lf 15369789637) (lf 101165404782618) (lf 15369789637) (lf 15369789637)) (lf 3539321) (lf 918828887084269612)))) (node (node (node (node (lf 1204359) (lf 7527136367765052981292) (lf 1204359) (lf 1204359)) (node (lf 14161584323) (lf 9372063005305799114848) (lf 14161584323) (lf 14161584323)) (node (lf 136354878750920) (lf 891820483057057824) (lf 136354878750920) (lf 136354878750920)) (lf 900803497418096664)) (node (node (lf 12013707411) (lf 105560230330420) (lf 12013707411) (lf 12013707411)) (node (lf 44535388921869) (lf 138003608223776) (lf 44535388921869) (lf 44535388921869)) (lf 8121147495) (lf 1116992772206690358)) (node (node (lf 161631833481250) (lf 9150593966940080570422) (lf 161631833481250) (lf 161631833481250)) (node (lf 12544308438262509879364) (lf 936853181466918920) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3260675) (lf 8043645190834743672856)) (node (node (lf 11437512784544503578646) (lf 9371954905720602493000) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843421) (lf 936849887495585812) (lf 1843421) (lf 1843421)) (lf 3211601) (lf 116561655005256))) (node (node (node (lf 172037) (lf 7822338316140471222316) (lf 172037) (lf 172037)) (node (lf 125907840311491) (lf 138001863180296) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 7453340383171314171946) (lf 69826438324327) (lf 69826438324327)) (lf 13422878792)) (node (node (lf 18143619768341) (lf 112157300195380) (lf 18143619768341) (lf 18143619768341)) (node (lf 114912724033677) (lf 1103496271203270726) (lf 114912724033677) (lf 114912724033677)) (lf 206716307161204) (lf 1035937874518523976)) (node (node (lf 95668988559498) (lf 8412634137495366893632) (lf 95668988559498) (lf 95668988559498)) (node (lf 1843413) (lf 101164465176588) (lf 1843413) (lf 1843413)) (lf 3293453) (lf 9371972893730832941080)) (node (node (lf 136351858475160) (lf 9371900864724097204300) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690051105) (lf 12348293142) (lf 53332690051105) (lf 53332690051105)) (lf 3440993) (lf 123159530176596))) (node (node (node (lf 147339658502148) (lf 8486484153190006341676) (lf 147339658502148) (lf 147339658502148)) (node (lf 179227241021511) (lf 138000520839190) (lf 179227241021511) (lf 179227241021511)) (node (lf 140753461969072) (lf 909835988728627270) (lf 140753461969072) (lf 140753461969072)) (lf 819749699509993516)) (node (node (lf 103364428988556) (lf 123152416636980) (lf 103364428988556) (lf 103364428988556)) (node (lf 8781650092566125297862) (lf 91262015422472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105533) (lf 1008926172627337306)) (node (node (lf 11879702699) (lf 8412724209487914467392) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867118911640) (lf 101165002047508) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3244337) (lf 13422362676)) (node (node (lf 8523358271) (lf 8265123246295321624660) (lf 8523358271) (lf 8523358271)) (node (lf 7181475939) (lf 936853181466918934) (lf 7181475939) (lf 7181475939)) (lf 3359091) (lf 15301689444))) (node (node (node (lf 1433735) (lf 1144008871808679980) (lf 1433735) (lf 1433735)) (node (lf 1712329) (lf 1130514567479771162) (lf 1712329) (lf 1712329)) (lf 2056419) (lf 119856096297012)) (node (node (lf 4362346521) (lf 9150485880549023481910) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 107756703186952) (lf 1728595) (lf 1728595)) (lf 9445881521099734106302) (lf 116558433779736)) (node (node (lf 106114751766673) (lf 918844282260521032) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029609626) (lf 6272640663966070390804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408193) (lf 125356540198966)) (node (node (lf 175926222913568) (lf 8412724223781565628506) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 1071957876719599642) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391869) (lf 1026915279751774252)))) (node (node (node (node (lf 1335435) (lf 8412580083304722071596) (lf 1335435) (lf 1335435)) (node (lf 15235342531) (lf 9372063008604333998182) (lf 15235342531) (lf 15235342531)) (node (lf 13355938164705535475786) (lf 999907975236206624) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 1008889888475185176)) (node (node (lf 1220629) (lf 954873077803057204) (lf 1220629) (lf 1220629)) (node (lf 59928820162629) (lf 1103496269324222506) (lf 59928820162629) (lf 59928820162629)) (lf 7986798647) (lf 105562445267008)) (node (node (lf 127005875298467) (lf 9150620988537844842550) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916741) (lf 999906875724562440) (lf 14295916741) (lf 14295916741)) (lf 3449251) (lf 7822320290746845429784)) (node (node (lf 855785096552530086) (lf 1035937872572366920) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1826911) (lf 8191237155624174780436) (lf 1826911) (lf 1826911)) (lf 3375445) (lf 126457259802696))) (node (node (node (lf 13221666949) (lf 8486421102795223040044) (lf 13221666949) (lf 13221666949)) (node (lf 117111747289221) (lf 138003608223752) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911023) (lf 1071957878195994672) (lf 16040911023) (lf 16040911023)) (lf 14228217940)) (node (node (lf 1261025489527668744) (lf 1008922871206674484) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8117504253868195217548) (lf 882782497342062600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2105593) (lf 954875280517398604)) (node (node (lf 3020251149) (lf 9371864829330008408128) (lf 3020251149) (lf 3020251149)) (node (lf 1843401) (lf 936825693675896844) (lf 1843401) (lf 1843401)) (lf 3424537) (lf 109962706092076)) (node (node (lf 3422904347) (lf 9150566957436944203852) (lf 3422904347) (lf 3422904347)) (node (lf 1585320401457348640) (lf 882796790993436694) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391845) (lf 136353669906516))) (node (node (node (lf 13758505101) (lf 8412724198492798189612) (lf 13758505101) (lf 13758505101)) (node (lf 8486430125394151096454) (lf 134703328296982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974899) (lf 999910180299456586) (lf 974899) (lf 974899)) (lf 954857688331354156)) (node (node (lf 990895282450497676) (lf 1144039658134208564) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 184724396580936) (lf 108856348950536) (lf 184724396580936) (lf 184724396580936)) (lf 1153058959936684220) (lf 1144034161448697946)) (node (node (lf 11745452199) (lf 9371954901322555981888) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278171) (lf 936830091722407956) (lf 51133398278171) (lf 51133398278171)) (lf 3424565) (lf 15033172020)) (node (node (lf 106115691372719) (lf 9371927890719907987540) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 936856480001851414) (lf 15369789603) (lf 15369789603)) (lf 3506547) (lf 136354877866086))) (node (node (node (lf 11879456909) (lf 1008906378532012084) (lf 11879456909) (lf 11879456909)) (node (lf 1486246156249423938) (lf 134701314785312) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 1859763) (lf 136348502523956)) (node (node (lf 352291) (lf 8412634131997808754742) (lf 352291) (lf 352291)) (node (lf 14698586323) (lf 122052099178504) (lf 14698586323) (lf 14698586323)) (lf 2105599) (lf 126454038577176)) (node (node (lf 864788446912544912) (lf 8412670170690432434248) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321755) (lf 7231871355800711905300) (lf 6510321755) (lf 6510321755)) (lf 3162439) (lf 139650191573046)) (node (node (lf 141300197744825) (lf 8486529214475047567450) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911047) (lf 882796790993436704) (lf 16040911047) (lf 16040911047)) (lf 3506557) (lf 1144008871808237612))))))
set_option maxRecDepth 524288 in
private def p22417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14408d80c9004a0a3c1678a4e823703ec0288cf514ba34a426384c514de29cc08d8a7102c207ac0f7813703e2064c0138581051d046e67a8d2914e629bc26380fb194629d413c855508ee11bc08d8a6b080e321c095874b020233c4001851304ce29e208dca5d098a162a07dca5d098e03ec02680c900462a1408d820b14d5094e2e8853a841734a42aa8a55083a298a08dca5d19ea074426384c5086a05a40f581ef03e2064c52a8a57149e0b5412983b302360ed410581711539293e52780e501e62a5a527ca4f01d229a207dccf514ba34a42628a6f14e633e40278a9902c204dc09c81eb03de03ec67e4cf99a5229742628a770b1629c267accf914b933be16a8d0694bb297407880e7149d133e26884cf098e33ba53bcd2914ed33be02680c9002e0254559c07d00fe038254dccef0a49162e0b481ef032607ac0f881708b0301ec03a8137026603ec09c8cf48aff16042f9858a85170144145455382f601f216fc07d00960372129c44914d5046e262816903d607bc22281f103260fcc1ff855302362a6a105c2670afe05a416f82530416083c6938ab29a530314541457f898a11141f9857e9a4f131c692c051051d15fe12b82df8afe17c42ca82de9a0f13140b38d0699cf00b402c4aa180ba05520b8c17119cd29f609d8a8094ef155453b8a7c88f311bc23c83348aa70ffc550411b823605c62a981708bb317e42ec84648a6f14dc2a64d238062011a690c06702a5347e0ad81ee8b0b15cc2c24a8b809e2a2a68ec5290a6933062428cc09a37075c0f94d198c0e15ae2fc856a9a2f130c0dd45378b6614da686c5e70af12a2e081815f026d14662d9851894db056409144b7896e292e26585e50bf217da523c0c1040912e624284b8948b06dc10245ad8bf216b22f3c5e90bcd155626287e509a2133452281d103ae076c3c7877b040a06b40d587e30eca121424a8185148e29b42aa8a4b0e0129b60d687e3090a06ac38087651516332468b4a47898a1f9452281db0ef6134426681d103ae1e3c1028765030a06b43f18495090a06ac5278d190aab15540c84a45948a29b45488a4f148e343468cc701017228c2522cd1901ca2914525c0bd145529165258a91148912e625c82f90702179418c85a18bf2168268cc7011a1b346430385f90ad6343268cc4c70f8e13143f283490fc6332c1d083430fa1345e24580b70321345624581850321344e0c281c2951706b466087e294bb2a2c0728a5c9a230ba422b4d0f830e076c0e14d0d838606143b246038c0a180c6654a7794e2107453b4d0b85aa0eca548c09519b12a060b58a911501342606080da9a0f10042224a91952205a454c84c514aa07bc0f5819303e233ec6734a9182d62a0c66c8025009a131c3a68a6b1532133452a841d14c60a3c163845694c72a440728a629507341452580e3149d295654180e514a9152e2f0854a8a5317842944a8199fe294e52980e5150115a630285688aab332425b45338aaa14ca682c0e501d629b22a7c54f0aab15540b74d03805e011a675c5f30a65321e2638a6f14ee0fd46518a748b0711942658c870bad152666d84ea8a47148c30184ea8a37050c0b74513858e33aa001c5490a9a144c28d85250b06000c024410182020462675c04b098e33aa542c161026d295e54280e514ad340629985558be615522acc51b0ab129ee6808a7b01e6292a680c0eb01de29a2001c00304a933fe0b284d1099a131467f47f9886e1fe267fc1eb03de066c1044ce389a213342628ce299fb064c0f88cf499f7154c0b64cf982b6131423d846f03de07ac0fe81a499db33b42a44cf782ca069267ac16d0aa6045a679c5f10a9133c6268815499df17c42bf4ced8be2149229cc5f30a712a660278a9899d70abc1454c9b80a2326a674c6070b9717e42e54a9982c204ca535ca9901ca29aa673c101022d339619380ae99c708240f54ce1892a331c2744cdf893633762748cdb8c06148c2fac5f5099533662638cd7809a032263ec49518f9335603d83b28acf13140b481ea8a4313fc21d84f6820f14842b34105820a041c2414caf839a0e746574cd3997e331e3018523198d33460e6849109bd333e02f82c4999b125c25a4ccb892a13aa659ccb30ad133262f2855d8bf2157228fc5e70a3e15e40f94cc78bc612d2662c2d908ad330e0c480289983125425c4cbf893a13aa65ec0f903e91596302856499770ef42d085f90b6932e61cd84de996f096c11145db8bb611922d1c5e90b4532d626284a109ed16ae30285aa996718142f1455f8bd2157a658c17d02ea01f2657c05f01b9323e23b8469191d32b60e684de9957057c0984ca9877a329e2f385e90b6d32960078025048d328e02882cd04360a3a2a9c5490be2154a650c4c50a0614f60e584de8807174429e43fb84be0fec2018482993f01d403c8028993b132c2e085e90bf5326e167828e99330b5403e4c97872a0b021e6c39505890f1e1e683c709bd09be164804504de084c12f4c95899607cc2fb85f90aed324e1ce81cf09bd324623c846b191f0734646c39d09bd322e1c1827b085632261b484cb0b56321e30285f4990b17942dfc5f90b7d320e1ca84de99030e0c13d836e98ff0dfc1b54c7d896e13a42f18c7b8c0a180a25dc485097531e62428c77893212e2181c301060600a263ac18703a6070225ac4850969) (ReplayFast.packedGroup 6 0x6dc06b80dd05be027c055837d072219d468a85610ac6169c6dc86bf1b6e1b026dcc4851b7119d624286730cea19dc2198d40835f06bc0e68bce9b7310cc2654db785f20c626dac31905f21a3a211c12b084536b6028804d071a36b261bc3870bad2f16095827b178a30da610c09f01ad2f165e28195184136ce18c8db1832236be2b185a8979f012c00e800d009a2f3c06b4dad85fe0de26d5c04b009a03726d4c02d008d369e28184f89b4b072c6d1c04b009e054a6d0c42d0256071c210856f8b9215ba6cfc5dd0b860fb26cec6df03b61a3a67fccff08410dee028804d060a0eb41bd467d8caa10b433e41078932041a6c6c5631b19041e0cb84b5020e17ba34ac42d0d29366e1d0836a9b3301440268d97860a0de26cac04b009a0e5c06e4d93839605e41044d4185f235042eb4d639ac60c5a6c8c4dd0411363e24284b69b1b17bc25a415f82be040c0924d8b807a01a26c4c7b90f4e08b43cb4cdf885a10dc66f4d87885a04ac2fa85690381361626984cd0217042408584829b07073c6b3451181fa14426c0c20f07ea09626bfc49b09d1180e30185e2990b321425a4c6f845a09ec6374d7d890a292c63c425785a613d2024c2670092095a6bdc15b02fd35e62dc85f69aef013c0b0807c8ba317442934d75874e07a2299c3e1095e120a02cc1430a6601626b5c2cd1ad535ce5b0832f16b534de1c28d37077915e619b833f048d157e2af857899a7076c6694d71873a019c0704d6f8a12137a6b6c39309bd141624685049ad7086c12f4d698b761732127c06702a909161228013049d141628284de9acf02040344d65807a0acc10a82469ac7169c2fb4d618bca33026afc5a10b7e0fb423083169abb0bfc1944d5b83ae07126acc23d0651355e21685f50ae6108a6aac4b10669354e0c181d9032d35462ee85c90849353e11e83f09a9b0e8c1ba4d4b8ada157c68a4d498a16137a6a3c4b1034535162da83bc9a87169c2f684b49a83168c18c4d3f885a109269ec16103d534ee2f284b49a73143426f4d378b6a16dc2d085e70632117425a4d35815a0ca2699c3df07ba00a2698c319013e0382697c30506e9154e0b985529a5b0ba41e84bd987022f62695c443088201f417983d09a53110c03e4d0d9a1a07d2683c5e718f133fe2e485dc99fb17d40c28569038d33e60c281c68b5f16bc677c5e709692fe61eb842497b30be41b74bb182c207ba16fc39d195e073416f4bab89ba0af254dc38f06f10f361458d25042a0f32077ca9b01d603ba54dca9b175603cc5fc4a9b81e203b407a8bb081df03bc0768bd884ab0954024ca9b009133b61cb80e087570eac671c30506e532ae182838b07460dca2a7c13b0a9d052e0a584de843f12ac27a421d843e08742414c99872a0af2289c5131889321e10c8246984f0b2412f4bcf815e2a761cd80dc952f17042d78368950b110427a454b8a96045a53dc0fd1a4633b408b4a798402137a53bc4a90a020e9c27c4a7588a2137a539c5c114e30dfc2eb4a6f8a0613da536c39909bd1546261835688ab115426f412d81fe04b42a8811494d3073c0a94a638432092a527c389099528fe0b48c988c0b06140e0460185920bd20ffc1ff037517fe27984448be317c40f345fd889e137a2fdc13900d1160e0df85828bf3084c12f45f383d2079c25485f182d213d22f4c4a909e909c61098271049517862d583688bbf020415b80688a9f03fc2a7812c8bb7132c2bd81f48433086410b84828bab140425483a709e915462a285508ba717dc2dc83bc8ba333ac02a41a7896206a20cfc19f08ea069a1fdc04507f5173e0378ce28323122c0c8431d89120c7218dc48906350c662448318862f122418b43ed890e0fb22e0c5e90bb514fe2f4853e8b7717a42e0458f8bf2177a2c4c5f90b1d15162f085448a2317c4288457d8be216222bdc57d0af515c62be85708ac715f42b145b98b7616e22d8c5bb0b61169e2dd85a68b2716ec2c945c98baa173a2e3c5d50b8d16462ea85908b0f17542c345c38baa170a2cdc6050b3515ce30285c885f715cc17d45998ae616622d9c5b30ba514762e8851c8a2b17cc28a45438be6150a265c601099517de2ff84ca8bbf17dc26545dd8bfa132a2ebc5fb099511962ef84648b3b1774232459b8bae119217dc59d05f514762cd82fa8013147400445178a2e002228ac5150011144628880089477058409b4a39808629b2290c4c50a4128de0278caa80d3012c03441238086048a144c05105110a36028828c824b010c09241278086049a09bc04f026d04c602781308267013c0994135809e04d227dc4c509f513de26284f689eb131427a44f9898a13e21bac4c706e90dde263837686f3131c1bc4373898e0dca12fc04504bd0fc624783f086531244194437b898e0dea51ac0c9147d28c60648a3a945b032451c4a2b819228da511c0c91461162e0648a2a8b030324511454d8a02137a29dc1cb0299036622384de81af036426e80d68a330ecc18283788a27309c0ca8bce89a3002428c854c899f032451a405b8286016a147c2cb08ad082e0648a2c81f7020c165807c81932974064816501f6082c5418a4f059e133a105c0c9023733fc52e40fb94ba0324262816503de066c0f584d1099a082407d8a5d0192059454584cf0416293c16a8a6a81f703245458a7b19de29da064c4c701f6)) (q (ReplayFast.packedGroup 6 0x123c26f4cd195da1a4c0038c1f017a02ec6b94c1f808a2eec05c8b6c964f1b2425d4aed8d2609a40038261008a006c005860f067a2bb41258b2695db2bb41348045164f2f6c0728c1695db375c022804315da2f040728c0096330e3c6f14aed87de123c022801700322bb45dd8be706620cac24180e717aa06640c64aed891e011400b801901ca307c198832b14f6120c0c9818c95cf0bf41cc8d5895af1254273462589920df41c2861b05fa0ca411e862107da0f5c3124ad18c4e12ec2f2855d1a2a1842566c3711bc51a4e022800715f2001c02280e515bd15fe03382c4883303041938356800f0b6c1338cd10a1a111c13084ff15da377c20c80071bb910660218ad7077703945774007860a0d641dd8371000e2b9c20c8ae0877701dc0228b27066a0fd425884ad03da2c6434940079b82006c00583bb067a092c20480e5000e0fd458040078dce1b4400384ba87770d646e08357064e0eec5808afb0833083c6c0857f04f90eee1dd84190c2a189c3148a258976178c63d86a183ae332a20cc0f9016e1a843518a2515a22b3424a83f5041e09fc20c84b69bbf099c6ef8de795aa37960718ad29bbf03ac0728ae895db01e41d98ae51bc603ac5764cd199a23776131826715ba039457b4cd199a2098416c82671bba377c1d68de31bca2b540758ae89bcb099c0728de09bc7005c66b4de1802e038c66b8ad29bbb37746efcae501ca2bfa6eecdc10036002c125848f048e375c03c807707660e3c26f8ddd039a07aa6eecddd15b603c45824ddd80f20ecc19583570036002c12380c11bb60dc46b280d69bb70e3c54d80cf0581001e2f685b9000d33466688dd780f2131426383b3146933461918dd719a237046ecc33d037515862b084ba9baf099c6e94dd58a1a32b26e9cadb01ca2bca12acc4d1611001e1c283be8003001c000825486ab0d540574dd1815e2daa626c26704d23132319c0a1063906560ca86329b9f0e1418b4dcd8c5e028431e4dc19b8202d419d84c31b97371c5b5cb6b1b962b2c05b8ada9b972bcc5b5cb6b017602f45ab4b6b96d602e45db4dc7802e002c0574b73817202ec5b94acf95ca2bfc05b8ace96332b940ca8b189b830d243074dbd83b232fc0f9857b0c1935c60e78d709b731ac430b80f90d3936ce05d80bd16bd369e1c884de9b3b36bc68a4d41808a2f3458480bb181d33b626d81528007000c08c4c5d88fa12040864c558136025c06d4b4787220382542c0fd02310b4e169825e8b6713fc542458d80e201bc2ff4439895613da13fc27f087216cc2c64b39860e08842414b11871e0a0c1d54aad81f21ba668684ba8dc3073c06e8ced0dbf025466b46dd85a2088414446cf8bba172420f46c98bca16fc1f646c58876129c27a46b385fa1abe25884828cc310bc330453d8a1e14f2355c22f0d330f5c1f6469589620d1c33a469188ba117c6d9468f872e0f42343c4ab03c2369a33ac30506e635ac19a4661845a0fb232fc41f19d2139a154c5dd0b220aa232dc37f07420da232bc1cf00ce05422cfcc551622099462e401f9b4a00566ca8015003e194a290c4a70a41144e0e884f684eb0e14244818703b6361a0d7c143168d007e0d7807500d6012c010800d003e0cec343834504ea0bd412385130d9e1acc36b86c307020be41158317169a167c2d58369052e3142289c1af0a120d1400f833b0042003413a824700ea01ac17a8687039a12346dc865f0cae19d432e86c50a261b0232bc65b0d5e195c289c2f90a25197e32f86ab0d9a1afc32b82db06fe0ef42da8aad0b1d195e6468db48a270e14244804b009a17dc2d380d7013e0c6200fc6870d1e0e741cd837d039a06bc28484a3073e007c32b840d0a2613d422582088a2701cc02881ef0a261a4434a86610dbe367436686db0912337a34ac27b0d860e8436446918dc21b741d086e88d1f0734284848d1b72137a346c051009a1a261c88376857f0afc59f829316710afe14b829d17bd09d61ce8274803f01cc00f812284eb0144025868904ee09d415f468980a2012c010800d0822092c1614657802a06bc34c8d950cae1a3c343c3911b31195e19d86568ccb35e41df46578cae1a340e6869100ea01ac010800d068a1a1c332839d0d120bd4123867585b608ac628466589120dfc34a804b009a037c04f8d40802b36e43328675002931de1ca8dbc802b36543488c770029119623285a7062d0076025801d001a013405780de8ceb19946dc867518ef0e6c0e68dca8ceb005463b42df873a0b0200ac187090a01d40398015009601340e680dd01ae0b7c1be8391013e19d40c88563099636d621986c498ef1214025804d0d2a073463b868d070a17dc2d380dd01ae0e4404f8db498ef073454ec04b009a2a72332c65718ee199432f4dbb871636ea332c499039a36546e3866498ef195c1cd8485009601340e680df013e31dc32a85618bca157468a41af835e194c2b08da51b81372e2488d389b9336340c84dc18cae12640e68d951b82199432f8dc7870a12d42f285a10096013406e80d70722027c6db86609b8b10ac3354dc3830606426e0c04b009a0e6c06f80ab036d36560e68d948ac306bc2b0865298fb12140ed8c7c9b7f18c408886489b7b014402582e9058136ee028804d074a0dda6dcc073098a07bc52e46c5885a1b122b0c1cd00ea01cc00a804b009a) (q (ReplayFast.packedGroup 6 0x2c00c82d904d22d3c12583e701fa045409c813b0262301a002c0bf079e00bc1308045008602f40fc80e501ce2f345e08be504d2001c6818bdb0a4a149c29784c319e614e42cc8af9061e028c002808d022e041c371834d0c4d2be600d800b1612091a003c3b5000d2bae1918246878f001c32241f9879e02fc130807900ee01b402280e501c6039c0748bcd175a2f545f383c71bc607e40f583a5019e0bd41488aea878f039402280e917ce038c5d68a61145a0f1c0228a61145a098403c806d05ea2c642fe4af7857217f2575c0bd005e0114023852719d6015c0728b3a840701dc036820302fd0f3e0228adf01ca2be2003c3b9000d0e4e00d800b07260f3a563c47d065114fe1cc847985fa0ca215ac04515ee2bf41318af8817f14fc05f8b5916da2b1c23c8aeb05692db65ac853f15e52d9656e8b6384c62b8a23cc39f008a11e2575c017001612445758a268a7f14fc05f80e9019201145b68c0f151e0ad25b0c39d06512d6607480be965b0e5c1ab42b58986030400b800b056a02ba53cc4a90c5119a62f584ba8a7f29e41338265017e14fc13080f301922f2c5ef8b590182130c52f82e906ae0c943344a7984ce099429f80bf04c201e40368045165a29e4060834305ea37a2596c0f316b129e605f826704ca14fc1308a7901e62f7a53cc07900da2d8417a453f8a7e005c0058b2d14f12d4e07480f315a92d462bd81f294f302fc07980e916a1052e03b806d040605fc228814a8407080c53c4b2f839e3562584c29105b92b4607e8116959704ac63a4ac3808a28f623e8471066914fe51e82610036002c561824b044a2b2c208863d0ca2191425d83850a7d2b2e1a18dc6947b28f405f4ac3817e0c9c51ec0f316ad28d65658b9304ce2e5a23ac475066919061fa8a848c07050c6688ce68833180c66043cf872a091a1e2cd8d1b850abe00d800b0922123c12540bf817e0abc56883c507920f3c5878a35147a37542618418878b2b441578b09078a2c94587826301822d4c58f43c5855e02fc5688b09078a0f2c56182630c8203046e946418c822d4c5834641802e002c672864094fb29f452a4641964628ac26f84c30c812c8e00b800b092202ba561cad1055e02fc5978b0c853b2c8c14e8ac296132b4405f8b09055d2cc61c08db6961301145848b2f81822d82568c0bf055e2b4419b826504d208940228b3107922cbc62d4b31808a005c0058aeb1bd12b4605f82af15a20f245988b6301822d945b3c0e517a12d96022826701ca2f325b1c2af017e2d8619b8dc696bf363468a4b31808a2d3c5988b5b9822099c6074b4f982e099c60c4ad195a2306c5a78b53864e371a5a7c0c118252cc61938b2e95a3011400b800b15a231b462d8b2d864e2bae06080ae95a32b44130826715d60cdc5968c53165f03046e34b2d8036002c1238291056e371c0608ddd169d2bae0728bea95a3005c00580b519ca011456882671ae52b465688bdf01763062568c3c917c202ec60d4ac58812092a331c1cf0cc529262f2855d1b850abe157804516b603945b6453f8bca168418e40bf817e1912157c0bf0c8a14fc13282670086006c00582af174e2e0c5b08b9f0af22dcc1558d2319562e9401880fd0a4e378c1078b6501221452157c3c9055d16de6f180d684d712d42cd85e2817f0ed413580bf0a7f2b140728ac6817f0ed405f42b5864a37540dd40bf84d6001c6e082b5078216dc2f3853f017e14dc0608af28a6f12ec3134419818206ea15ac26104d60ad46eb8dc10a6e03041ab8491064a10642fe453781ca2b6a20cc0cd039a06ec0718aea856b001c15a420188a2137c10081ba856b0394571426b800e09846e08ad104d610640608357064a14dc1328a49165a0ad45ef4b2d8922375c6e08668949337040608357064a124420c8dd7183217f45dc80cd0cdb03ac5f845379b8203041ab83250a6e011460e8dc101820d5c19284911bae01142fe8bbb019a03ac5f945378922375c6e085370cd317f4320c1cd037514de0228be5056b02ec30742ad839634e213fc3d507d909ae00382611b8201e4036804504fe2e8c17a80451746114c5c682ad04d6137415c8b3102aa050c33642ad808a0ad45ad426b8ca212ec2f585ed0b0e16e413583bd044a0e141bf863d1aba190213fc00704c2375c13282ad04fe2d7c6e08651056b12ec2f685b901ca0f02157cb5f01ca2dc2156c01b00161244247824b149109fe03c806d05ea112415a804316fe2e841fa829100ee00641568b9d041e09fc20e813717110ab60218b7f08a62e2c148807700320ab415785fd165e073c0988b89027a040429b8ce6856b0a4422982ab056e0ad42fe8669039e2d4a334c04316f22cb40e7866896bb03945f6466980862e145c08077003204c45bb813d083a19a25a9cb5316c603945ba4b5396a62dbc0728b5c96a70fd403b8019041e09fc20e813116a603945b34ad1800e098403c807700da0114021801915a22e5c5c98b7b05ea09941488b91055611245ca8b99041e0fd413f841d026e2e1a568c2611b822b4405a8d4104ca0d5c1938aed979602ec6064ad19b822bb45684de998b234de1328c5095db0cf40038dc10ca234dc31e4007808a001c5768ddf979a03946074ddd805a015c668c5350a52011a576c69304d2001c1308dc1008a2bb466884191ae72f6c05d8c169ab3) (ReplayFast.packedGroup 6 0x1e410082b309be2fa41078d030a4a15f413e80e701d20d645eb8beb09de0eca02bc26104ca0abc05e8267005e162c03c806d0086006c00582f504022f0c123824906460f9c53a8bc701fa348c2938ceb0a8607e408a85fb167d00ce00382590112001405f809f04c201e4036801b001600cc02b82f50402091c19180e080af02fc0198007013e01561ce80e080670224003825900660f1c57140339452162c130807900da2bdc17a400784b20224002826100f201b4003822504ca2d9456a82f50066033c6f2403395aa137416180e315a62d4c6f1837115c9001e08082590112162c00280bf04c201e4036805515aa2b740038ae305ea0aec14882ab15762b84019820f00ae14c42be827d06b23782003c0890202016456c800704da2aea003c0070286198a02cc4dd09b6162c301405589ba136c2c5809f005e099c02c8bbd1b66348c292852719d6022c5e3814b04062cfc09c8054811733cc0218bc301fa046412881f9167e033c5d7808b0a210166017858b04c201e403682f505220ad415d82dd1666114c02c8bb485bb09842c582bb00f201b417a8291089202f40178043008e14942938cf319d6015c59a864116810ad60218bb9177e02f42248be31a060fd42928cf315090abe1578a5e84db033c6f34259817e0d0c30783371b9908065b2826504ce2f7a044c005008a0224100826504b203945a7425984b202fc0448101013e098403c806d04da0bd429f855084db0804002826501120f2407280f3183508060448259017e040404f826d05ba080405f808904da02dc15a43bb84c62c9216ec09f04c2130c046835684db022412c8101017e09841368551013e0232158c39b065109b612c826d0682189a136c2590112001419b861b097617942d0826d04c60e4c30e83a301e62c7a136c259097617ac2c385e304da0ac4314849518f603cc07884ea8563096419b861b045e188404483a715860fc2044c0e504c2006c00583bb158a0cdc05f810104b2022415884c305ba329c29b43bb8202130c044822504b2001405f801b00160ac43138623092e12d42f285eb0bda16842c385b904da0b7419b85790b32186c1558cab0c3a0e4e1c082f9062d0b7630f80f307810ac65118261013e01e4036804301722bbc57e82bb08a62af4578803304020bd414883ba84030f240798ace82db17940a4c38105f214a208bccc709cd0226072800504ce09841578259017e0404100814914462af4261822702962bc408b829105662bec107800504ce010c57780bf011200dc288859501e61a4c16e411780862bbc036801b0016092403483e7027200dc07e81150a8215146798557022e05b40c981f1036905261008005017e006c0058579006e099c55e82b315f6083c1488261055e0e4c0448a23076a142c16e84df0292165a100c00504b202fc044810100660ac4100832304c2006c0058a23098614541e582488a2b014c16c82c0840302fc002810104b20ac4191803304ce098415780790036349c28a82910986080402c8af08a2b098400d80791a4e02fc002810104b20ac419180330112002c124833b07970f9c1338261055e010c577820115e203f40a181150a5e15021ddc0fd00b614d4058854a8563014c13382d904c2006c0058247077614e415883cb0a290ac6158809f07a20e8c2db453984c215421ddc2610036002c12382d9073a006c00582c1048d096629c825900860eea12cc005017e14e433680e504b10fce28f84ba84b3022403c807715f6083c01b80fd0012161407980f11b02096457f8af516020fcc2ff4acd9af20f0a371c33d048d19b629c80e501e603ac57f8acd15d118ee2358467066914560798afe829314540a480ff008603f4581414980ee00640a481308c4b0e741614603839e080a29cc00504c2099431280e50a72032415d8a8d00f201b40798c1b07920bd415c85fd019e19b229cc0e50c4a001413280bf005e02d413080430a722ffc5a1863b0522114c3018bfa8a73001405f80b50a7118ee03c806d0036002c17a834d048d14e601780890a710aee15782ba8c4b001405f80b501ca1666133802f0112010c601853981fa348c292852f99e6144412881188a53168418b447989fe137a080c0bf013e2dac0808dd2857701e4036800b056e0bd46c1850b0726137a113c01b00160aec5754101817e00bc023822702010f3e6328c5f083a30ca113c227000a099c114cb671821089e05f809f018609842938ceb000a099c132802f00f201b411482f50c3e0a4415b83cf044e0e7c6e085370bca17b42df85b90c4a0ef21e7c057166d08a61e48227176e03a45e9422781ca03cc6094101800a09940218c2504ce314429685590a4a33cc03b804500321124229859f18760fd40b78101027204c461741f982860152046c39b08f100161e780bf008a0014607808d181207e4113806d008a2a3c516826100f2052c31d839705ea191416d8c1c844f01145478a2d073a052a0fcc045177602240218c01013e307c01782610036002c5a281f90a6a015c1488d2301fa149c28a8539044e028c60b830f048d07e604f8c1f0a52348a046c0bf000a0f3c0228bbb0112027c60f80431802340c29285270a8614e4675802f04c2028c187808d183a07e460b82290a2107e6022801b0016091c14882b700ae2d12046c043008a300413080770036)))) (q (q (ReplayFast.packedGroup 6 0x2d12668c3910a09333e1158b0099930e742824cc7870e0e144564cbf8b1e181c2764cb5859e0a22653c39f0779327606280da98e702845984c2f97e6149a60cc5ad185d26e61cf84f883ef03e40fb49ab937226aa2c8c2f904560b6c2c8839304f6168460c8d4498e30be413d859184560b6c18b82a30b221692628c49918a1317e1cf82a49207240c219842b101d240e481842d100531466a18392987732a425a4c11982210cc215884c982326cc21688369397272c60887fa93af0be464049ab93ae0e1c1bf89aa93af26b41c189d6829305245f94c3388ba2c025f9cbf3085610b441c4c2f85f2366a41dcc2f085610b441d4c2f938a10cc4314535873a019429a4c25870a0e044fd4c1f93f60be44f24b4f8702253246bc8d711b623645a781168c2f001430b4c1d80be359415b82d785ae01f2490c4950932125c4904c1b87ba0fc260cc8e30742233260bc3b31585304621988b695ab2b541614c09870620ea603c5f50b563202601c48f08f1300611e8bff842a0a225fdcbfb085610b44224bfb90ee10cc4e94bf997f210ac216884297f321d421989d097e7216421989bc8dc30bdc23186e086b7330429385e318f60d6c5ba4bf18866149a370c6e106512fb624c85ae90df00cc4374b4589fa2d125f5c09f0a7d2f9e24b8d8e97c710bc6c74b2598e231cc1328b2497c310c40194bd7870e0dfc4dd4bd582221d1a5e8c4af07c6120a5e6c1110e9d2f1e2428524978714343474bbf977e0dfc1c389c0978324541bf890e977f27241c189fc977b0b6c1de4bbb977624d41c1894c97770dfc1c389329773270c1c189f6975f04443a24bad885a215240fc429103d1cd619e873493b728341c389ce9363276c1c189b0974f10dc59f8ce91afd2e964ef8383136d2e8e2158429135d2e86423837f10912e7e245858e8a3f147c25a4b9d892e12da5ccc43502d6115a5cbcca919812e562148c850d312e4e218858e971b044439e4b8b85da2e261ce8cce970f0e041c489ba970b327434c4b8387020e24457431981420c625c0c3df07e12dfe217823116012dee117831696f30e041c489c08bf717ec59f4b77892e16ba5bac4370936139a5b9c2f9160109ae0c1826a96e308c46af49b987020e241c289b896df0e041c289fc96db0284294481f885a207a5b3cdb106392d96214842d0fed220e24b888296b312542d74acd81f22b325a9c4af03492c062448d6291372c0444d47f98ff21ffa5a7c8db086e23525a2c4a109e91b3e21a86ce9687088459a828896830b6421a8456907b10a441e4b3580f601c459a4b3f87b210dc20f49cb885a10ac3f745bb8bae16ec02b4083810605fa420c9cb086210bc42049cb90d610cc4e5483d885a10ac41e4b3b813e14a259bc47306e92cd60bf8af8966715f4203422184422c6610a83f096130fc42098246960705ac0a645298d2214a2580c43711292bfe215842913852bf6215842913992bee6af8d6095f30b1c168845695eb0b1c1444aef885e00ca2d7c48b096d0b3621585ae8437086c166828895d71d8c3b48765086e35fa574c91318f2281a572c2f90cb52b8e00286b095c30f5c21486ce95a713145694ad59a4a0b841624ad38952120a11fc399047e34d22a8c1cb0aa12b3e2e685bb0d312376242848711b9150e0e98542958b001435e46bb800a1aea55ec0050d392aee0ec85428d73001435c4a85890a122c33f4a6f818a33e2525c025002602ba524c48f00ce073c1ce84df146f11440aa46e1813e064211dc23b07811b2605081908d8b028425c46b388522fe2355c67109751a4e24e81d909d119c61ce85e50b4234c2336c50309e9198e25684068cb70f6424b826a884f0f6424d84268c83075c6608cb30c09187e2d385c48c0734546648cc08bff0b440b185fe84b310d412c45ff826e009c6924529896a17942ae85a10a5117ee24a8cef0b9917462f284ba8b9f130c57945b7886e167a2d7c3d91aa1166617c865b092a16ba2cbc309090516561848d548b0f357c2f24585861202722bfc50b07a115f623384de8af3006403b81368aaf05dc0aa4551891a35ba2a0cca70975109e2a083d9086e109a2a5ca4918f115162e4860909d1150e6868c788a8317042e64539890a1224462453782f207e229ac241058914c600286708a5f001435445298632118c0c84527892a12da292ca4b0975145624a8499110d144615a8dd489df0e5c370405b893a334a01ac03500b50f2e21486aa878f124435943c1873a15fa191c50d1b250b760ec8cbe857701fc2e742b5802e3364541426d8a0609b202cc3fd00b10abe2198dc4854b13fc362427d89fa32d2136c1e1087109660e8843884a305640934227895229ba001c481034900060008002843f0b5427983b2841f0eb46974203846208bc3ca414b805a052a100c3e30051045e24a811683f3143422b4103820628da0a5c5d1008d04660f5821f03cd04061678371076502fe1cb81cf1a91022e0e680898a06081202cc47108d211dc23e810502b2049202bc42f07d900ce24b83d50d9212d2003c38705490016044800504b2001c0198ad504c201e4036826700ae0bd45de405784c20994157858b073a17f41338bbc8067001c12c8089000a02fc04f803300ae015402b826100b2089c15c820080b3098413282af0b1617f4148826104ca0abc05e82670b16) (q (ReplayFast.packedGroup 6 0x275450f8a1711ca0f64215838709163542000c1cf091e000408c8d4905af06ec2674119823215d400081cf0736123c0dd84cf14e904be07c838711d904660e7814d0af2057c094857504720e6c000803d00ce2fd402e804b091e0fbc08c807b025e058412f82f5060600a452e8c55078e06ec241833117a6381448f4119839e0e6c02e806705ae113c2fe82f514ba0b2c08c42d7839e053422b81370af2017402582fd05ae361249fc1db11e10b5e199833105ad247e701856d177923b616d83c2806330a462d803118c915d6000803d00ce073c2478247004e2cb40ee814d06ae04dc6a4816114b907760b98451024a33d426f4001867a073c000814d02e605ac01e806717ea123c1238027024a114c2288cf51a92137c1c8837d007a019c12382130036017402581dd073e0b5a0eec225131e15d448b81dd08311b8e4ad843712b115d64c78a2503ae07cc2bb85750b4231ec48f4001807a019c000807b026e009c3714897912e183408b8185113118360c2860c8b4725b449f895f12d608662428387085612da000c33d02be051c094803d00ce2fd402e81cf044a123c1238ca5004e084c10b813702c229746a482f508ae1354574800106f237dc062839f066208640c085a3112d235e08b841903b6226e477843711d9225e04c8969113225744b2893d09162dd41c3842b19b5026666080990bc9183644d88968b4704a40e4c1810392235c68c8641141e10dc50941c98392331c1c283870c8226d20e4ca2503ae07242b685710b46183448fc4eb08ba126c18b89ee813315ac0e3400199ae0ecc48f80991aaa06cc4b38c6309ca000462140998132342467e491f923e37ea631cc6309ca311a48fcd55123e06cc6114dfb9aaa342448f8cfd9852316c018c3f500612ba6033812900a62ba41bc8df7018a0e7c46d49c985b60aa246dc8db1392279e1c28387136d272670389c9097628844fa89d511ca10ac2448cfc939317942f6856b0b1216e46f483bd054f0a9c16d842b134d236e50a89e71392236c21584891bf5381e7038a2113ea2754472842b1c1312241c28cfc9c0f121425d85e50bda15ac2dc8de9070e0ef414a82db19fa22aa6f4ccf911752ba61d9816d1aaa26ac48685e51bd22ba451089a913ea275450b8c71885631c2702cc231896039c60a4c2389ca310c623800198462c141fa800097a72f4c0728c129c07179c6f487e69c0331d467c88869beb075c5564d3d864e036a5fac1cf1bea123c0b18137004e34f452e8bf5048d12e63f387c10fc21f2c3b487050142125c25c4df189620c240c5848297eb0e6c06c4bbd97ea1e4a48bc9ab122e25724fec8d9119e0e846f849c1896206924c7c98f097626a450389f513aa32ec50b498f8bca17b42d085b9131e0e4c4c389b7177a279a4c7c9fd1382263c1de4dff80ce0b7a4b3c91f12cd37ce2458cfc923f244c27486070ad637cc63a890a89d31a4c274849b123d37ce2b585a1072631d448844e983ae13a2489c1d719c124362b585a112260e4c63a890c922731d44894917922e37ca4b3c099122e25566ff88e9998217942d0839318fa23a20b6c96d12ce252c4aa816d199931860eb81c09893063410c4bf598ea1dfa076c03f015d012662480ed17e900c65878c5b18c200c40244dff98fa239a68cc1d703823464276491792a60e844ae409993560262482c911120a242c47b8cbb122d026608b8df312b9025e04b8099090537f60c581a09bf70e2467e4df999ae035a6fbc39106e5088e18382229beb112c0a64df3927a254c4a48cbb125d37c66f88df3022e22a446288b91976233a6f9c8ab11a222ec65d88c69be3236408b88da9bdf0cc42414ded83ae35fa6f5c49712cd35261cb8d489bcf017406e4ce580fa01742774c57861a0dd25efc05d02a12e960ec8ce096f32de45d24281992e0f341408c9a97b70be41c08ce495bb2f7c56e826717b523361eb8660916f23346f388b6989f22ec1c188d0987b001432c4c31825230c2000c267000130c613c84249617315c5858c3d189e30c4132813b1069107e1eb841e9bd3248425a4de7870612da6f2c15b03d9378e0ec81f29ba708c46e94de1874e0a92672cce50be937766ee8381070626d26eec9dd071226fa6ebc39f0afd374e11789789b8f08c46e34dcd875213ea6e3c22f12e134ae28083971a5613d26e2c3a1077d36ce1ec84209b6314341034a458742291265bc235196d36be2868cb10411364e6c98850980f0e0c603420187c20802665c4871b5d291628685e318f6332c0e88a449b5f10c42934d9b870a1ed26c9c85d05f212143ff826b102536361c284870a49360e17c826a9b0313fc27c4d7989fe13da334c5c30cd110e627f8438959f2b3c6a0426b893209aa6b9c42910b12136218842910990c6e6d7831a8bc317842de4b6f96de279a6b7c7ab07061f0a6b1c06500a91b260c186c89abf04443a849df870a0dfc4ef4d4587aa17624c7c2db131d2e861c28ba08a8b15146a04d43886e20826a0c3d7084134d611783929a6332f42afc55f03210a8e13d82a2908320f44204d0d81422d9a681c435073e2d12679c163044d33be242852686b70d6c2fd4ceb84f2089415e4ce9881227ba672c5ab06d5199607c8664997708ac16d8cbb072532060508db116612b3616d8acc86db09ec640836d08c2334e1cf841f086a) (ReplayFast.packedGroup 6 0x1e8c3d8848b086620761c38acc899b33042f2856b099a1dac3aa81db0c09133663a86410ea5047609c881c806300041128053023a07a40d98031047a0514266890d82da23c60ed81d70ed513360008031047a04e46c5806f026505163ea87690f4a1ecc2458433099900c608e81b303d200041128031028a05b43fdc7fb03ae23a4478895d04ea25a23fdc65f073e13944af87fa82db30b409d8c38828b051449289f512da239450b8a2103a612241c281831b0d05161ab8139036600f41128145048e0e740b68d970196030a0b6c921096a1794242887502da12dc0a0890c828b248425a85e5090a08dc5fd87c10faa0e142c74031823a06cc0f483ef000204e410b82250252247c018877d0f7e1f4c3b381db09120e143028c390ae205142654031827204d408480270366057c094891f03d22974247803112be0c146f7403183d21fec21a813300f6097c1d98c2300611fee4898954823b0474025803d000204e411e8d8b00da0fbc11c86b114ba1fea4acc1851b0d236e17f8df6899b0e1c4e4411d899a04740b281ea823b2974000811d0999159e0eb8784879f12540eb86410276147a08ec04b007a010c09c8567024e091c1f78225091e12c41e7848300520bdc1958305065a047418f88db12b233a44f889e5118a277424d83d9085a122c0c28a7292b330944a6cb01085a1f8a474c1d71291236e112804b11ae10d460e469d89ca1a740eb86e28d3b31fc34e48d7897617942d08ce1022e235c3db839303ae253246bc3a10d3b373c0eb8940863f21d434e8a21063e27d234ec48509761a742f2487593be2dba34ec5a1062e163c21689f28acf009c11b812500de362a266c69d000204e410b84cd007a1ac4034823707de012c247860b1532165a266c4cd0ace115a358c06f03d51a760e480008c1714bc5628a85000a1a7435b86b10d720e140eb8cde863f10b458041c9807a012c0d381c9046e15e409341c98302120409c803d044a014c6c5860b00e20e7c1d9839106f2031418f80991022072444b481182561f8a04cc485022e289437180990282149c1c38782863f0e7c11288db052a026c09589a6852b04ac510409b897617b42dc87d513ce0ef416d87b28003000401e809b00fe01a4159817f02b233d40ab815d00f601dc11b823d073a05ac10b82250096123c1f7845109be033c18f857f0b2e0e7c6558a1f052a20946de88108b2f049c0868029079f12c42cb431f84be0acc1ce851906ee00f4112804b063e00a408681890366287c14a887510ca216c1d083ce852b03bc66088e90bde0a542728b50863f0c7c1ab4871890a2b9204dc001013635941598d8b00e2300240ecd8b00da00f402587fb824e0f1a077c0ef022d197e51288d68b47248425b41278312168a04dc001042e049c22b84d70a16026a2efc59519860f1a153c7f90ff5085e01e85de8137049c000895907de123c10b82b71a9e08dc22b84cd013503be5128294813730f401e822500960d5c153895f01de0314065847505ee030c0d984b10906026c6614475931e20745968295092a12d42f2856b0b42075c20c81c3174206143fa40ef88ea097c03d81eb01dd11d61ce83571a1230f401e804b183a0c7c01480ef03d205940c489c0863f0294184847501390a9e02583310656120c15380cb0136030c014818903650a9e1cf839d1536342428c807b03d60c7c014818b054d0c7e0c482a7854e197c50f4217824e00041f7803d091e359c22b84cd09aa085c193831f01b621c46fb8cd718aa120c24989671bb22f4c3a383a10e89259e43c8bfb177e363a438c39f0e7a1d3c5128750842f362c03781eb007a091c652821710e237dc4b34871873e046622381190cbf0a545128875086e21c214acd431045046608b8875108621c414a886517f20f6424d81190cbd111e433887910e62fec4f38be6824f000461e895907de00f4025848f086a111c22489ef00d20e746a78237024e15fc16a8a3f088a059c53a8029021a062450a4a7586860cc40dd8dfd142b1cec3a78c7d0ea1049e169803d13de01a41ce843514ea01ec16a81eb14ba137c06780d306ee2ba41128a15024e12c408282f7131e20765968495022e12d467085e50b422e840eb881c97432e841d08317108d2cb643a88710ffa219442783d9093606142458ba108c92ba61698575142929d6169803d13de01a41ce844502ce05a452e84df019e034c28c8a15987a00f40258a150052317423a810c91d3244c4748818943f21e443b887307b2364a50ac59503662846061835693df01bc038844492b3000401e813300de058c03482b708ae142c247813302c201ec4ac8134931f21e443b87ff10e6061432dc4850cb52566011895912be259e66b80ee92bf0c146fb495994ba0ecc1828331021523b643283a110b5182e12382131aa9168e0c580288b130b2c17a4579800a18da2bac16702490c0e2b38a5c854f2fdc61a81bd18950a5627384ed0936075c4b241198c1616e463d8387077a0b6c14a8985091217d2003c5a31bd625b2000c067039e00f4112804b00a6123c5fa800104f235ac6b2821507363004146807900f60b3c16384c705fe07ac1ba8d4909be0314063802908a20534094815f0216124c19e81bb17a6381408c84b50bca15ac2c485cb1bd2001c50a8a1107b210ac2124007870e0a9c00341199442))) (q (ReplayFast.packedGroup 6 0xf7c1b2805914210d962868179029a28ec1034059851a0df409a805903fa11f4286836508ae020417a85890c0201ec6aa81ee86cb05a40f7820b83560d5a02cc3d30a1a081c02c835709d206ac105836508b221e21b2cbfb0b45082e274820b06ca1f4a018c84310b6213c476803086cb1efc26687e28417149c6088bf30416272a1b1c83b0a4d082e6c1890283bb14340e6848f09be11dc26783f114ba07f452b8a2303ba038c10542a7953229f20eeca5d19b2033c6528067026a29f2067c02319b100ae03f89ef03f1000601580010736012c1f8847d07ba0f7c19480ad014e15e40144031997620d2015c4e900560e5c0ee80010812123c1f883d308ee11fc1ee83df1a9204d4067849d0a7216dc0188bf91bba0a9c1b185f518f6075c275849b0fbd0d8e6ee84e9127a254c497889912ca2524115818509360be423242a7851a142c1cf868f0892114c61383430376165c0dd8ddd17f213a40eb84cb0bea15c463d876716160a9c27181850c0a166c408836310b50a9e6bf859f134100c6274849519821794305844908a6309c0188419022e075c30685d90ace0be43c340319982179424a84e9068606ec153803119c218341b2878680631394018859f187e04ec40a42a79982179424a81d719c205b443a8365030a0a9a1b2c56b0bb20d940e1487590b210dc42b460b8afe0e7c1a1865f083206ec0e88d468b6f0ba45d58c9b0afd14e62db857f19360af429c45b785d214e63f38bfb16f21494274c48b0a7105b666085ef0af607cc2f18c7b027605b224ec47d072e3532222c165024907260b4844480cb113c08c402b800210240ee83b3005616dc02583f107be01940e443b38c1630f20e4c1c908e211f41c8867507220e7c65a8379023203141d9844f912e026409589688133045c3068098876728945fc88110f7e1d9c70487d2839311c423e804b158a0724032c06500520a56063847f08fa0d5c052809c83930e440e48289059e19d20e4c44707220dcc1bc839f018a0a545fd8a1711ca07244f38df2852b026c00c41c9852a21e20b6c64115d504b624e8d528077074c492402b83ba102443a802b00de0e7401d406f9356245c24a84b70232363c024c4330f0500ae43a800107e20f7c2db81dd08120f9c096802b0077123c00083f108ee01941ef85b70812012c01d85fd019e034c23f847d013a22aa01dc47108fa226a015c001081207742db83f108e211f402489ab07ce000420481dd0b6e0fc41ef8875025a11fc23b847d091e072401d85fd089e033c015403b88ae135c037803b03d501be274847f02da0eca01dc06f007513a6038803b80d2003c01d8cd701b50ece12f8a3c82db04d41cf811903ae05b40d981a719aa04920e4c9ab11dd04b6238847f08fa13541be839d01a200ac024c07f076605fa015c28d026a23bc22b80811ace0bd42c48c27005601ec0f5812509d204b40248d55036504b627281c9188a30b40b6841d025923be21a857511de01ec0f584e891df10d4222816909d3244c5fc89fd091617d463d81a709d121d600083f107be16dc0ee8409091e11dc23f84710e2a0e7423e887511370af46b58c9b066921d6562804b0e2a0194014839d0bfa033c069809c8e2b21d45fd8bc70fcd1ae60eb81f488470e44660865f0bca0e7c2b58df706ea09e406284231a1e226a211ccc10bca172c63e890311de108c40045fb885a17ea297cb5b15e50776000848f039e07746a4847707e1077638a83df0b6e018c033804b03ba0c340148ac50d7214bc29880050d761a94571842b070a2d62455cc9f182e00a20eec5b70e2a0f7c238847d00c6073c204848f115605340ee80d501a211fc23e804b121a247c35d890a923f11fc23e891f157a242a48fc47f08fa28941cf8ac3121524360258ac51217027401448ab826e0ece03d83b304be0cd2186c391061922161cf8a248e2b00041f8430d861a031c38a8cb506f11c561c88df706ea0a240638c9e8b6f000460d4597925e25a42db8964899b1f243d18c710f6112e63d187d305b61ec225bc78907421e1a000c409000111664928a2113aa2f14503431f895e049c241430383ae24fa0e4c1a7036500664c389a71346265c4558385085a2ddc4d44001800204e410b803d0096123c1f7801902d601fc228806902fe0e74159823d046e01dc03d815702b2056c67a84df019e034c0e4857f073e165c0d98343195612e432f87911b7a075c442890b0e2a02845c741c98a320ddc1128167063e072418181b3102230b218fc1c9060606cc32f80e918150c0e11281c90ff5059e43a831f08b211740b389f505f2281a0b3c4bb096e179421685a113e60e4c502414583a604ac491403181ce301200cc0010272085c018850b08ae10d41cb83ef007a012c24783030afe0e7c16a84cd022e00644f7844500d201dc0b38169046e165c0d9816d03b61df200cc397000204e410b857f05aa00f4025813502c600640a244cd800204e410b80310a16115c1cb803d091e15fc16a830307de012c56284cd13de11140348a3f02ce08dc2cb81b302da23463bf81d30f2513365628397000204e410b803d0afe0b54025813502c605160138337048e017c03e411d918e0e4c468403187de000409c822500a600c46b282150566362c03886b11a4e04740d98145121a0514094833d099a1c0c3e987670f22) (q (ReplayFast.packedGroup 6 0x88456a805107e211c41ef829500520d5c05484770ce901960038031044a1d3c3e9806502330e143df40658f2213a40158463129a23a44f88cdf19d100ae3f181d71b0d006600387e70032001c018840900de00ac032847d02660fc2032c11917f213a408e85f50ad237dc1bc839f018a01944088d5a826700c40038409003200ac037848f07de131c5fc84e9023a17d42b4830512be365c1cf8331018a120c03281810575047608e89e5070e26d208ec3850712271a08cc51902310066110828d00de32d42048275000200c403784e505a20b1c105845709ae0fbc00c80e08203031461040a5835e30aa00cc3f1007e006202cc05100b1006658c8b08800f001c018806f0002123c20484bb076617942f6855d0ad616842d685b90032040408e80a505860b0411b824107de0b640998d9903ba0512099c85110ce0e14653895e814b102401884bb0bca15742d085ad0032040408e85ed0b72172c2b583b3000e01bc0008279014a04cc0b3839f04de0b1416c87d5077a109e1c287c084df088402882ab04de05160f481b3028a11920eec4c70acd059e01884bb0bca157408085cb081209e4052800100de15ac2d085ad0032047409987931ad6001c0b341458f2605145de4167860a34bc6aa80c503d206cc700814508c904ce42888271a2a0614050809f0e1e11dc6978695018a204c0e981c2823b01bc000811d058608940b38132823b01bc000827904422b54112811d02ce03142134101820222140ee426f898e123c162853507de159a0eec1dd12be0774204806f04de09d61f884710ce909be00c81dd0812088434684c7020200c41d980070002123c12083ef04de159c0f481b303ae1192137c1d701de12ec2f7857b01d207d20eec101003200c4204806f000209d416182c1044a09bc22c8447018a07740b644598976178c63d85e50b4203bc22c885710ea37b222cc39307422122223c4bb0bca15ac22c8447097617942d685a111ae1a740b64459897617942b58475088f118c15dc1d7038507760e887fb09620d5c6aa848103ba068a13ac019000e01bc00082211a4a2be426b80dd04a3335c04a80548203006401884bb0bda16e4204806f0002040413a82c105b2257c1cf825084eb00c4204827905760e7c13a42bb854e03ba13ac4091ad60004018806f0032040425d85e5060a34bc0628d550ad609d2153c78f0bf61e3213ac2a70f1e1e243c282750ed50a9e687880082031024080827905820b6425d85ed0b7212dc128c1170dc60ef41c2878482ff295c1538a5c82031e243c285990f0d006601884090056040400c8101006200ac2c8803108120404037802b1b2e031428c8064820300c4015800700de000411084e515f2135c65a81010a920fc41ef8c9f01c202a41ab41018202091a08ec11d18423452099c85107262172080c03f01c1026e035807302fd001e204800700de000404d84e2814b238447187ff07b204ac69f409b8062082c1108d271a4a01441d9809b000e04cc0b5806f0002123c22984bb058a14d42f285ef07de15742b5857b03e61334052856704a1029669280510576040406b809f014a00a40868181031206440e98886814b02941ab42bb8a920aec01480c5021a06240e98e01028a204a15dc54906ea3174014409b8136131c22c800681370aec003c0070062082c27284090056164400cc4470032257c1cf809a8b23289428cc39f12bd116615d803100de000424784090896114c16082c50a6a08841f787931ad6014455e84590a32159e09385388a93031c62b413382ae04ca29cc3050d5d146632f81b304a2318c28c83b90dc631f447545198a5e303c60a8bfd07ea24aa15dc031041601bc00082bb09c7114c16040078062082c037802b098e1394003851906ed001e0188409000e138c01544e584420a22105c07b0415138e0628065073e138c1828df704363552271c305084500ae4d5802a899b33042f7857b1a35127609581c088ef040406b44659872050c5a544598d6235ea037c39b00620e5c1ce839106fa00ae204871500de075c015442790a22f6442e420b80e205fa018c0010a1a00c41cb820a80630004018850d0736082a15dc2211a4904f654c8a81027a2952105c48f039a01a20eec0c101ad00c628681cd0002123c018806989be037454880e080b308540144031873a0e441be8001039a033c204850d03ba08140e8802b89d201a427480311076149c509886500562362018c4e9084e2fe4018805905761162015cc1f138e283c4fd812b030a00aa0eec00103ba07340678391073a13a41be806997f614944fa8069142d077610581dc88b3231445c88cf0b2222a2213c419074230ba1b2c011004e2c220eec001039a033c1ce84e906fa1024213837d07220e740ee84e906ca149c0628c1113962cec06b442786c61f4a1b2c4e903ba330429385e5182230645f941dd89d200c40ee8059119e0aee4ac8a0283bb07741d081db120907760ed8910819f05e40aa4069944226a44ea8c71140d00ae13d84268003000428681cd091e00ac1cd84df08ee0fc46a7803d14ba01a41cd81cd03fa295c1538365019e34f2034c323057601a202ccbf900620e842a4845f0936361c50e402b8002073420481dd07220e5c1ce80d500b200f4123802706ca00aa10bc56b0c0900ae10b802b1b15016620483f107ba) (ReplayFast.packedGroup 6 0xe34107426b891609aa1e6c497086e139a1aac4c719a10d3e2e483cc8663072c0bc8db0856b0eb44af42ad943210bc4e841ed817a02ec5aa4117822e15da0dac1d1137106561f8862081eb0e1c5f14077802e002c1a783548037006c25184b1095a12a435d86e706720fd200dc01b002e002c259807701ea185455e84b1067206d46e840f5803601dc1a38abc80ef0ad4322800500ee03d40ca81ed068e0ab20cac61d074229e207ac4b10926191425a85ef0af612cc00d8043016a03e465e81b517fa06545db40778722124c3228077096a17942b582b5073e11cc1ba80c501ea03e419881d31a250cc600284b10d0a0d1c30940f581ea0ad20f6c4a9066103d624984b50bde15ec07a81f480ef12cc00d84b10a6201dc254868080ef19bc322807709c207640f683470c2206d407c8c0a88b30e1c2c742b5803612c425482b50d06016c35142b589620ad4254845903a6075c34d4459800a1064198c3470d790ad6258801b056a00142598017001606d45b580af06620ce46dc43318662304a15ac2b50036185420c81d90962184a15ac4b3003612c40da82b516d629e215ac4a9013e124c25a85e50aba345434041178ad6344a03cc0c51a1d01b61cd8cac8037116400d84a306721aea00dc459095a001400d83390d6d006e258845908ca001424983390d0a060c00d806d0a7e027c6e4406d88b2128c2548a85000a0ce435e864508ce0ad403c806d05ea1a941c38bf10cb2072c286853709be10d41c68117055b0e84356401b89520ce42518467055a006c005800104910ab61128005056a08f41cc86b5006610c4156865888cb0ce42984459895212b425884a308b21b9c1fac67f0da6005c00586bb068e189c05780a10d2e1bac03b8045008607bc68a81db0ab62df45cd8c7b07ea35fa22cc62f0c8a12c400284590d0a1a2c1a3838516da184a22cc4930c8a12d42f2800509462a1425484ad0962060c22c81cd08ca11c423a83470d52000417c8d450d6911d62f285a1148a1b54639862888e3124c25a85e50aba001436586ad068e18740508d1488cb073423382b5072234e222cc4b50bca157400286d10d6e0d1c3648622889f12a40228305075a0cd2226c043088f11fc23881a4884706142cd441f8aba06142cd858f06fa1b821efc5cb079b0d8c094814c87672b1c1f840fd81fa1344568437980ce18921b2c429083d0d8e2148d4086b71314601430d88521a62161c3910a910a9e24588dc852b121c5c94275872e09d428083a707a10a361c185d684eb11242ea426f889a13ea110c4411a5106be141837282e70ea42d9416d83c601f20b3c55f0d71054e02e85568293012c02882c2805700ac4998389128105161c083890d81001e1c88006827b0e045b94101817a02dc56c406f87220402034c5e502923042003c3ab00f900062048007039e01a4000839b091e28dc0a9815509be057c67a40698002001c034806e820336641868028807700ec4b64069873a073c247815508a201a2077c3df06c901be0008007039e01bc0a9815507e205cc1ef813680df001c0e7800100de009c018406f800e073c0008247002200c60a9815502e604da015c381070624c2003c409000e142c0378031000200ac1748c97166a0f341d1857e8057001c0158bfb0a1600c45a187e7195612143d980ef189e1492077c0ef07061f2a077cb770fc100ae01880070a162d0c0158bf90e9e32ac07781d70f621f7c3f187c904f62e9a077c9691132259449e89530256122c21b827b0706355a015c031000e142c5a1802b000203bc655816d054e1e0c3c3827b0f1d03be66085e50ad6125424280ef073e236c08084851042206c411881708560d6a015c0070a1600c40158b431955026652b813d0b0100ae0a280310002026401581ae813313a40b3816d0131059e24a84b50bca15ac27481670203075c670810113961fe445b4167903220541158816828b00c40a2874f005737740158790828b001c01880010a162d0c6558495090a05144e58527116e2e0c4d8835b1179051624a84b50bde15ec2428167028a02620b3c495096a17942d0856b02ce0406301818502020aea0d7c84f108608ac41a416790320e4c40d414583ae1904099c13b03e502660a2878507121e0a003c099158a001c037800102ce04cc161805104422b5417f8329047e029c0d741678132001c11e81338fce1d443d987d5090a10cc1c3852481331024003806f0002026411e82c300a2088456a82ff065208fc0538579035d026601881330132001c018806f1982178c63d81671b5a0bfc19480a7015a09d413788db073e1a82137c57904dd09d613a806f0132001c018816705fe0ca405680a71b5a131c2bc828d0442086c65a802908460f7c2ef428d85fe236c1bc839f018a113a13ac06f0132001c018816705fe0ca405680a71b5a15e4077839f11b609be11081af970200a204cc031013204ce3a787910fa600ac1c387b080571d9c245818500550266003803100de04cc0b382ff11b60de41cf80c5144a026439e416782ce05b40d741dd827618120b6c1d702d906be24280ef03ae338443a83a118120d8a0b3c48517761cf40a2c0490a4d04ce018800700de0004600820b15f2135c19380e0823b10d41cf84ec80cb02b4070401982521812003c0070fce006400386bb00de000420480650586))))) (q (q (q (ReplayFast.packedGroup 6 0x61467c859b0126044c10880fc801718ac08884130c8d00162bc83390326005c005863d000a183c05781b7014202c45ab444d885e0a321f4c1cd04110efe286851886d715041df4345870a0e841b540b7817602dc513429f8a7628ec19840038006001468b4195871a3572099c64b081e15e2022c1d3026631d2021c42b1b1d006e21783d50b75000e1a28003000a186c19c8578800b0d1c2bc400380060d142bc83470c21000e1a28579000a18d419f83470036191402280430c4e000c1cf8195092a126424b86290c26188c0cf844d09e6198a0cac385187612d42f285e30bda16842d68c7b0b72185c314844f0c3a0be41c98d8f044a0a7c404861880070e14244804500060cd4561861305ee0c1424c818318f218742f28c510b1e176411283e90329185e021841905ba07440cf8612868b15e419c80b51b95000e02280430006355203bc32701d900161a280050692185a002c0050c6e01dc5b548e38a160bbc22b48dd830e061443f48d7844205b436948cf861a35a41b242b385661d7a45bc1cf02991b6e0e78154857f0afc36d8b3d05422fa2455c8ab01c603ac5d948ab96ba2ea244dc49114d9225e6af8768910f0b3c66c80251a4d13ae1cf8c8a8937126c1d084ea910b121c2ab421589ba08522dac0a11109146e254821304ae097a01ac0351a02146a0dac5b50aee03e40da8cbc8d330e8451241b5836a0efa08bc11703e901ce03981270d3117ce6ba85f28d3312c467b8698910b367459841ed83a607b212bc3b104ad1f8621787e090eb0e145bd4153839a054a36ac50d0da91af61da86bc813333c404c453b82f214ea2a4c4a90a910db61c1836c8a8b10a42a2486783c633ca29cc4c70a71033e0e580ce90bb10a4567485b870231c2427c18917a1000e239800284ab095462c4849815a029c100429b890a0be42fb813d0b620a6c1b448339866363a409c48510230e1c217858e90130ef41b482d904f21a2a2c3c587097516ce1d785b280bb017404244fb839a143427d4801839e141236bc1cd0dad093e0e7824e8ff7047c086436b85f236dc1b587f9813e32723f0c38916e11e4e1c48cce8eab130c191473d87aa1982374c1d70dd11b3624886cc872b142c1ca8d2c8e2b0914125803d192d00ce0198225199a179420f85e28b47168c582470f885210c441146eb890e12244bf46e788260002371c3270dc51ae62cb821c8aeb131c6d344a5885220ca0d1c4a5035a09b40f0840d0346067c0c4857480af0f5402b4511830e17621dbc1d719de330420c85ef076e15ec35c421f996207ae28686ae809b0b540b484f3043e1bac0f585110dce01346588449010914460b484f3043e07ac0e680e103de1444021846d164606ac4e041eb82d213cc0f546eb88ea07aa10fc391072e087a373c4f302d228fc02681eb08ea36541c88d0a852f2c7414b8b1a8db70afc5ee420384061b6c3d646e3807e292c12546db9b12080c115879c8db300fc53142038406362236bc1ab040917c62f884f885370a4c14d85d28adf10842b781c08dab072c27d46d3895235e2368c50b19051b362858d6c8d9710bc21489bc8d87122c64a40578462015a360c6bd0f851afe09481c08d7b1afc2ea86bd0d7f12543e546bd88761af210ac2c50582085469246bd892e27e424b83a70db21b6c2498d2a86530bfc24a8329044a2e5218ecd9d06391aee09584cc8d6f08d415846b589122f6a357c1cd040d1ab659480e5165516160c585848d533494144838f06e91a960858136858f1014092416f827605ba155c2ab058d1a8e6a58d1285530e1c21982a88d3b073c02e80e0851f13fc03e8221051e16ca298c431085e2112181c2fd0a6100ee181803a8d3731e448e4699824e351a345c39d05791a0e341868b145d1a5e20384168d171a0c0728a288d0712340bc8683037606cc05a81930d0a066c3458a7b01ca2942345c68302f212340d986850336064c0dd80b514f629fa342c68501e329340788a888d0b03942a3c0e714b5094e12985468d072a1c0728a588d0302ec52c467f891a06ec553424d807a123c2488215049919ce05d8a868cdf28a432fc0e5145d196624681bb1465189643f880902222452310c755171a1e2a30ac42b180d183621484310cd5182e63c8cb318e9178633b85e106fe31dc33c45fb873208f40a4454d872e15322f4c5e90d860dfc36045e987060e1c36b45e18cee0e0c33945df8096013c5344145828a1b341c186be8b6f121c57045a3981602ec5e44167830a059a2cfc073002a079a2ccc1cf0061165e0138025031916461cd81cd06b51536262854c8b030eb42f4457f84620c322b3cd1d19cd0bee027804b19da0052159cbd50f99002610682fb00110936159824c8abf0f546cf455788522e122a4c3b10b6514fe26c84db156514d625781a88a630cd419c82d28a4f061409581c68a4b074c63a81f302522c0a28cc491039e32e2289c09f0ac1067621a85128247120c203810502ca067409144c184560e242178afa83ff13040ff44fb8922131c1c684de89cf0e8456b44e387020be41eb823100ae09ec2f044d1990a0f2a266c1db030e070225bc2e91931058e0b181368903140c0b684f888ef1f645e6876688eb073406e42c7858e2ffa238c27906e507b60c381c2820307b40808ac888cb009c0128c4887eb0e2c1d28374841f) (ReplayFast.packedGroup 6 0x81a3e7c499092e24623ddc3d91b411eae0db8779839a152424f471d970e26bc1c189d88e13255c1c289448be30eb42f846eb8932220a039c4f300e51b3e1c38cee8d4f123c6ea4693998e22fc1c488b08d1f1a3c47e8389120d1a3e1c3838511f119d618283348c97192c40c46518ca2202c214880e8ca310b4218891a8c971aec4a346478e1e207c4b04645909a212c21689e88c7b1f743bc874b0c561e3231bc16d03910d6e1ad80008c6b258c21688208c5f0e1c5f6415181020542315c12b0c15189e24c818301423722221c3890706211a0afc15f0c4d07960f28443087118a61d68ce288e32cfc1cf84708c4f04940ac814c8c471f3c1c287ba8c3b10ac3b2461b824e0f1a30cc4b30001185e17682e100f918566fa871081eb125407a438b8716137a309c15f0299184617e83348c1f07345a345f7870a0e243d545f3975e1d722ecc491098e0bfc241409999ea0262171c2e305e201f22e6c07d08ba01722e3cb650ec9160e24a837f074230ea2bcc68705aa09b2005c1ab001515ce05380288aaf0e1c1c289ae8a471a4c5cc8de28a1f018c124431b87020be418d8d1487ef148c2ad40dd839e019c1ce80dc87ab143c3574361871233ba10ec4871b3d045e10e83fa802f005c19d8116860713fc036c49100d9045e08b84ff002e1244262806c80670f5424b8485006506fe26284ff0a31045e2b986f30aae06fc00b836109fe131428c8117022213fc25485830af20ad42c083ad050a10ec1814117895220543f6882f01f20dfc08b882c86c3005c2ab81bf09fe24a44c888a501f20dfc4c483f711ea12ac08bc3ad041e045c27c42a186c21aca0dfc55709fe005c2628519037e0a841fb8431102a20d41b6882e87ef24a44ce899106db03e42a142a1837e131400b84ff0a320a9c150858f0bca31e41fb42a19afa26720dfc4c5002e13fc28c82a1037e0db441842a1802e0a9c15084c509fe146425485cd0b8e04445e388a88b9b205408888888b8f16ac41742a189fe24a447a8991095616aa14ec12b0d650a4e1d8807c800b001414e829305422b022cfc1e10b3e05b22cec59d0ead17066e185bd813e35c22ddc2250b631b8413545ab8b1e06d22cec1110e7d045e06281d1022d160e451837f114115e64518387113915ce19e80168abf073c6904557866e005a039c503040e05f428180728aa705f429fc5490a7d01ce21282211b99000e00180728a83000c42442018006080210fc003043d14fe00188d6851f000c147431f80060c7a277c0031a6513ae001853e8903000c240416d800605b2110c003044101be001806e800f000c003405980060162271c0031a55049e0018126894b000c672449f800636ba249c0031aed11760018552889f000c51f40fb800603ea212c003196101f6001807c8053000c014441d83a21b4a1fcc2310e39005e00b839109520eb4152867487a3000c2558d2a86d3000c6dd83a5095234aa166c5f314ed044e3f08d3a81fb073466440178f2e005c24680fd09fe1314649879d059a1d5c088818519020d243844017802e25fc1b4882b0222227a00bc369002e0b344c4401781fa0da408986eb07a206fc00b83f79152044441a401787020be409e85f50bae17dc11285ab0bce16e466683f71b1a005a1fbc8a3114e317c40443d1870226744188bc706db10b44cd436981fa0a6e27f84c5052f324c341824e82c704dc0b1816109ed044e07e86eb02260a5c14d82cd91420444416429b837e0e0417c82e909fe2c04112868b04f232241cf868e852f26244ce88a507022db41a18720837f10c42524113822603f2099c39f07a1044e03384ee81fb1bac26284ff026612340df80fd12ee25c44b78973022623cc0d681e101121374656411387020be4089840d12e9044e1b4842907ae044c24f829b086a09f40e883f681fb03f43cb411387b2044a0dfc79502661bac07e897b12fe260c14b892704f610bc1c183490e3e06fc1d3897d01f217742fa82cd0bb617242d581bd06d90a5e2068980837f0a5c5a24113830e127c2e08a970b9a334a07ec1330dd606fc08980fd1315044e118842f0712044c2af840d133d06fe4c482f9037e0a941cf8c8b133506fe4c482f9071226644cd83d9037e13ac5a241bf84f610ac36741338dd604cc0df896e87ef0f5c2e0856d05361074302889c86d3061444e429b8b8217341b18129025614ec41441bf800625c41c089730d4e25e420b852103a225dc21485f50ad2363c22f84990382361c4798129105207942a481cf0aa62f7c03e41338dd604cc4c4897b1b8e0e242ab898a82671bac1c18133085e06fc4c1898504f617dc2d88b9d13020a941cf836908ba363a0dfc1bf054a0e7c21784e3054a0e7c1c189a5053637844c941bf8dd613fc0df4297886a16da0dfc2f9046210bc1c1829704f60f5c271830d04220e7c2de85c3086a13d42d585730926275c21281bf0b390a5e2af899e842309ec467413387061bac4bf899d05f2266c215827b0c2a322c1cf82a51332125c1ec85830599044e118827b09c6340c46740fd84620e242ab40b18fc21742049c1cb0411022e4c28dd31339005e088882e801707840454005852e2afa001cdc1000609dc2bc40038c5e15e420980050af21944001800b090a191c09985370a76125c66683d5086a04a42f285eb0bc615ac2e383f707f2)) (q (ReplayFast.packedGroup 6 0x2584209892d06b608ac1c8839312a1010e1e983f08013126400484b50bca15ac0f680e30a85002607a800901fe0cf402184b308260d0c047800109ae102404881870932041c425842d0c6a21c440d41079032250c4a0842d06fe35f207fc0430c8e126407a833d068612d40c38d8f0bca178c384859b038d010e2598043001203ae0e7808f873a0c42021c00901ea126419e8343008612d42f2808f12ae253c4a282f90421023e2e588308087073c6d18b1108ba093a01bc48f0a9a0cfc000400980120d0c07a400981ea0cf407f800918f217942b580b500860f9c01b85170306023a048c4a90be1023e63c85e50ad6074c0f680eb020d00de21580911afa00dc34940439082023c021410f85c6173207fc1cf001231e42f7857b0bca15ac292408f812212646be88290d2608344e14043974635f4349820d07d5002607a833d0012213424c84b50086023c2f2400981ea0cf40e78009093212cc25a85e5030e010c209808f08560d6c1c88409126621c449c408f890a163c41483891269010e4a18219126100e62ef845d154201f2004c0a3093200243848043126d002624c84b50bca16fc1eb842907da00e42f18d8f17761a4c1ac81830a96043c135859b011e0022051c33d01e9024621583891af900de24c84b50bca15746e180370306178c2b2856b0c56074c0f6860b032e024407f811504a6028a108c1cf00ce1aaa096c231042103d6096877b025a1c0407a823b093212d42f7857b0bca15ac096812f808a1d3207ac12d0eca08ec24c84b50bda16e42f2855d025a12cc2e086c901ea06e429184130782278c4c1812f136503d624c84b50bca1574364812d096606e43de8499096a17942ae85c1039e06fc44187e50fa21f5c07a87ae84771e3c096c12d0de208ec09682f7085a1cea17bc2f70ea621fc3b842f786da1dac5e384bb0bca15ac2ae85e7090a1cec3a981851a2a0f3c293809f0efe031457384090ede18f414683870cb61dcc3ba82f707e90db63bb873b02221d4a11dc5af06da12ec2f685b9025a12cc0dc8523078216ec308842b0e2603e41e182d9047621ec5b688f88477073c1ce823b06b51846259812d0b5e06e429183c1178e16ee0e7837d0d1e0d6c173823a8b5f04b425d85e50b9616fc242877708520f5c18682250b1e20843b788cd070e1f843b6877506961dc21b6c76b025b12cc096836d0aaf104c13a80008a47123c256451d815a029c277436d8a3a148c1b6441d82d6112c20e81f286db12cc24c84b50bca15740dc836d1b86027c5b5862b0dd9147609684b30a3a148c09684b3082600042ab8ae71a9e02b405385fb09dd155e4268bc70c222eea1b6c6ef06da1d7a291c4b3025a0f0428ec41306ad0f060e783a387360c46209835a859b096c20b4059878201646ff412d862218bc24c84b50bca15ac09682cd106a1c4425981b906da234c19f83a3049e1a0c256c4cf017d0e8e45288c1116609141158aa90cfe02fa166c12d062218bc24c84b50bde15ec2f18c7b0bca15ac2ae84b30c9616ec28582cd05d2148c1d1884913d90e8e6f0833f082d0b3624c883d0b5e1c7416683a30c5612b43ee43eb8aae2782096c3110c5e126425a85e50ad604b441a81bf066e237c30a88d2825b0c443178499096a17bc2bd85e30aca17942ae83370a3a06fc2e0812d17da10ac57f8725139e076465e412d93b604b40728aba8623126425a85e50b7e0c341eb84290c5e12141f58889178e1c1c1888510911318bc3f8c499096a17942f7857b0ad6192e0e7852487d7126425a85e50b7e0c34214862f0b9615741f583390a3a20c43ac88cd0ead083624c84b50bca16fc18684290ad615742d787f1041918be31084b3037222243258945114624dc215862e9147073c03384cf146e1462317c889066e255c31788929113126425a85e50b7e18842e5842907ae0c3411288210932222419c878502261e0a444c783119a1e02441c4cf0d990d8e095843706c521fe05085608c4b0e14312484d885a205e21588168c2312a415a83ad0c21212e6c78829169d1f7643487dd10d9212646f86c90e6d1fc62148c790bc612640c1859b0b5d192e24c84b50bca157438d86c91125071e2e5856b1032192c09582950d660df40e382790c511c1e6be8499096a17942b5855d0b7e0c341068acb0fe1147624c84b50bde15ec2f2856b0a3a1c1a41acacb0fed1c1e19b85bb8b762b2c38545bb8c56074c65e885e8a3b0e6c24c84b50bca15ac2dd8707066e0db456587f48a2f2b2c3f7435f84f20ad2106c03907ae370c087826b041a023c28b851d06be07b2418c4290d6d20be2198389045620ca416c87d121204444024803885a10ac40146b787ae2e542d8c22510410fae6be837d044a0fac2d844238916108a12bc4a904ad0c0618086b690130dfc404441f8916107a355c3850d5519c61c286709057121c2eb4829870a363a383cacb0e0d20862af8c3106f116ee25d85e50aba16fc1eb85bb06190e8e655821b0745184610d8610903f2f5c5dc481593562f1a391c22f045a1c8a2f4c5e9178d166e24283d7172a0c442cd480f84b6101a150c909070a24520e3c187159604ac0e382a112811e9e09d8362844f089c1d8816c8e271c4c43f8b6d120d17de2fb87b7070e1e9a405c8d5070a230a3eec43717490e8e1d186748c97192c4a5426f84de) (q (ReplayFast.packedGroup 6 0xb4e59b866c84a704dc2ea8d95039a01cc6ca81cd0a062f0c179825284f735f439d4247884a07e20b0cb950bca178c112841e826f058409b82178a1a05e429d812909761abc2f281d1042d05860b087688333231c11883890b0d058609b8199198217942df85eb092a072c0bc81610eca0c3413d834f086e091c20782d3115a134444e42d3919a15fc44f429f89ce2d042c1427784ee115a0b0c53b02f2072c1ea81d102c2106401c839f05ca2f0a13dccc10bca172c2df85eb039614340bc853b0daa0d3c0948435086e1acc22b82d904f622c42c188ae84f7233413d88a1081e232a143c43518f9090e21a8db2833300dc45980370332234c30e86ce833300dc4598337006e18741b088c0826f090c09b8d5f0ed204de1218287026e04443a08037066e04440cc8746826f0a1c12182d3053e10c466085e5090a04da17bc2950bc90a7e12182870eb233042f285bf06960a7c3ab42d39982179c24287ef085e0b4c61b87f485a71fbc66085e50b7e0d2c3f6829f919a1d92143c037050d091e45a82311185090e01b87db006e091c19b8242848f00dc1234287908233042f28247050e04443ad87e10eb10a1e3a087390e860e245cf42478f5a1ee41c48432826f04dc3af42438f9a1eb40ccc387086504d63a887db01df04443b4409d850e0bda034c1cd0ae900de204803680930e441d14037882600dc30c84c5048e12cc27f80490a322cbc077806907e211f423f83dd0bbe073c018806301a2035404e802880d3131427f851906ae131427f851901de2cbc0e784ab091e058c018814d00c6035464380c30896066421c4049848e012409a83f100d20c4a09ac049048608e430c8247006e01a409384c508f101a61578134809303bc123829f0c3200dc0f2848f05a601a41f8812507ba11fc23e84c50a92069c1fd8d5509e60e7c4d584ff097620542f685ef107601242dc857b077a1074662406985a6091c11284bb00d22052169c619006e12ac2d984e50569091e19f8337006e149414f84b30686055c2ea800d00420b4c12381bb0892075431c43c582d60fca1d2cdbb074a138a024c049102e208a1d1c3ad0d290c4e23e851d05610a7e209829e822b090c11c8114853f00dc30c829f089609b2032c39b00c904d66d685e8821306243fd41039532040c09a81090a690a7e01b84b30a1a00040f086ae81130784044413788b21d62021c1b7099d00de2598037001207341d14037801212cc07780370a7604dc3734037808600dc3478903178d010e2598043039e0e8c004804301de0a7a021c0090086073425983a2808714c42a180371356126424284b5178e0f142f28c110b420f7c1128313008514c601b8499139614c22a1c3910012131c35345318d26363a292c4b30dcd00de2598037039a00221d9c39b07e214741d9413790ce04da129c2e504a5148e2b38da889bb13740aa45178ee61f1c3e586bb0e8914463b887c10e861aec3de44d78a160c421efc3df18220e4c41c842b10b111e61f783c6886712546608d8f0bca10cc14a842f0e8110ce3a484330f5911862a4829308ba2f7a222c747070a1d0a1fcc1d108710fb622583ec87eb131423c43ed88920214110419d8256361c0ce8cfe87d70fac6b742ad95fa0ab2085c4c50216058a00dc23100350b8e0f182e30a6d0fae1bf83870f510f7e6088433085a0e4c4de408b86b2022a10dc21b0ce904060808b6915e202e45da43c38c2e0af21ddc53107750f065ba843707be181a1ddc9cf086621b21d3c38916fd0e2e38f83f90e410866579821918190d661ac838b13d50abe6da82af0cb90e2e115822f13990d66116822f13690c46263838a8433099460740078432001a17bc9e10456270a150c22d045e20da143c22d045e26b2137c0e50b15098e197821b11b508ee131823b04ca09a4635426398d22c4c1338c6684ab0094125425382da09ba11dcb1504c62c5a10cc28700f9083656e820d16c62b7a108cb1f07762c8201fc03f049500be0f1828e805b00bc01686ac841b09a41328be483db28c451582631459075612a81d51a6e2c320eacc4d04c62c1a03dc07b03dd071e22281a4832f12242ee85c3045e0fb42308b0082af0e9c1e8412f898e0e446ac411589de186a089c5bf0b960c34675836481ff14cc100831e81eb093c2af81570d49023e2558d80801300243bd80f50686023c00480ff0226045409784bb0bca15ac0cb81c1870a1dd20cbc80511ce21f40c28187825607540e0412f896616ea08ac0f501562b9a089c113011e002407a833d0c4a20b2089c08f01fe002407a833d097617942e585bf09920a84051c3d70b620c32047c0a3022604545e380ff001212cc21688050fd2023c20984d7000206142048091101a21c44034115839e044c07f84b3011d044e05180ff0012121425d85e50b1e10a43288881121216f429440ff801203d4089800901fe028c2598bc70856200c47c887b039e104c1ad84090722240447d818510e103fe00480f501fe044e19e868e81ff00245e38429085623fa021c0430a21002600480ff093212d42f285ef0af615ac097878e820f12d42f3882a81ff1fc407a8343001203d419e89470d3e073c24c895b096a17942b580ff1276019c14d867112d6118c17c89511622117432b81db0d7d03fe24c8009096603d419e8947096a17942d081cf0226) (ReplayFast.packedGroup 6 0x37e06f812914dd01962228067039e0df46d1824f0d060d842638065050611720dec5bd0ac106d60f2807c833f102c000419b83821dc20c8c3d70992151422f856e82ff0df426484710799057644683851121049e1378a2281d71044075412380ce033a090c3d707f5047e24584cb0ae21b0c302816b025222da08dc411002d0426165807c809b113c025804c82072f343ec40ff83ba147a066c18303b234c2063c385014206d42ae85a10322118c18c40ab83ae1ba407484188133104437340478a1a01a2016c02d008d02363c881d70fcd01be15980f90c41016605484af067a001a018c03d0061013e203845115160532003c04f026e016425981bb000e1244256400780b2001c11281bf009e01bc263804f00b206fc003822500de02a425981bb039e0e6c24884df05fa213c13180d908a205340ae8a8b08fe198a037c4bb0bca16fc18685ed0b720fac083842f0d9624ec4e2872713a603e46e24007800e023202cc3e7009e2104003805907ce0a045e3838707060acc2f98253074a225a02cc75902221d02003c0ab000e073c0e680cd015212cc0dd810307ce01bc1038337056603e45568bef037a3012003c327153a103c05680a90156001c259804f064204dc0dd84cf014e124407f8181109e00a42a0809f073617f44078121058e075425d85e50aba06443ab40078152013c2598137015606ec21d8059000e1ac4200819e800f10f421f80ad07c2009c12d80070516088a02cc39b1b56029c05681270052047c5a9404f8922013c26382ff09f636b411f800900b20c7c1428cb680b3013c6d684fb00120bfc11f82010a82031c2c2404f809e11f41e980590a822d841128d71013210c459340998cd20c343a64059873631dc0a48a9d044a073c30682470439013e1cd82fd00b20ba404c8109196e046c0278149044a157c172411b847e124418f80a88213124417e805901320ba41558ca30562027c07a8491090606041f38449024614840fc409988a6297408d809900ce05fa02cc0a900b207b452e8dff099e05fc0cd8cf480b30e6c20e82fd047e0f9c05481090922120c18f8181031608d41808059058a027c06986d107ea07e625d85e50aba06442e381f90be60dfc15941ed83da133c0cd8a5c83db328c203840f0bfe10f42258d250cae08d40f6859c82131244013884f023e04246928ca3087a101a084ca5d1bfe2a64084441d8096014416042e58c1a041c123c2e5048d018e0e7806287f710a424388850bba08942e4882087e723c446843df96722bd212ac00f04a9095e26a8d9084230844592400384ae000c09242118422099c1348c6c84af12c412b43d5891a131427e8c928763089440443af89161d82120c617058908de11b8241024d0e362438810823304643e9436186c21edc1c087c286c30dfc6cd406180c20212044c1cb01110d163c283850f110bce1f382b3070a1114088875a85031d94088874c84e31bd411886f6840f081c37642578316069200dc4870712006a123c67906fe19da103c1110ddd07e61b0838c83df109c3ea41af85e6017c140406f87ce1882032c4550581001e003806e80c7018c032415d94762a2c0d0410d845e08b449840fb801a008412581488153010c0044073849600fc6b14055875e06ba021c055026e12cc19e81cd0a1a010c44d4055826e01cc02a81cd073a140c6d28ca100ce093c0bb8d7108ea02540ae816d015101560398503026e0e7426281cd09be12cc0868209036e03ec0ae859f00be030402a415d8762095c31d410d80e603ec0be85490b3d03ee0398503026e0e740e6820700f6112c27b40a980f613e427b815d01f6335c1b882c080e704dc039817906622ec432b4073826e01cc2868c8e80f711bc2be4073839a04dc259839d00e6143412381f901520f9c00a8271153201ec0f7849f02d2059408683e7026a0d146b0410d839a01a42368467021a101c68480c704b600a2138c1cd015214341ce82050d5e087c170843d162209c41ea8a390046335c68443d594ba2cca138cca304e21a2a123c4b307ce091c1d4c347082d0d162d685a10ad60f9c09a85170a220e041a282950e8d091e28681f9839a06dc1028d1f041102a60548d6280e7365409b81cd05d20e541cf83d500e607e40888d5f00b61cea039c3a900e6091a1eac0670662013429b41f9826e0f5425a85e50b7e0e541748d95073a1d94089830d086a08940fc83df096d0f8e68a87f91a2505860b084b487bf0b3c21243d58dd6378428a43bd83a2023a1d1c42f0462041e242810708b6367a1c6ccef0ed10e2e30e88b286c333bc6af43298e4a1cb4115872086071c8c1c540078042001a171c4c5060504261f1810884f70e5c06d4253871a0ca2110c441043d086e254866c826f04dc10d81e1066200dc09b821b0af2140c0f086d704a6088413d821f05c60b96088862c85c736fc32a427b806e21041598bd7178d08860e68391043e36b400e421b806e04dc28184b3043605e46d281530d5e078c110828f05c6129c20b421b84a600dc09b82e506c2086c21d801f108212cc3bc81b7067a26ac13d86eb1b1d0d8609b82e5006e094c420843b0f9e0d8410dc43b003e11041c88221043e1634278821b0c5109ee420811104f50d861598bd71b1d0b9601b84b3026e094c172801510821de40db833d10290b9609b85030b01)))) (q (q (ReplayFast.packedGroup 6 0x1060e78549008100a619e83390676064c0e7802905ae04e40f88179029a2a2c5298a5719f62b42014c0b300520bf42488533039e02b4027808714d2053406c850f056103660e784511135021e0598029078e0ff417e8491109e0cec51d84b1010e0682059c04f01fd02b605681cf1b4612c417e849101b202cc08a81050ae504562588029035203641e38447039e124419281ff09bd02ce01480d9078e073c248802707c20c9426f8115088e12c401481cf016504560e780d900520f1c1f0802702bd03662c58a911a0902ce0af81ff0351013e19c839b039e0cec1ad402980520cdc018c005013100a619d83390052124423d84b1039e0e6c23f804e8053073c19e8bcf0312062c17e8031056202b41668028812b062425881cf036a058c0bd814c810f0cc40dd4031867600c40c4818b010e012c014847b022a08cc109847f0962073c248839b009f146420b80d9009d021e0c48598806306240e78030808311740aa400583f215240028bff056a07e4002822504c606d4262848f010e020401b8040810f07942a4803909fe021c0fc8457006e07e4002841104c6131424783ef1be20454274822508261f4c1f680530f621d3c25c82a8810f07e41318005006e08940da84c5091e01fc020c41107de37c408a8df9013e09ba016c065178d001613181b509fe07942048095008207e411b83f10822089c23e83131aaa13cc22b807f0a9212ac1cf803703c200e45fc83dd05120ad423f8b81032606940e380c1016a035c6fc80c5010e00144df86b51369001600282bf0166100c295802c844f0fc423f81e50812069c04acb810249010602084490871010613181f9046e09c4255848f098a09f41ef82d903ca010414183090b2a02541cf8411044e0ac403284e9006e2fe42e987d285070ad466b4041895609f40f081a50892104402081bb01821612020c263036a020427f84ab082213d40dd8283008213ba141c27d091e0cac569427d88fe0fc2138c4ff09562e040b142378812152427f84130a36306c12f41f984c606d402f826303ca185c0da854909fe131424781f917120fbc11b8539042909be3e487bf06361d9a131c64f06f6190c131826f081217ec13885fb00ca13145e38a490cf909c631f818505f2196c326426f8822194a131c411006e194a0a8c45302a100f6125803d02a9096e24383ae835f0da40d7408f889609f40ad808e836b15240da4253835a133a00cc48b0d86132c0b5857100320532123c37d173d090e1bf83a1197d08fe2148cee840f03d419d81210dee0e2437a820701ea1234032850707021be42638c93039103d609084c9040e1bf438180f50e0a125466085e50b9608fc37b83890dea1c0435b81c8847f1c0c07a8705198217942e585bf092a048426482070dfa0ce410e81c90e02233435b86f481eb048410384c5047a12440e4823f05fe0da437d8387095203d437a423f847a131409086f906fe0e0c0e786fb0dea140444d423d82421bdc03283810479048611f833b02421bd410386fd047e105410e842f032e1bda11fc7030242081c37e86f5085e33bc38281c9098a13fc28c86f704e220ca090c2070392081c37e81210e01081e0f784110e0608fc10386ef0e062d7c04f8ae7006d081e24b86ff07b6081a11fc703006e1c0c03286ef01d61bb420486ff16ee10b4380423d86d21be2111c383044508d60e78de680ab0e3c02a4227839e118201cc1cf0071088e21582a2843b088c10e86f284470d24111421d84460d041138781043a1e6c11a81d70f4908d611387810446128c3ab84fd018e08f2113c7570446123428481cd06921bcc19d8797030a320411a421d844608741a486f2843b088c11e8757044e1e6c0508385047e1e641c8821d075a0e7c3d28d150d220fda11fc5b50ead08763ab821d1a5d08f619d8796846b15d43cc42278682088a0b3c0a102cd088e11187950f4210ac3d18037002e1e743d283d7092a33045ca85e50bc60894101841f0ead088e111879b044e1e940f7801684470ed43ab87a3046a0e6411f8409047a1e7c24b84b50bca178c2ae86e1044508d63d18065178e08d411fc79d022206f439f423581d61cfc21687a0844f138411380010f39089e3d18757198217942e5849502221cfc41887a08447108c1e9820682a7054c6d2853f013102260d68088843f12cc10f812307ce0aca10fc13711b1087606286a2838f06ec0e342079a9e00da100c61f0e7907d6442876483df10442ab41ed885a33ba0f3c765086e2392020c0c10081072610386fc838b0bac5c441c183ca185a0cdc1e509fe185c22b415d83ca0f0a06fccc10bca15ac033c39d039e019c06f855e805f140c648839d00aa05240e6807b084a07045c5802e8287089c10d411985aa13cc0e441178286148a07fc33b082d038e1398333065a045a047c4fd0942079c27b4065840201940c981ed0012023a032c19b00ca038c0f681ef023202ac1a240e388220802032c0650402023e208811880cb0d840328623075a0a92032c497096a17942b5806506c2038c0f6834501fe07441d6808e81c71d9425d85e50bde172c2b8857b00ca04ac0ae821d03a207d407181c4843b019409584c90a4210e4121880a82bb05740f6c1ed0403019409c82f305660e143dc41f9891e32320f6c361098e0df435341c18b66087a032c0650bed) (q (ReplayFast.packedGroup 6 0x2a1a05bc09b00e6123c0728a59015b06ac0bc81c8813701cc05684690d0605d40be82fb0a7e103c2258453013602dc331825d00f902de03981fd043a123c0568491147210140088027049608ec1b681db0269026e056840f043a114c557809b1556099c519409b80e6123c341848d08ee04dc1978ab1150e0e541dc82b280e701cc341848d0366123c24884770c420db400e8de5026a0764552407388da01cc0ad8159034d01ce3418083016e0d1c039809b041603042754073843a123c26d8491155e28cc1348267154e2aac122821300e502de247848d016d02be3398a32815b02bc056848d0d06123c05bc659037607243408a86815b1a0c05780b7015a119c23680bd03fa06a205ec46708da069205bc48d091e124423b836d0392010c3dc86270ec102be247848d075102b63418159091e12440928011004602941a380af015a072451480b7145d02b619f83470d0602b4139863b073e1244032848f056607241b580bb017a290a056c683091e123423b40a5891e123420b406d8986133a02ac1850b35012617c83a107620e4a01fc1d707c5007600e8039090a002c01f80650976179403680550166163c42086470c8a029402480a788520a02024c66710d60124290843b03a20f140cd4049830a21a432d82f900922152052c03f008a10b43eb406d8b1e02cc2e340558976179401f8065007202cc02a8065090a163c3228b6d00da0114214870c80db1c2c216873280ab171c5e3403983ca152401c403f803a12ec2f2803f03ca12a40b98038807f0da4242815718ee0514157858e803b002c0044015814a033409d8b48801704dc00a801d007e002c053403f839a32bc02f8250805f32a425d401d826e005406e86df1ae1002e171800b04da07840e68137073a00741104015875a0054062868d020d0056254802f002a140c27c866d07220154346803e80ab0b441d5403f872207440b6869d013e1a8a017c0150d0e010c05685030cf600bc1c78ca108d6119c02a84f902da05dc127402f8d0e010c056888109320da43af88b3070e0e2c6c7401586d202b43438043005e21041828df7002a041c06282a50f9e086c21a86dd05a20884077828909e220a42cb85d9121201946be402f8d0e02b41828df7050a01541618391039a005428184c500da01ec240805f0c1e00bc01f834701d9041e1c8850306ea0b4c1bb847306160b4427c8289195e05b2077ca0910be282c46e87ba812307c43b3800109fe024400080050f7e08743ef87c905f212a407787b102361e4a077c00503de019427f848b01d61d3c08387e2806303ac07781ef0061046e3d8842b0fc503be2088153036600dc209841101de194c020800081df00dc2098411039e0d6c06a80ee822b122c2d5410787b2018a082c0650f6e1d7c050831c81ff0794255807d051e15e410540058b2207bc00280090822194c20880ff064e0eca07fc1ef000a16440d9800901df2dac061870281c707bc20b40e1828e095a016c5f307aa00b206cc4c30a5d025626181d4805b130c270801704c213f4250848d005a11245a283c905960bd40e7832b02160542016c4e1002e09841f3833b048a15241a48341005a13f4262848d039e368c0ea809501c500b63da8017045e01940fa8017005a08bc03286330b52158c3648772805b08f43e540178f9600b406c8017082a1f2206cc41302362632031c42d030a0672016c21d005a104c03140a7802a14fa031c0a70c86018a053c00b00861f12031c06303c20884136406389661eaa016c063005a00dc00b402d805a029c35e81ef137628042158d8f06721c72053c02d006e26ec4fb8bd7140210ac6c78497081e27fa016c0d90eba044436580a7037e00b206cc75d0222002436580a7095607942ef81730949018e06c801706720a6c03180a90f89018e0708065178e018c42a842d1401018e0318d7281c3079425582e7073a10741e88173035e01f206cc4130439029e42c883901b2029c08340d987ae0e1c22186c102c1033609f80a48197122452740b383de0012056c1cd0a0604ba053c2310672211a022c0a7008a03ba053c4950862363c05680a70222018c10f8cc10bca172c3b2837f06c6016446540ad814e13ec03140a780c6029c0888cc10bca178c2e58c7b19961d7c1bf888f05fe1d940bf80591129029e2188111010f0edc3af406380ca02b2022c11100c612ec2f285ef0b7e15ac2e5857b015a0df40328387010e02cc022833d10f61bbc0fb8aad03a210e421a80a6816702a43b2830d044a02cc13c86b306ca04ec21a83f903e502ce0a4815c810f018c1bf8087111e1d94095835f0d6502b617b84ba814f1e9c3b240878976179414a82e300c9018e088875e80a7077c03e404f9a2a1d7a01dc04f0736073c06d8053037e00a401d83bf03d100ee02983bf064e0cdc19c839b067a013c17e8053013e0cec0df8029092206e4004803b18822c14031826904ca311c62182350c020b24199832f0d721aa41bc40638de624bc4d4899511ee033445440539506013e02780a7067a00a403180530362133c228851880a7013c06586da809f014c027802500c71b5466b405380520ce40e78053009f013c6b8806280a70e6c19d8009067a06e419b82fd056208941808239055a03840298b6b0de61ca439a8731070e121c4e4406385fa0ac419c80630491) (ReplayFast.packedGroup 6 0x163a057c119067a0164377811b01ee1fac44580af1129046e45d87ff11c202be0578be081ef03dc3744119822e1d640cc80ab0f0a1304118821d15de103c44a410b83ae042a08bc42f08621fbc21884bb0bc631ec1cb850b05d21fac3ff81330d41042e677841906fa375a083c84507122142078c3690ebe061404f80f10016007425d81950bca08942df856b020e217c505818712ad041e088830d10c503c63af886502221f6204ec397024e027204dc13701361f62077c1cd01db143403640e98a1a073c06e4027804e1ae2034c02700d1039e01384d681cb009c08540e1804e0fd206ec0270ae902fe01380be81b7009c36c40cf804e2bda060c02708c9025e01380968163009c569409d804e14f203cc02708a901ce01385fc80db009c26f406194e20aca009c01100260f9202dc83f022222d2016c009043a00b4030806d013a010c005805b123a1cdc31389ec80b7010c0e6805b0e5a1c2c4178725073a02dc399405b892a010c02380170d8a24242a5809f00e6016c3db4073808624240e6800b00e617942b5839700f2036a023c027008d027619b8043001613ec030809d123a2f043288cee813b010c016806109f6005c00580730bca179c242809d14e2016c436842d1435016e1d0805a813b15ac506885f099a343c02d814106ba2e7a039ccc10d3501b619e8027026e0e740e68061005a010c005850d09be15d400b84cf0f720db409a82f9070233041358cef0bca34242d680c506de106c2aa4061842e00b60218881005a002c46f8cc10bca15ac03087f70d761d92030c0270a1a002c02188df1982179c44081cb02f20c4400b8061050e3442030c48511660e2c146402d8016237c66085e318f617942b5875f0016237c3b2802d0d761fda016c027039a14340bc829f0aea005a015c20707e6168a00bc02b0f0e01b4030821d00e6005c19d8065005a02c420880c113b20274464822b03063432060c5f30eaa005a016c017069200b400b833b0e5500b60368389005a048205ec1d5043901b63d4801700da03f2058c01708221d7400b8061017a094c07e821d030a03044dd80b113b21c741158d0d06921cba060c017017a094c0d68baf0a76033c0708550817b00ac3c3406780ca0c5a015c75d005600b61a48016805700ac08880730f86019c01d820701f200b40b387b480cf019c072402d802e1f2c016802a81630cec00b40738682005a033c411002d018620a80168057005c20887c4802f1f24030802b0f9600740028017121e12ec2f285cb0ad606fc42a88c900ce13fc500812b085a0f6430282590841005e01587c90f9600740df8005002e0cdc039401780561f243e5801d037e0014088801680cf00ac3e587c9003a06fc033805910ae0444465406780561f2c3e4801d037e001405e88c9129e21544ff84bb0a4217942f781d10ad615ec0ee81f280c31f2405e8193001100ae3e4802b00c2011406084bb0bca16fc18682250b9607b414e8279053212dc3d4406189c2026401580c102561f2405e894f0c822322015c02b00c2073c3e484bb0bca15ac2ae80bd0162345404f8d71006e253c0338397007d02c6015806101821f2405e88c9111e03ac0f788af0ebe10ac1db402b80c2073c06087c9097617942e585bf092a02f4418802b016222bc44788cd0afe37d410e88bd06961d7a058c0c10f9212ec2f285bf061a089421483d70ad615742f18495173e107c1be803f016100ae060842901ce1f2424a84bb0bca172c0308831017a2f1c06e802b069a2eea073c061039e1f2425d85e50ad6157405e86ef0e2e091c01f4061817a206c06087c909c2244c21b885701ce0edc0cf806081cf214c0f780e58be6215206ec0ab0f9103360c280a481831f2425d85e318f6030437480e90d41030605e8950802f21643e484bb0bca16fc42a830d044a0f5c2ae84e1003a005c330883917d63452058c0bd0f921e140588932817b1f2409b80c10f9202f425d85e50b96002c3e5849510621f1a060c5f3017b1f2400586e70f89019e3e48a011982180c2f2809f0ad6019c4dd881f08562e7a05bccc10bca15ac30187f90a4d02be116834b043902b6117821c814b17bc2bd85e50ad6346c2a78c60813b10444874085873e0ef203ec51315cd01ce3f9804511910186264823f175900be504804510c1009e013807309a609dc0568685004e103c08c4027804e28a432f8027815a0cbc10e80ad073e123c2468491004e0184134826506b22adc1e48065005e0272030c48f0922091403e4027843a009c03e826500c101f652f80e51519009e013806194c203945474027891e124426c80fb043a01cc269826700fa0ba46888a93010a1c54013806101762992030ca9300e62a8c0568d2301ce14b455a8559089e05a40b7806102622a7a042ca9300e602b41268085089e039c55a407d89220874133829100e612341ab80b5015e2a8c03e8ab9049a045c520407d80e6134c22b848f0922136407d82790582029405682d5087e017c03e40af85da02b42468491091e136407d846908ce112405786d30526059434b40af856e02b410e8267073e12440328073091e136c246815508ee0acc5cb8134815b02b405780f3149902be07480ad94ce039454a409b8f7e08c43d8407380e6026c05681fd0cde03c405d8546815b02bc52c409b816e026c039848f015a))) (q (ReplayFast.packedGroup 6 0x14c007885b005d005620980090122008a006c007085e02740108043004a007401181d3023d002600484ff08760034204801508ae0a9413a840f0b1202040358040804309d427f84c50a32019200ac40d013900362078549001a1024206845d0139003610e800904ea0034010805100d601d417a837b002e1034204807d0016021c003824905b631ba004c4ff098a0a5c290801502b6012c21d84ff001207ec10580830b02085200ac4ff0876103422b80150092185a00ac4ff0876103422b82e10a420bb4249804b03c607940d98015029e00a2025c43b09fe1314204840d000e012c22b82b900e6009408881cf0051012e0258521054a056c03f8292809b03143444043824e143414b8043009a0b6401d8153011603a400b821d000e002c18685c50b26169c1118d3500f501360bc850d00861abc0a9803b024e0a5c122821d08ae0174026841707fe083407982108087002c091840f0146010c0bc88e30a6e0bc404980e9009e005a049cda50285010e20781cb02f2054c28681f1086a024c309804301ea06dc0c981550076049c03680d501a2040404d81711155026e003809b10b9010e19881691b4a010c038810e8087103c198835302f207440a98007086a072c051834f0c12369431b844100a602ac0748017093604b4021404f80a6054c00381cb02f2013c1d083c081570ce400740a98222001e00387d88123001c04840a7800e079a052c0070205028e00387de813b001c23b408d800e0232045c0070115021e00386c680fb001c372407b800e26d2034c0071085018600388b880b7001c49e4059800e226202ac0071189014e00387d2809f001c3f34049800e194a023c0071049011600388788087001c4ea403f800e239201bc0070f6100b600387fc8053001c3a74025800e1d9a011c0070f210076003877c801f001c3df400b800e1f8a004c39d01c1000e011800f004a000a003c009076a001c01b800b0052007403287b90fb614a4660809f0bca17b42d085ad0b7200b41ce80df00921d2400b83cf098e03bc3c5402d8016001c014801d0fb600dc00483b500ca33bc66081850f5a04dc21580a50f1500a601b80070016002401487db005a1eb41c3803f173e174201fc1bf108100b6005800700521f6c01b8009090a12ec0de85e50bce1d242b587d7085a149c53880c5041e005a014c00700160024259802d067a00a407a87491bea1e2c01f837f09f6005a01fc007001607b43eb402d80160ce4016400b801612cc0214037896600dc01f8043800a1b9a01fc0070ec100de00387610017007429240098012001c01b803f0ec2002c3c580070c9212ec2f2856b0fae010c0e78749030a04ac63081570fb5010e00387d70976179c24280430f5a10ac2eb828d0712005c3dc84c70d99010e2858397000e0ba407080450fb5002e003803f0ec200dc1cb800b039a02743ed8749016e1f5a01fc1ef006f12ec003875f0f9a00fc3c480430e8e00dc0c2807d003a01943ea81ed014900de00380370f99010e00380310f9900fe005800701321f32004c0090016010c01f875f0e8e1dd43ea818503b6341c2b6849d0fa100fe0f78007096600fa021c009000e02740a987cc807f00b43b0877706960d4c3dc862701e9001e01f803b000d00fe02384bb0bca168400e8043009e087402980171a6a1e1401f87b700aa1a644db40558976204c2f2403f808e12ec2f285a1009e087402980171a6a1e1400e80070086073c2b5855d0bce12141cb844d115a00fc4db4053809e010c1f382030086014c25d85e50b7e0c3400381cf01ce1edc25d85e5102626ca029c043009e087425d85e50b7e0f2c3f087ae809f0cfc00e80650086013c67787c107461eca027c043085e10a43d74047826e010e00381bd0085011625d85ef0af6346c5cc8912808712ec2f285cb0b7e001c3b284290145001e0038280805f01a400b4007805e002c1f38135005e12ec2f285bf061a08942e58137000e01640224007808e005c25d84290bce0f9c2428061005e010c25d85e50b7e04dc1868225073a05240e6850d00f603b402382e9178612dc0e2811319360b3c4438053086e09ec523874b000e292a023c047005d00ce1b98016805f0f9c2e884bb0bc6013c017805b00aa00cc21485c7019a21da019c02f0ba2013c02d84850b1e019425d85e300aa15742df80870066042c68a887710a20c5418640878ba212ec2f1804f005e016c02a85bf05de0ba410e80af05420c3407b4055890a1c3c41387eb10461e142c7849500a9016e02285d10222013c2e585bf015e1d94186822500b312dc13c829c805f12cc02c8339005e038c022402f866e00ba019c04f020e1ffa017c04f00b212ec2f385d107ce00bc3f587ff0b8e021a017c3e7090a029c02d801714e200cc01740a787ce10a432380ab10ed016e2df805b044a144c0ca404f8976179c2e885bf07ce121400e839b009e36b400b80a71082163c22685e102221972053c04b004231dc56a8045044a0c34335404f8152013c2e880a702ae011400e80590b7e016c1128b8b036903c61cd80e1032a034c120405b861a21ba027c4bb0bce17442ae83e709661214420805b071a0a3400b836901e2013a02dc3e71082007402c805b00661fbc19b8044820f045c08587ea81ef0f9c2428185014a0eec07b803300b221ca07bc3bb020e) (q (ReplayFast.packedGroup 6 0x33c26e40078006004c00580090002001c1018b06800f000c00580130012133c05e845315e600e40e780cf0db5000e00380030026002c00a8009000201dc122800f002200e457940118002004c0048d710489003e6b881c8801700540048001001e002c6138a4b16d6081a005c00f001208a40108011065e314c00a8001040e005c00581048023005400c8206801f00246ef8029001e004405d8bcb0033032400a80090031004606480150012004400cc01d16d5001e00f8006801f005410340078012006c00c80050026096c00b800710820004032858f0c0e0acc1b6803305ba002e007800a800f004c01184cf02721464003824504062c1c01380d515da052c5a6402797962c1c5c880b90186081a00cc39d0522133c002802d000e00bc01a8229003200c40158037004d00d60028453003300bc01b8c39006a2d2c06980c30031009e6218027160900ae6b585f90579006600c802a80730064037403780320fca003c801000d00ce00c862080630064105402f803207a2012c4c3000d008e25f8006803b01dc3718007097a0fbc04b4011800e130c00885cf0052303200bc023000e005c20884150fb602b4012813d003a200409a402d8a0a001a00bc007073a005c3d982f9074e10443ed402588521f92011c0010f81006600384c30031007e206800680370d040034019800e006426780fc8033001c00c80b5082200040048245000a07342848323026a08141048bcf02b605f4267801f0046006c1d082b3072e01e45e14023865e042405e401f800e1424267802c803709141018c528033001c20880150646072200ac349000d003e1d0801e8017001c251839f07420cd400b8d6b0065002620a80078002006c00380430139001e012802f0016008c0038065000a073c0468018800f003c00380050011001e01184e9001600c42ad85630aba31ec2bb81ef000e032c2658381003a02fc01b81d71a3605ac0888069072a047400a403783de001c0028111008900c668a80a1068603d2017c0130139002e00d80070852002a016c1cd002e01b2000c03b0676027419c833b0001002600481ef0139003600683288053099410e402784ce0872010c2690439005e1c88016803f0c1400b401d898e005a00dc0050dcd00562858d10801b0f9c18140098036002c05380a30012005404c82a70bba170c04c80070076015420783cb0439002600684c70012005a00dc04300b202641538007007e005400d8017003a1d7c0eb80bf14d6002c00f838303220184094844b0cad007e0eb858f0bea33742db86070ad2117c27683670575007600d80170086016404c82a7007e00540eb82428037002c263804300b202641538007007e00540eb800d0b1e17d42db8cdd0c0e15a413c801a801b04e405f800d00c9006e276845f073e01340e140098702002200ac00b085a10ac214802d00c203ac0034013800a0262006c03b005900060028000801300ec02a4005803600340098005082a1044420839d0012070419d80fa8013006c00284110026210420a800909fe005428d8d6b0d15005600284c3082a087400d8095044a104413a82b30026171c250801509fe131400f8351003a06040c780db1469007e2e384a10392031c19d8644803b001400d8411002621041ce841d098a33242e3800d09920d4432280ff16ce01c402f809f07da035c16f821506e22d12009c00d000a104413a84ff098a004c00e87b70a320aca00ec013000a005427f84c5003a20040df837d0692128410381150eb5007600280130822007419d87b8803b121c00a801303ca001420a821d001200743ad87390ec618c41a886ef01f220743ac81c1003e005c1bf8665010a176a00fc4c5000a332417f80f11bb608943b2827904fe35a414e401d890e001400a801303ca105410e84a1001213fc08887430c5a0d4410380f9103a04543a0837f0382005c078851b01b1004e002841509fe10442628013052e073c1aa8017061e080c09e4013802a09d400284a1082213fc1598013018e0d240e44013800a105410e8275061e01940cb8012800b001400dc0390019005600a801d0012028c27f84c5003e00c414b81bf000e016c00d8784803f003400a801d00b2011c05980a8803b00340f0826d089607aa00ac015003a0224006401d802a06fc26284ff052e105410e801d021a073c06e80170f0a0be4400837d001209d400f889511160804033401f803e21d431983490e31007e2d285c30f1a015c3c1401d802a06fc3c284ff039e037400b841111260d242da871a802b00340d184110c41004e01284110ec100462618c0e801b0034250800909fe131420a85490052004c008832b09ea005410e84110986112400e81d4802b0034250801509fe00a42628009082a15240098011065613d4183821d004210440e781b1003e112401e81d48027009c12f40118a92003425084ff0022073c6d1845d01ca0532008c00d002a00a40088415043a104413a84c3043201bc1034011801a105401084a10822002426280c104aa092c008818d002602c2014c3490019008619d800c803f0054047800c803b1b8c5b581c8802b005400684ff09860fa200ac01f0aa50036002829b00190016012800b002a001405240158916002405183d904ea13fc03284a900c600a2006c037001a00540068413043a0014005827509fe) (ReplayFast.packedGroup 1 0x94002801b003e002c000832f15b603cc58740018006004c0058015000e07240098015001200040e784cf160e02f4016800d08a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22417 : (runProg 6 (evenMask 217) (s22417,get4 s22417 0) p22417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h15 h18 h20 h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22417 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5209,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1643,(R Z5824 u117 117),Z1643,Z1643⟩,⟨(R u116 Z2646 116),(R Z7416 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3879⟩,⟨⟨(R u71 Z364 71),(R Z5321 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1898,(R Z6300 u80 80),Z1898,Z1898⟩,(R u121 Z2963 121),(R Z4310 u90 90)⟩,⟨⟨(R u1 Z823 1),Z5459,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2117 121),(R (R Z6792 u68 68) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3293 126),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨Z1235,Z5667,Z1235,Z1235⟩,⟨(R u62 Z2354 62),Z7101,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3644,(R (R Z5115 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5242,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z1704 65),(R Z5871 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2741 u61 61),Z7572,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4026⟩,⟨⟨Z456,(R Z5355 u90 90),Z456,Z456⟩,⟨Z1937,Z6508,Z1937,Z1937⟩,(R u121 Z3045 121),Z4462⟩,⟨⟨Z961,Z5502,Z961,Z961⟩,⟨(R u108 Z2166 108),(R Z6866 u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3339,Z4843⟩,⟨⟨Z1389,Z5700,Z1389,Z1389⟩,⟨Z2404,Z7151,Z2404,Z2404⟩,Z3708,(R (R (R Z5134 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5264 u117 117),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1757,Z6082,Z1757,Z1757⟩,⟨(R u120 Z2859 120),(R Z7733 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u108 Z588 108),(R Z5376 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1974 u118 118),(R Z6725 u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u108 Z3116 108),Z4524⟩,⟨⟨(R u18 Z1083 18),Z5609,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6916 u75 75),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3488,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5731,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7220 u75 75),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3778,(R (R Z5156 u20 20) u84 84)⟩⟩,⟨⟨⟨Z289,Z5293,Z289,Z289⟩,⟨Z1818,(R Z6206 u75 75),Z1818,Z1818⟩,⟨(R u57 Z2945 57),(R Z7760 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4224⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5411 u90 90),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u120 Z2059 120),(R (R Z6758 u68 68) u75 75),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3211,(R Z4660 u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z5639 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2304,(R Z7050 u75 75),Z2304,Z2304⟩,Z3569,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩,⟨⟨Z1586,Z5768,Z1586,Z1586⟩,⟨(R u121 Z2547 121),(R Z7269 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3854,(R (R Z5186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5215,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1658 u80 80),Z5838,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7437 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3884⟩,⟨⟨(R u1 Z389 1),(R Z5340 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1920 u117 117),(R Z6314 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u62 (R u57 Z2971 57) 62),Z4328⟩,⟨⟨(R u65 Z854 65),Z5467,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6841 u28 28) u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3303 126),Z4772⟩,⟨⟨(R u121 Z1276 121),Z5681,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2365 62),Z7110,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3661,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5247,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1714,(R (R Z5962 u68 68) u75 75),Z1714,Z1714⟩,⟨(R u62 Z2777 62),(R Z7594 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4046⟩,⟨⟨(R u78 Z477 78),(R Z5361 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1950,(R Z6540 u28 28),Z1950,Z1950⟩,(R u121 (R u107 Z3056 107) 121),Z4474⟩,⟨⟨Z1023,Z5592,Z1023,Z1023⟩,⟨Z2187,(R Z6884 u75 75),Z2187,Z2187⟩,Z3353,Z4857⟩,⟨⟨(R Z1393 u75 75),Z5707,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2435,(R Z7175 u75 75),Z2435,Z2435⟩,Z3715,(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z5270,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1761,Z6138,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7738 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5391 u90 90),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u71 Z2010 71),(R Z6737 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3191 62),Z4552⟩,⟨⟨Z1110,Z5615,Z1110,Z1110⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6982 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3498,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R u29 Z1473 29) u61 61),Z5737,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u108 Z2485 108),(R (R Z7248 u28 28) u75 75),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3801,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z296,Z5298,Z296,Z296⟩,⟨Z1831,(R Z6224 u75 75),Z1831,Z1831⟩,⟨(R u121 Z2951 121),Z7771,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4238 u117 117)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5435,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u120 Z2070 120),(R (R Z6764 u68 68) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R (R Z3233 u61 61) u64 64),(R Z4720 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z5648 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2316 u61 61),(R Z7071 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3589,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1602 u79 79) u93 93),(R Z5775 u117 117),(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨Z2566,(R Z7278 u75 75),Z2566,Z2566⟩,Z3861,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5220,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z1674 1),Z5846,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7448 u28 28) u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5345 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1924,(R Z6328 u80 80),Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126),Z4344⟩,⟨⟨(R u18 Z882 18),Z5486,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z2141,(R (R Z6847 u28 28) u68 68),Z2141,Z2141⟩,Z3317,(R Z4793 u90 90)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5687,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7129 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3675,(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5252,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1729,(R (R Z5972 u68 68) u80 80),Z1729,Z1729⟩,⟨(R u62 Z2790 62),(R Z7646 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u15 Z499 15),(R Z5366 u90 90),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1955,(R Z6558 u28 28),Z1955,Z1955⟩,(R u121 (R u107 Z3060 107) 121),Z4486⟩,⟨⟨(R Z1072 u117 117),Z5598,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6894,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3372,Z4887⟩,⟨⟨(R (R Z1441 u84 84) u90 90),Z5712,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u107 Z2444 107),(R Z7185 u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3739,(R (R Z5146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5276,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1768,(R Z6182 u75 75),Z1768,Z1768⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7743 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u78 Z687 78),(R Z5396 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u71 Z2019 71),(R Z6747 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3199 126),Z4570⟩,⟨⟨(R Z1126 u118 118),(R Z5628 u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2284 108),(R (R Z7038 u75 75) u80 80),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3521,(R (R Z5072 u20 20) u84 84)⟩,⟨⟨Z1553,(R Z5748 u117 117),Z1553,Z1553⟩,⟨(R Z2504 u80 80),(R (R Z7252 u28 28) u75 75),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3823,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5305,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 Z1847 116),Z6248,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),Z7809,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5441,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u120 Z2075 120),(R (R Z6782 u68 68) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3255,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),Z5655,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨Z2336,(R Z7077 u80 80),Z2336,Z2336⟩,Z3596,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z1606,(R Z5784 u117 117),Z1606,Z1606⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z7299 u80 80),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3866,(R Z5198 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5237,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z1695 65),(R Z5858 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2722,(R Z7463 u80 80),Z2722,Z2722⟩,Z4006⟩,⟨⟨(R u65 Z422 65),(R Z5350 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1929,(R Z6348 u80 80),Z1929,Z1929⟩,(R u57 Z3022 57),Z4364⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5494,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z2159 u44 44),(R Z6853 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3325,Z4831⟩,⟨⟨Z1368,Z5693,Z1368,Z1368⟩,⟨(R u126 Z2391 126),(R Z7136 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696,(R (R Z5130 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z5260,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1746,(R Z6004 u68 68),Z1746,Z1746⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),(R Z7688 u28 28),(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨Z548,(R Z5371 u90 90),Z548,Z548⟩,⟨Z1965,Z6654,Z1965,Z1965⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4498 u117 117)⟩,⟨⟨Z1076,Z5603,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6909 u75 75),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3413,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z1445 u84 84),Z5725,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2463,(R (R Z7194 u75 75) u80 80),Z2463,Z2463⟩,Z3762,(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5288 u117 117),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R Z6194 u28 28) u75 75),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨(R u57 Z2936 57),(R Z7749 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4206⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5401 u90 90),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z2030,(R (R Z6753 u68 68) u75 75),Z2030,Z2030⟩,(R u126 Z3205 126),Z4630⟩,⟨⟨(R u71 Z1161 71),Z5633,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,(R Z7045 u75 75),Z2295,Z2295⟩,Z3550,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩,⟨⟨Z1560,Z5762,Z1560,Z1560⟩,⟨(R u57 Z2518 57),(R Z7262 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835,(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5312,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1871,Z6276,Z1871,Z1871⟩,(R u121 Z2959 121),(R Z4288 u90 90)⟩,⟨⟨Z777,Z5454,Z777,Z777⟩,⟨(R u57 Z2089 57),(R (R Z6786 u68 68) u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3260,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R u120 Z1223 120),Z5661,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2346,Z7096,Z2346,Z2346⟩,Z3616,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨Z1633,Z5818,Z1633,Z1633⟩,⟨(R Z2635 u52 52),Z7367,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3875,(R Z5203 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1650,(R Z5833 u117 117),Z1650,Z1650⟩,⟨(R u116 Z2647 116),(R Z7418 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3880⟩,⟨⟨(R u71 Z370 71),(R Z5322 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1899,(R Z6304 u80 80),Z1899,Z1899⟩,(R u121 Z2964 121),Z4318⟩,⟨⟨(R u65 Z849 65),(R Z5460 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2119 121),(R Z6806 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3294 126),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z5668 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 Z2356 62),Z7104,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3649,(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5243 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1706,(R Z5956 u68 68),Z1706,Z1706⟩,⟨(R Z2743 u61 61),(R Z7588 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4030⟩,⟨⟨(R Z462 u14 14),(R Z5356 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1945,Z6514,Z1945,Z1945⟩,(R u121 (R u107 Z3047 107) 121),Z4466⟩,⟨⟨(R Z964 u84 84),(R Z5505 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2173 108),(R Z6869 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3341,Z4849⟩,⟨⟨(R Z1390 u75 75),Z5701,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2428 107),Z7153,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3710,(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5266,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1758,(R Z6102 u75 75),Z1758,Z1758⟩,⟨(R u120 Z2860 120),(R Z7734 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R Z5377 u90 90),(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R Z1975 u118 118),(R Z6726 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u116 (R u108 Z3117 108) 116),Z4528⟩,⟨⟨(R u18 Z1088 18),Z5610,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6933 u80 80),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3489,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5732,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7222 u75 75),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3780,(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z5294 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1819,(R Z6212 u75 75),Z1819,Z1819⟩,⟨(R u57 Z2947 57),(R Z7762 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4226⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5414 u90 90) u117 117),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u120 Z2062 120),(R (R Z6759 u68 68) u75 75),(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3228,Z4666⟩,⟨⟨(R u71 Z1171 71),(R Z5643 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R Z7052 u75 75),Z2306,Z2306⟩,Z3570,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩,⟨⟨Z1588,(R Z5770 u117 117),Z1588,Z1588⟩,⟨(R u121 Z2548 121),(R Z7271 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3858,(R (R (R Z5188 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1659,(R Z5839 u117 117),Z1659,Z1659⟩,⟨(R u116 Z2695 116),(R (R Z7444 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3885⟩,⟨⟨(R u1 Z392 1),(R Z5341 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1921 u117 117),(R Z6316 u80 80),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 (R u57 Z2972 57) 62),Z4330⟩,⟨⟨(R u65 Z856 65),Z5471,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2126 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u120 Z3304 120) 126),Z4778⟩,⟨⟨(R u121 Z1277 121),(R Z5683 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z7120,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,Z5248,Z35,Z35⟩,⟨Z1723,(R (R Z5964 u68 68) u75 75),Z1723,Z1723⟩,⟨(R u62 Z2780 62),(R Z7633 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u78 Z479 78),(R Z5362 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1951,(R Z6542 u28 28),Z1951,Z1951⟩,(R u121 Z3057 121),Z4476⟩,⟨⟨(R u29 Z1032 29),Z5593,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6886 u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3355,Z4860⟩,⟨⟨Z1426,Z5709,Z1426,Z1426⟩,⟨(R u107 Z2438 107),(R Z7179 u75 75),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3733,(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5271,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1762,(R Z6172 u75 75),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z7740 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u78 Z683 78),(R Z5392 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u71 Z2012 71),(R (R Z6738 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4558⟩,⟨⟨Z1116,Z5616,Z1116,Z1116⟩,⟨(R u108 Z2279 108),(R Z6992 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3501,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u126 Z1541 126),(R Z5739 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2486 108),(R (R Z7249 u28 28) u75 75),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3803,(R (R Z5171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5299 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z6232 u75 75),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2952 121),Z7777,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),Z5436,(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z2071,(R (R Z6769 u28 28) u68 68),Z2071,Z2071⟩,(R (R Z3234 u61 61) u64 64),Z4730⟩,⟨⟨Z1182,(R Z5649 u117 117),Z1182,Z1182⟩,⟨(R Z2318 u61 61),(R (R Z7072 u28 28) u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3591,(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R (R Z1603 u79 79) u93 93),Z5777,(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u18 Z2570 18),(R Z7284 u75 75),(R u18 Z2570 18),(R u18 Z2570 18)⟩,Z3862,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5221,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z1689 65),(R Z5848 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7450 u28 28) u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3990⟩,⟨⟨(R u1 Z405 1),(R Z5346 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1925,(R Z6330 u80 80),Z1925,Z1925⟩,Z3018,Z4350⟩,⟨⟨(R u18 Z884 18),Z5487,(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z2145,(R Z6848 u68 68),Z2145,Z2145⟩,Z3318,Z4806⟩,⟨⟨Z1341,(R Z5689 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2386 126),(R Z7130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3677,(R (R Z5126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5254 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1740,(R (R Z5990 u28 28) u68 68),Z1740,Z1740⟩,⟨(R u62 Z2792 62),(R Z7649 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R Z5367 u90 90),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,Z3071,Z4488⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5600,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z6902 u75 75) u80 80),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3373,(R Z4890 u117 117)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z5713 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2451 u79 79),(R (R Z7189 u75 75) u80 80),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3756,(R (R Z5147 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,Z5285,Z247,Z247⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R Z6184 u75 75),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7745 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u78 Z695 78),(R Z5397 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u71 Z2022 71),(R (R Z6748 u68 68) u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3200 126),Z4582⟩,⟨⟨(R (R Z1127 u82 82) u118 118),Z5630,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u108 Z2286 108),(R Z7041 u75 75),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3545,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩,⟨⟨(R u29 Z1554 29),(R Z5749 u117 117),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2507,(R (R Z7254 u28 28) u75 75),Z2507,Z2507⟩,Z3824,(R (R Z5176 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5306,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6252,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2956 121),Z7824,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5443,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u120 Z2076 120),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3257,(R (R Z4756 u20 20) u84 84)⟩,⟨⟨(R u120 Z1212 120),Z5657,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2342,(R Z7079 u80 80),Z2342,Z2342⟩,Z3613,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5785 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z7300 u80 80),Z2613,Z2613⟩,Z3868,(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5239,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z1698 65),(R Z5859 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2725,(R Z7465 u80 80),Z2725,Z2725⟩,Z4010⟩,⟨⟨(R u65 Z430 65),(R Z5351 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1930,Z6424,Z1930,Z1930⟩,(R u57 Z3029 57),Z4366⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5495 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2161,(R Z6857 u68 68),Z2161,Z2161⟩,Z3326,Z4832⟩,⟨⟨Z1372,(R Z5694 u117 117),Z1372,Z1372⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7138,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3703,(R (R Z5131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5261,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1750,(R Z6012 u68 68),Z1750,Z1750⟩,⟨(R u120 Z2856 120),(R Z7689 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨Z551,(R Z5372 u90 90),Z551,Z551⟩,⟨Z1968,(R (R Z6714 u68 68) u75 75),Z1968,Z1968⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z4506⟩,⟨⟨(R u18 Z1077 18),(R Z5604 u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6910 u75 75),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3417,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z1446 u84 84) u90 90),Z5726,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2469,(R (R Z7195 u75 75) u80 80),Z2469,Z2469⟩,Z3763,(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),Z5290,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u107 Z1805 107),(R Z6198 u75 75),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2939 57),(R Z7751 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4208⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5402 u90 90),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z2041,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2041,Z2041⟩,(R u126 Z3206 126),Z4632⟩,⟨⟨(R u71 Z1163 71),(R Z5634 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2297,(R Z7046 u75 75),Z2297,Z2297⟩,Z3563,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩,⟨⟨(R u29 Z1566 29),Z5763,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2535 121),(R Z7265 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3837,(R (R Z5182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5316 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1879,Z6284,Z1879,Z1879⟩,(R u121 Z2960 121),(R Z4292 u90 90)⟩,⟨⟨Z811,Z5456,Z811,Z811⟩,⟨(R Z2105 u43 43),(R (R Z6787 u68 68) u80 80),(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3261,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u120 Z1224 120),Z5664,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2347,(R Z7097 u28 28),Z2347,Z2347⟩,Z3619,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩,⟨⟨Z1634,Z5821,Z1634,Z1634⟩,⟨(R u116 Z2642 116),(R Z7412 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3876,(R (R Z5204 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5212,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1655 u80 80),(R Z5834 u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u116 Z2649 116),(R (R Z7424 u28 28) u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3881⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z5325 u90 90),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1902,(R Z6308 u80 80),Z1902,Z1902⟩,(R u62 (R u57 Z2966 57) 62),Z4322⟩,⟨⟨(R u65 Z851 65),Z5462,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6839 u28 28) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 (R u120 Z3301 120) 126),(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),Z5670,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u62 Z2360 62),Z7106,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3651,(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1712,(R Z5957 u68 68),Z1712,Z1712⟩,⟨(R Z2744 u61 61),(R Z7589 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4034 u117 117)⟩,⟨⟨(R u78 Z467 78),(R Z5357 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1946,(R Z6534 u28 28),Z1946,Z1946⟩,(R u121 Z3048 121),Z4470⟩,⟨⟨(R Z966 u84 84),Z5508,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2175 108),(R Z6875 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3351,Z4853⟩,⟨⟨(R Z1391 u75 75),(R Z5703 u117 117),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2430,Z7160,Z2430,Z2430⟩,Z3712,(R (R Z5137 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5267,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1759,(R Z6104 u75 75),Z1759,Z1759⟩,⟨(R Z2877 u117 117),(R Z7735 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z599,(R Z5380 u90 90),Z599,Z599⟩,⟨(R Z1976 u118 118),(R (R Z6731 u68 68) u75 75),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4540 u117 117)⟩,⟨⟨(R u18 Z1089 18),Z5611,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6939 u80 80),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3491,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5734 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u108 Z2481 108),(R Z7232 u75 75),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3782,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5296,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1822,(R Z6214 u75 75),Z1822,Z1822⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7767 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4228⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5417 u90 90),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u120 Z2064 120),(R (R Z6761 u68 68) u75 75),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3231,Z4668⟩,⟨⟨(R u71 Z1172 71),Z5645,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2308,Z7065,Z2308,Z2308⟩,Z3572,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩,⟨⟨Z1597,Z5772,Z1597,Z1597⟩,⟨(R Z2556 u117 117),(R Z7273 u75 75),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3859,(R (R (R Z5189 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5217,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z1668 1),Z5842,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7445 u28 28) u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3886⟩,⟨⟨(R u1 Z395 1),(R Z5342 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1922 u117 117),(R Z6318 u80 80),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u126 (R u121 Z2992 121) 126),Z4332⟩,⟨⟨(R Z859 u82 82),Z5472,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u121 Z2128 121),(R (R Z6843 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4780 u117 117)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z5685,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2380 126),Z7121,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3668,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5250,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1724,(R Z5968 u68 68),Z1724,Z1724⟩,⟨(R u62 Z2781 62),(R Z7643 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u78 Z484 78),(R Z5363 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1952,(R Z6549 u28 28),Z1952,Z1952⟩,(R u121 (R u107 Z3058 107) 121),Z4482⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5594 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6888,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3357,Z4862⟩,⟨⟨Z1427,Z5710,Z1427,Z1427⟩,⟨(R u107 Z2439 107),(R Z7181 u75 75),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3735,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5273 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1763,(R (R Z6174 u75 75) u80 80),Z1763,Z1763⟩,⟨(R u120 Z2914 120),(R Z7741 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u78 Z684 78),(R (R Z5393 u90 90) u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u71 Z2016 71),(R Z6742 u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3195 126),Z4560⟩,⟨⟨(R (R Z1124 u82 82) u118 118),Z5625,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R u108 Z2281 108),(R Z6993 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3505,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R u126 (R u78 Z1542 78) 126),Z5741,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2488,(R (R Z7250 u28 28) u75 75),Z2488,Z2488⟩,Z3805,(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5302,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z6236 u80 80),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2953 121),Z7800,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4246⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5438,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u120 Z2072 120),(R Z6776 u68 68),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5652,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2319 u61 61),(R Z7075 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3593,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R Z1604 u79 79),Z5778,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2581 u52 52),(R Z7294 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3863,(R Z5196 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5235,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z1692 65),(R Z5849 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7452 u28 28) u80 80),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3998⟩,⟨⟨(R u65 Z418 65),(R Z5347 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1927,(R Z6338 u80 80),Z1927,Z1927⟩,(R u57 Z3019 57),(R Z4356 u117 117)⟩,⟨⟨(R (R u18 Z887 18) u20 20),Z5488,(R (R u18 Z887 18) u20 20),(R (R u18 Z887 18) u20 20)⟩,⟨Z2154,(R Z6849 u68 68),Z2154,Z2154⟩,Z3319,Z4811⟩,⟨⟨Z1358,Z5691,Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R Z7131 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3689,(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5256,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1743,(R (R Z5992 u28 28) u68 68),Z1743,Z1743⟩,⟨Z2825,(R Z7651 u28 28),Z2825,Z2825⟩,(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z546,(R Z5368 u90 90),Z546,Z546⟩,⟨Z1961,Z6582,Z1961,Z1961⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4490⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5601,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6904 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3375,Z4892⟩,⟨⟨(R Z1443 u90 90),Z5715,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2454,(R (R Z7191 u75 75) u80 80),Z2454,Z2454⟩,Z3759,(R (R Z5149 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),Z5286,(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z6188 u75 75),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u120 Z2924 120),(R Z7747 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩,(R Z4192 u90 90)⟩,⟨⟨(R u78 Z696 78),(R Z5398 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u71 Z2023 71),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3202 126),Z4586⟩,⟨⟨(R (R Z1128 u82 82) u118 118),Z5631,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u108 Z2288 108),(R Z7042 u75 75),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3546,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩,⟨⟨(R u29 (R u15 Z1556 15) 29),Z5752,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u57 Z2509 57),(R Z7258 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830,(R (R Z5177 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5308 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6268,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2957 121),(R Z4276 u90 90)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5448,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z2078,(R (R Z6784 u68 68) u80 80),Z2078,Z2078⟩,Z3258,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R u120 Z1217 120),Z5658,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2344,(R Z7081 u80 80),Z2344,Z2344⟩,Z3614,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5788,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7359 u28 28),Z2632,Z2632⟩,Z3873,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z1700 65),(R Z5864 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z7469 u80 80),Z2735,Z2735⟩,Z4018⟩,⟨⟨(R Z436 u75 75),(R Z5352 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1931,Z6432,Z1931,Z1931⟩,(R u57 Z3031 57),Z4422⟩,⟨⟨Z954,Z5498,Z954,Z954⟩,⟨(R Z2162 u44 44),(R Z6858 u68 68),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3327,Z4838⟩,⟨⟨Z1378,Z5696,Z1378,Z1378⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7146,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3706,(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5262,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1755,(R Z6018 u68 68),Z1755,Z1755⟩,⟨(R u120 Z2857 120),(R Z7691 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z557,(R Z5374 u90 90),Z557,Z557⟩,⟨(R Z1971 u118 118),(R (R Z6716 u68 68) u80 80),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u116 (R u108 Z3105 108) 116),Z4510⟩,⟨⟨Z1079,Z5606,Z1079,Z1079⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6911 u75 75),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3427,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R u29 Z1461 29),(R Z5728 u117 117),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z7197 u75 75) u80 80),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3775,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5291,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u107 Z1808 107),(R Z6200 u75 75),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2940 57),(R Z7753 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4212⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5406 u90 90),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R Z6756 u68 68) u75 75),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,(R u126 Z3209 126),(R Z4636 u117 117)⟩,⟨⟨(R u71 Z1165 71),Z5636,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2299,(R Z7047 u75 75),Z2299,Z2299⟩,Z3564,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩,⟨⟨(R u29 (R u15 Z1569 15) 29),Z5766,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u121 Z2541 121),(R Z7266 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3839,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u79 79),(R Z5317 u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6292,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u121 Z2961 121),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5457,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6788 u68 68) u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3291 126),(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u120 Z1228 120),Z5665,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2348,Z7098,Z2348,Z2348⟩,Z3620,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨Z1637,Z5822,Z1637,Z1637⟩,⟨(R u116 Z2643 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3877,(R Z5206 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5214,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1656 u80 80),Z5837,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2665,(R Z7427 u80 80),Z2665,Z2665⟩,Z3882⟩,⟨⟨Z387,(R Z5326 u90 90),Z387,Z387⟩,⟨Z1908,(R (R Z6310 u28 28) u80 80),Z1908,Z1908⟩,(R u62 (R u57 Z2970 57) 62),Z4324⟩,⟨⟨(R u65 Z853 65),Z5466,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6840 u28 28) u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3302 126),(R Z4768 u90 90)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),Z5671,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u62 Z2362 62),(R Z7108 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3656,(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1713,(R Z5958 u68 68),Z1713,Z1713⟩,⟨(R Z2745 u61 61),(R Z7591 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4042⟩,⟨⟨(R u78 Z473 78),(R Z5358 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1949,(R Z6538 u28 28),Z1949,Z1949⟩,(R u121 Z3055 121),Z4472⟩,⟨⟨(R Z968 u84 84),Z5588,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 Z2177 108),(R Z6882 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3352,(R Z4855 u117 117)⟩,⟨⟨(R Z1392 u75 75),(R Z5704 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u107 Z2433 107),Z7164,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3713,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z5269,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨Z1760,(R Z6112 u80 80),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7736 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u78 Z632 78),(R Z5381 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u71 Z2007 71),(R (R Z6733 u68 68) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R u121 Z3156 121) 126),Z4548⟩,⟨⟨Z1105,(R Z5613 u117 117),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2277 107) 108),(R Z6972 u28 28),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3493,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5736,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2482,(R Z7243 u75 75),Z2482,Z2482⟩,Z3789,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5297,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1825,(R Z6222 u75 75),Z1825,Z1825⟩,⟨(R u121 Z2949 121),Z7769,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4232⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5433,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u120 Z2068 120),(R (R Z6763 u68 68) u75 75),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R Z3232 u61 61) u64 64),Z4702⟩,⟨⟨(R u71 Z1174 71),Z5646,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z7070 u80 80),Z2310,Z2310⟩,Z3579,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R Z1600 u79 79) u93 93),Z5773,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2560,(R Z7275 u75 75),Z2560,Z2560⟩,Z3860,(R (R Z5192 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5218 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z1672 1),Z5845,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7446 u28 28) u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u1 Z396 1),(R Z5344 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1923 u117 117),(R Z6322 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 (R u121 Z2996 121) 126),Z4340⟩,⟨⟨(R u18 Z873 18),Z5482,(R u18 Z873 18),(R u18 Z873 18)⟩,⟨Z2136,(R (R Z6845 u28 28) u68 68),Z2136,Z2136⟩,(R u126 Z3306 126),Z4783⟩,⟨⟨(R u18 Z1296 18),Z5686,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u126 Z2382 126),(R Z7128 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3672,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5251,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1726,(R (R Z5970 u68 68) u80 80),Z1726,Z1726⟩,⟨(R u62 Z2789 62),(R Z7644 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z490 u90 90),(R Z5365 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1954,(R Z6550 u28 28),Z1954,Z1954⟩,(R u121 Z3059 121),Z4484⟩,⟨⟨Z1050,Z5596,Z1050,Z1050⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6893,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3359,Z4877⟩,⟨⟨Z1439,Z5711,Z1439,Z1439⟩,⟨Z2441,(R Z7183 u75 75),Z2441,Z2441⟩,Z3737,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5275,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1764,(R (R Z6176 u75 75) u80 80),Z1764,Z1764⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7742 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u78 Z686 78),(R Z5395 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u71 Z2018 71),(R Z6745 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3198 126),Z4564⟩,⟨⟨(R (R Z1125 u82 82) u118 118),Z5626,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u108 Z2282 108),(R Z6998 u28 28),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3519,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u126 (R u78 Z1546 78) 126),Z5742,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u108 Z2491 108),(R (R Z7251 u28 28) u75 75),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3806,(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5303 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1845,Z6244,Z1845,Z1845⟩,⟨(R u121 Z2954 121),Z7803,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5439 u117 117),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u120 Z2073 120),(R (R Z6780 u68 68) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3247,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5653,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2320 u61 61),(R Z7076 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3594,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R (R Z1605 u79 79) u93 93),Z5781,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R u116 Z2589 116),(R (R Z7297 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3864,(R Z5197 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z1694 65),Z5852,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7461 u80 80),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z4002⟩,⟨⟨(R u65 Z421 65),(R (R Z5348 u90 90) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1928,(R Z6340 u80 80),Z1928,Z1928⟩,(R u57 Z3020 57),Z4362⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5492,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R Z2157 u44 44),(R Z6851 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3323,Z4830⟩,⟨⟨(R Z1364 u28 28),Z5692,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7132 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3690,(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5258,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1744,(R Z6000 u68 68),Z1744,Z1744⟩,⟨Z2836,Z7654,Z2836,Z2836⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z547,(R (R Z5369 u90 90) u117 117),Z547,Z547⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4494⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5602,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z6907 u28 28) u75 75),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3378,Z4893⟩,⟨⟨(R (R Z1444 u84 84) u90 90),Z5716,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2458,(R (R (R Z7192 u28 28) u75 75) u80 80),Z2458,Z2458⟩,Z3760,(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z5287,(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z6192 u75 75),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7748 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z4196⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5399 u90 90) u117 117),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z2024,(R (R Z6751 u68 68) u75 75),Z2024,Z2024⟩,(R u126 Z3203 126),Z4624⟩,⟨⟨(R u71 Z1158 71),Z5632,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2294 108),(R (R Z7043 u28 28) u75 75),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3547,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩,⟨⟨(R u29 Z1557 29),Z5761,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u57 Z2512 57),(R Z7260 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5309 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6272,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2958 121),(R Z4284 u90 90)⟩,⟨⟨(R u15 Z764 15),Z5452,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,(R (R Z6785 u68 68) u80 80),Z2083,Z2083⟩,Z3259,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z1222,(R Z5659 u117 117),Z1222,Z1222⟩,⟨Z2345,Z7095,Z2345,Z2345⟩,Z3615,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5817,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7361 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3874,(R Z5202 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5241,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z1701 65),Z5868,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2740 u61 61),(R Z7471 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4022⟩,⟨⟨Z440,(R Z5353 u90 90),Z440,Z440⟩,⟨Z1936,Z6474,Z1936,Z1936⟩,(R u57 Z3033 57),(R Z4456 u117 117)⟩,⟨⟨Z958,Z5501,Z958,Z958⟩,⟨(R u108 Z2164 108),(R Z6860 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3333,Z4839⟩,⟨⟨(R Z1388 u75 75),(R Z5698 u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2401,Z7149,Z2401,Z2401⟩,Z3707,(R (R Z5133 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5263,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1756,(R Z6020 u68 68),Z1756,Z1756⟩,⟨(R u120 Z2858 120),(R Z7696 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5375 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1972,(R Z6723 u68 68),Z1972,Z1972⟩,(R u116 (R u108 Z3114 108) 116),Z4516⟩,⟨⟨(R u18 Z1082 18),Z5607,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6912 u75 75),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3434,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u29 Z1464 29),Z5730,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7219 u75 75),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3776,(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5292,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1814,(R Z6202 u75 75),Z1814,Z1814⟩,⟨(R u57 Z2941 57),(R Z7756 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4216⟩,⟨⟨(R u78 Z703 78),(R Z5407 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R Z6757 u68 68) u75 75),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,(R u126 (R Z3210 u118 118) 126),Z4648⟩,⟨⟨(R u71 Z1167 71),Z5637,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2302,(R Z7048 u75 75),Z2302,Z2302⟩,Z3566,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩,⟨⟨Z1584,Z5767,Z1584,Z1584⟩,⟨(R u121 Z2542 121),(R Z7267 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840,(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5320 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6298 u80 80),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u121 Z2962 121),(R Z4306 u90 90)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z5458,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u121 Z2115 121),(R (R Z6790 u68 68) u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u120 Z3292 120) 126),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R Z1229 u84 84),Z5666,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2351 62),Z7099,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3642,(R (R Z5101 u20 20) u84 84)⟩,⟨⟨Z1639,Z5823,Z1639,Z1639⟩,⟨(R u116 Z2645 116),(R Z7415 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3878,(R Z5207 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22417 ok22417)
