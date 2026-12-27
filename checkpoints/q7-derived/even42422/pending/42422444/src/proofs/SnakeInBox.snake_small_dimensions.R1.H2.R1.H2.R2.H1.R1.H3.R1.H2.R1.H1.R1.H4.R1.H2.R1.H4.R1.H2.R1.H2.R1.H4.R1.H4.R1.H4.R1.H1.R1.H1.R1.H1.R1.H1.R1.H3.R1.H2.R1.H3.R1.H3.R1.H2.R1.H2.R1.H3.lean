import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s23528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740900799725596) (lf 57349) (lf 57349)) (node (lf 94569074278532) (lf 1103486372243030036) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1071957877390688292) (lf 5436465227) (lf 5436465227)) (lf 3260711)) (node (node (lf 1138699) (lf 8053882920) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1103492970520854566) (lf 4228243495) (lf 4228243495)) (lf 53332287348821) (lf 3408215)) (node (node (lf 1812111379) (lf 100063612010550) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 8191102041038283653128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 58830516477995) (lf 954848891969896476)) (node (node (lf 18143888187405) (lf 123153356161110) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 882786895388737556) (lf 13356277955) (lf 13356277955)) (lf 2007277) (lf 102263641817146))) (node (node (node (lf 1597573) (lf 85769021243420) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1103486372377247766) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 8191327243009885143088) (lf 16040714443) (lf 16040714443)) (lf 3375413)) (node (node (lf 702640716170477700) (lf 954857685043019820) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91880723694654925561987088) (lf 134702926594110) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15101305045) (lf 3539297)) (node (node (lf 10537312403) (lf 102261695742010) (lf 10537312403) (lf 10537312403)) (node (lf 855787295844221098) (lf 6493920523659648335884) (lf 855787295844221098) (lf 855787295844221098)) (lf 1648378493358686254) (lf 102263641554984)) (node (node (lf 4228128799) (lf 123152416669792) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 972859988789952534) (lf 56630687883331) (lf 56630687883331)) (lf 3187075) (lf 116557292978260))) (node (node (node (lf 2483134469) (lf 837769590141796392) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 134701314785312) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 3277119)) (node (node (lf 1433745) (lf 1008900882584829996) (lf 1433745) (lf 1433745)) (node (lf 417811) (lf 1103500669249847366) (lf 417811) (lf 417811)) (lf 53332287299617) (lf 3359091)) (node (node (lf 12416376981) (lf 105561170067520) (lf 12416376981) (lf 12416376981)) (node (lf 34638576148511) (lf 6493947545257412608012) (lf 34638576148511) (lf 34638576148511)) (lf 1007699) (lf 819749699509993516)) (node (node (lf 53330676293661) (lf 1103473177297993736) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564253833) (lf 6125057707475405668378) (lf 14564253833) (lf 14564253833)) (lf 3195149) (lf 6845841419))) (node (node (node (lf 188423) (lf 116554004594728) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 134702523777060) (lf 103915460010125) (lf 103915460010125)) (lf 9003002018649834406036) (lf 3391821)) (node (node (lf 5435957261) (lf 954863183674900534) (lf 5435957261) (lf 5435957261)) (node (lf 65425170161703) (lf 6051198663690790535176) (lf 65425170161703) (lf 65425170161703)) (lf 7181459523) (lf 3391869)) (node (node (lf 50031738724379) (lf 116556286345300) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084410014100092207262) (lf 828753600296828940) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8121147495) (lf 100064886964278)) (node (node (lf 12013854883) (lf 1103472078054785036) (lf 12013854883) (lf 12013854883)) (node (lf 7181393995) (lf 999890383049900064) (lf 7181393995) (lf 7181393995)) (lf 3162395) (lf 9329000548)))) (node (node (node (node (lf 548869) (lf 837755299711893532) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 1103496267847827476) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214727) (lf 855785095410728998) (lf 5302214727) (lf 5302214727)) (lf 3162411)) (node (node (lf 614411) (lf 7822239236948668891180) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 999890384996515878) (lf 11879702695) (lf 11879702695)) (lf 1549291054346977364) (lf 3342681)) (node (node (lf 10403094675) (lf 954865382295502906) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 8191147077034557440008) (lf 12953526455) (lf 12953526455)) (lf 109412288176132714901618730) (lf 85770967400476)) (node (node (lf 121506572230797) (lf 7114375254) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 6125057704176870785044) (lf 13624729795) (lf 13624729795)) (lf 1941693) (lf 102261292744715))) (node (node (node (lf 1204363) (lf 85769960849436) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 1103500666028621846) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1712209) (lf 3506485)) (node (node (lf 253969) (lf 954857687056285740) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 134704134553680) (lf 106114751783085) (lf 106114751783085)) (lf 1826911) (lf 3457381)) (node (node (lf 47832446984211) (lf 954868679890862144) (lf 47832446984211) (lf 47832446984211)) (node (lf 855786745484361882) (lf 7305577262904345001996) (lf 855786745484361882) (lf 855786745484361882)) (lf 1958097) (lf 116553870016523)) (node (node (lf 6375596059) (lf 8053899364) (lf 6375596059) (lf 6375596059)) (node (lf 12027736550504854511622) (lf 7305658333195195957270) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 3285391) (lf 116557293224020))) (node (node (node (lf 9463472261) (lf 100063611633704) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 134702925594656) (lf 26941055082509) (lf 26941055082509)) (lf 14295916691) (lf 3440961)) (node (node (lf 1695883) (lf 94566053888044) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 1103512764146368586) (lf 12282388627) (lf 12282388627)) (lf 1585320401054597152) (lf 3539315)) (node (node (lf 14564139159) (lf 105559962189888) (lf 14564139159) (lf 14564139159)) (node (lf 11732412989545260630046) (lf 7305604284502109274124) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 679987) (lf 94567328858156)) (node (node (lf 10625756967207516225552) (lf 1103486371437723656) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027366537) (lf 828753601236353050) (lf 14027366537) (lf 14027366537)) (lf 3162383) (lf 8053800971))) (node (node (node (lf 1237127) (lf 116556286296104) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 1103490771363348516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 52232775721031) (lf 3211601)) (node (node (lf 3288604689) (lf 100062269718582) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 7674521149379438624776) (lf 101717107957927) (lf 101717107957927)) (lf 59930162274341) (lf 3506557)) (node (node (lf 85232590831888008332066826) (lf 116555078467668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 175926223028256) (lf 936849886958714892) (lf 175926223028256) (lf 175926223028256)) (lf 7986798647) (lf 100064618643510)) (node (node (lf 1351717) (lf 1103489670241091596) (lf 1351717) (lf 1351717)) (node (lf 13624688778) (lf 828753601907441700) (lf 13624688778) (lf 13624688778)) (lf 3326235) (lf 9060679782)))) (node (node (node (node (lf 286739) (lf 864776897476165660) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1103466581167652886) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449731143) (lf 936849888703545382) (lf 7449731143) (lf 7449731143)) (lf 3309867)) (node (node (lf 1663115) (lf 819749696892747820) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1103496269324222506) (lf 12819226795) (lf 12819226795)) (lf 1777877) (lf 3473755)) (node (node (lf 12013756563) (lf 1008908577555562554) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 8191327221019652587528) (lf 32439015923739) (lf 32439015923739)) (lf 7315742765) (lf 85771235967004)) (node (node (lf 990878240020267148) (lf 123152416637018) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 7305658332095684329492) (lf 15235375299) (lf 15235375299)) (lf 16577847487) (lf 102263910383674))) (node (node (node (lf 1597603) (lf 954857684640038952) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 1103472078994309146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1712335) (lf 3424567)) (node (node (lf 385031) (lf 94565114232876) (lf 385031) (lf 385031)) (node (lf 12953460909) (lf 1103496270666399806) (lf 12953460909) (lf 12953460909)) (lf 12913153249393756454942) (lf 3359083)) (node (node (lf 10256777044238822162438) (lf 954868680964603968) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 8191020978444014092300) (lf 12953559213) (lf 12953559213)) (lf 1941681) (lf 9060515880)) (node (node (lf 12819095707) (lf 16443179131) (lf 12819095707) (lf 12819095707)) (node (lf 14027382981) (lf 7674728322658879438870) (lf 14027382981) (lf 14027382981)) (lf 3547567) (lf 9060515926))) (node (node (node (lf 11074117765) (lf 102261292744744) (lf 11074117765) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 134704133701664) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 48933972254741) (lf 3211591)) (node (node (lf 1433759) (lf 8264979114614571089974) (lf 1433759) (lf 1433759)) (node (lf 3422855189) (lf 1103512765085892696) (lf 3422855189) (lf 3422855189)) (lf 123709958095056) (lf 3424633)) (node (node (lf 14564139145) (lf 105561170198592) (lf 14564139145) (lf 14564139145)) (node (lf 12953575599) (lf 882782497342226444) (lf 12953575599) (lf 12953575599)) (lf 2007219) (lf 94567328989228)) (node (node (lf 2886000675) (lf 1103496267042521096) (lf 2886000675) (lf 2886000675)) (node (lf 1777873) (lf 747687700647411744) (lf 1777873) (lf 1777873)) (lf 3293455) (lf 123152013983755))) (node (node (node (lf 9740061023700435124228) (lf 7114244136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 1103503965503078436) (lf 1433647) (lf 1433647)) (lf 52232641470487) (lf 3342673)) (node (node (lf 11879456909) (lf 100062269751350) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 792708304429383688) (lf 101717107859607) (lf 101717107859607)) (lf 13134568224772871192612) (lf 100064618266635)) (node (node (lf 6862900449933387776138) (lf 116556286443604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624304824) (lf 828747003763834900) (lf 106115624304824) (lf 106115624304824)) (lf 25233924214) (lf 100064618692662)) (node (node (lf 55528357437477) (lf 1103500665357533196) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436432397) (lf 6494019616045590200356) (lf 5436432397) (lf 5436432397)) (lf 3178785) (lf 774704900767809564)))) (node (node (node (node (lf 1106053) (lf 1008892084881113116) (lf 1106053) (lf 1106053)) (node (lf 95668720124038) (lf 747680009770287126) (lf 95668720124038) (lf 95668720124038)) (node (lf 14966989007) (lf 7969885243834116915238) (lf 14966989007) (lf 14966989007)) (lf 3178801)) (node (node (lf 80999653353768227677749252) (lf 837764095402262572) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1103490772168654896) (lf 16040583343) (lf 16040583343)) (lf 50033349713947) (lf 3408225)) (node (node (lf 1946329107) (lf 102262635184186) (lf 1946329107) (lf 1946329107)) (node (lf 105016045559979) (lf 666609712812425228) (lf 105016045559979) (lf 105016045559979)) (lf 1941677) (lf 94567328481320)) (node (node (lf 990895282651824268) (lf 8053882970) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6778691653) (lf 7674755343157132083220) (lf 6778691653) (lf 6778691653)) (lf 16510599358) (lf 105559827677195))) (node (node (node (lf 1409359877) (lf 94564711235624) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 1103486372645683226) (lf 783720904639398026) (lf 783720904639398026)) (lf 1712273) (lf 3440955)) (node (node (lf 81605370723245044590002182) (lf 94565114265644) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 1103496271069052996) (lf 1466419) (lf 1466419)) (lf 1843297) (lf 3285391)) (node (node (lf 12282159251) (lf 105559827857472) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 7453160222693544607756) (lf 35738356244535) (lf 35738356244535)) (lf 974947) (lf 9329000488)) (node (node (lf 14966841503) (lf 675614719150833672) (lf 14966841503) (lf 14966841503)) (node (lf 14564335815) (lf 882790193923620890) (lf 14564335815) (lf 14564335815)) (lf 3260681) (lf 9060679766))) (node (node (node (lf 13221798021) (lf 105558888153128) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 134706147213344) (lf 97318390292621) (lf 97318390292621)) (lf 117112149942421) (lf 3342663)) (node (node (lf 1187857) (lf 864791192066850870) (lf 1187857) (lf 1187857)) (node (lf 20669825044) (lf 630578716770140168) (lf 20669825044) (lf 20669825044)) (lf 6913040483) (lf 3539321)) (node (node (lf 972878684649324680) (lf 116555346788436) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819325103) (lf 972854491231813644) (lf 12819325103) (lf 12819325103)) (lf 1728691) (lf 864791193073483830)) (node (node (lf 11476967587) (lf 1103463281961631756) (lf 11476967587) (lf 11476967587)) (node (lf 972891882010476680) (lf 792724797103849504) (lf 972891882010476680) (lf 972891882010476680)) (lf 3227927) (lf 9060532324))) (node (node (node (lf 1188972292932182022) (lf 8053801000) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7449485359) (lf 134702523793446) (lf 7449485359) (lf 7449485359)) (lf 103367511432038939215151174) (lf 3473749)) (node (node (lf 14027202705) (lf 1008906379203444790) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 7674584199774221926408) (lf 105015642742935) (lf 105015642742935)) (lf 65427854647335) (lf 774704907143184412)) (node (node (lf 1286173) (lf 7114276950) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 7674539170375017906196) (lf 1597507) (lf 1597507)) (lf 1007707) (lf 100064887242806)) (node (node (lf 6778363941) (lf 1103472078591655956) (lf 6778363941) (lf 6778363941)) (node (lf 5436383245) (lf 7010555471708161441828) (lf 5436383245) (lf 5436383245)) (lf 3326241) (lf 85768618180636))))) (node (node (node (node (node (lf 90117) (lf 819740901202378780) (lf 90117) (lf 90117)) (node (lf 11074289796) (lf 1103489670777962516) (lf 11074289796) (lf 11074289796)) (node (lf 5436465223) (lf 828755801064947750) (lf 5436465223) (lf 5436465223)) (lf 3309863)) (node (node (lf 106507) (lf 7114375208) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1103496269055787046) (lf 7449468967) (lf 7449468967)) (lf 66526426882133) (lf 3424599)) (node (node (lf 1812127763) (lf 100063612026934) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 6494019600652427411464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 109412288176133265261609034) (lf 954848892238331932)) (node (node (lf 1279039888305635348) (lf 6845923414) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 891794094777696276) (lf 13624713411) (lf 13624713411)) (lf 2007261) (lf 102263910252602))) (node (node (node (lf 1204359) (lf 1008892085149630492) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1103489670912180246) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 909834889216999492) (lf 14966972615) (lf 14966972615)) (lf 3391797)) (node (node (lf 774698310208405636) (lf 8265096202707324796972) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 134703329247300) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15101304989) (lf 3375461)) (node (node (lf 117108525670547) (lf 102262635266106) (lf 117108525670547) (lf 117108525670547)) (node (lf 855787295844221082) (lf 828743704692031500) (lf 855787295844221082) (lf 855787295844221082)) (lf 1958095) (lf 102263909990440)) (node (node (lf 6375612447) (lf 123153356193888) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 6125057705276382412822) (lf 56630687948871) (lf 56630687948871)) (lf 3195139) (lf 1008922873824018516))) (node (node (node (lf 2483200005) (lf 100062269456424) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131661) (lf 91267719807008) (lf 26941055131661) (lf 26941055131661)) (lf 6107619411) (lf 3309887)) (node (node (lf 1695889) (lf 94564845912108) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 1103503967784779846) (lf 3959873587) (lf 3959873587)) (lf 1585320401457315920) (lf 3391859)) (node (node (lf 14563860629) (lf 1008911876358930496) (lf 14563860629) (lf 14563860629)) (node (lf 96111964126363120197550110) (lf 828747003226963980) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1007667) (lf 837764098019508268)) (node (node (lf 53330676293649) (lf 1103475376321282056) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630345) (lf 6272631660065350516762) (lf 1630345) (lf 1630345)) (lf 3244301) (lf 7114276875))) (node (node (node (lf 319495) (lf 1008922871206674472) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 101166076616740) (lf 130303739076749) (lf 130303739076749)) (lf 9002984002601856041108) (lf 3457357)) (node (node (lf 2214731785) (lf 954863184614424630) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 6124985639985762959368) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15235301538) (lf 3416479)) (node (node (lf 50029859659795) (lf 1008922871475208276) (lf 50029859659795) (lf 50029859659795)) (node (lf 1581121) (lf 828755799320117260) (lf 1581121) (lf 1581121)) (lf 8121147479) (lf 100064618561590)) (node (node (lf 15235080355) (lf 1103475376589717516) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385788735498) (lf 909834881834975264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195163) (lf 9060679780)))) (node (node (node (node (lf 155659) (lf 864776896133988380) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1103500665894404116) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 882806693175001126) (lf 6375989323) (lf 6375989323)) (lf 3195179)) (node (node (lf 1155211) (lf 819749695953223724) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1103512761730449446) (lf 12819243183) (lf 12819243183)) (lf 1549304248486510676) (lf 3359067)) (node (node (lf 10403111059) (lf 954865382698156090) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 7674701293364533772296) (lf 12886417590) (lf 12886417590)) (lf 1941613) (lf 85771235835932)) (node (node (lf 103914386137229) (lf 8053899350) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 6493992585651732906004) (lf 14161600707) (lf 14161600707)) (lf 1810621) (lf 102263910334522))) (node (node (node (lf 1335435) (lf 85769960865820) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1103503964563554326) (lf 1400875) (lf 1400875)) (lf 6510223377) (lf 3522869)) (node (node (lf 647185) (lf 94564040491052) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 134704671424600) (lf 11879702701) (lf 11879702701)) (lf 53332690034775) (lf 3506533)) (node (node (lf 47832447049751) (lf 954868680159297600) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559227) (lf 7453151215494289850380) (lf 12953559227) (lf 12953559227)) (lf 1958065) (lf 9060401192)) (node (node (lf 4228112407) (lf 8053932132) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 8191102048734865047574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3318163) (lf 116557561659476))) (node (node (node (lf 10000343173) (lf 102260353220648) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 134703328296992) (lf 59926403915789) (lf 59926403915789)) (lf 116562394103954) (lf 3522881)) (node (node (lf 1302663) (lf 94566053920812) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 1103500669920936016) (lf 12550824099) (lf 12550824099)) (lf 123710025179345) (lf 3252619)) (node (node (lf 12416360585) (lf 105560230625344) (lf 12416360585) (lf 12416360585)) (node (lf 106115691405495) (lf 7674539165976971395084) (lf 106115691405495) (lf 106115691405495)) (lf 13651140118577370775602) (lf 1008900883859898412)) (node (node (lf 1335331) (lf 1103489669972656136) (lf 1335331) (lf 1335331)) (node (lf 1777861) (lf 8191102050933888303130) (lf 1777861) (lf 1777861)) (lf 3211535) (lf 9329115226))) (node (node (node (lf 1368199) (lf 6040502312) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1103492970386636836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 52232775720983) (lf 3244369)) (node (node (lf 5436088337) (lf 100062403936310) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 693629111553441800) (lf 101717107957911) (lf 101717107957911)) (lf 1603340847750594628) (lf 3539325)) (node (node (lf 85232590957989897410068490) (lf 116555346903124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 8191210129628363997196) (lf 175926222913568) (lf 175926222913568)) (lf 7986667575) (lf 100064887078966)) (node (node (lf 3020202019) (lf 1103490769752735756) (lf 3020202019) (lf 3020202019)) (node (lf 113263322349706) (lf 7305658340891777351716) (lf 113263322349706) (lf 113263322349706)) (lf 3375389) (lf 9329115238)))) (node (node (node (node (lf 548883) (lf 954848889621086236) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 134700240994326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449862223) (lf 972878685722574886) (lf 7449862223) (lf 7449862223)) (lf 3326251)) (node (node (lf 1155085) (lf 819749697295401004) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1103500667370799146) (lf 16040452267) (lf 16040452267)) (lf 1843417) (lf 3490139)) (node (node (lf 14161240211) (lf 102261293006906) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 8781650052977196253192) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 893029) (lf 85770967646236)) (node (node (lf 990895282651873428) (lf 123153356161114) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8338874188302428700867) (lf 909828289731313684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16040845503) (lf 102263642062906))) (node (node (node (lf 7158066364012550996100) (lf 94563771711528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 1103473178505953306) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15101206735) (lf 3522871)) (node (node (lf 385055) (lf 94566053756972) (lf 385055) (lf 385055)) (node (lf 11879686289) (lf 1103500668712976446) (lf 11879686289) (lf 11879686289)) (lf 15101321423) (lf 3391851)) (node (node (lf 10256777044239291965446) (lf 954868681233039424) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953559197) (lf 8781316788803793485836) (lf 12953559197) (lf 12953559197)) (lf 1712305) (lf 9328951336)) (node (node (lf 14966579355) (lf 1103458883646619656) (lf 14966579355) (lf 14966579355)) (node (lf 14564253893) (lf 7674755344256643710998) (lf 14564253893) (lf 14564253893)) (lf 3178761) (lf 9060532310))) (node (node (node (lf 13221601413) (lf 102261695397928) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786243596) (lf 134704670638112) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1531272257522516036) (lf 3227975)) (node (node (lf 1695903) (lf 837769592960401462) (lf 1695903) (lf 1695903)) (node (lf 20669939748) (lf 1103512765488545886) (lf 20669939748) (lf 20669939748)) (lf 123709958062288) (lf 3449251)) (node (node (lf 101165137297544) (lf 1008922871206690900) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953575583) (lf 891789696731185164) (lf 12953575583) (lf 12953575583)) (lf 2023635) (lf 94567329103916)) (node (node (lf 3422871587) (lf 1103500665089097736) (lf 3422871587) (lf 3422871587)) (node (lf 14564335753) (lf 765702099425329184) (lf 14564335753) (lf 14564335753)) (lf 3326223) (lf 123154362843232))) (node (node (node (lf 1188959098322862084) (lf 8053768232) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719403) (lf 1103512761596231716) (lf 3288719403) (lf 3288719403)) (lf 47834326425623) (lf 3375445)) (node (node (lf 14026940557) (lf 100062672404534) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 6272631650169745866760) (lf 135802102669479) (lf 135802102669479)) (lf 1603340847750348836) (lf 9060679691)) (node (node (lf 711654513434574986) (lf 116556286476372) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624304816) (lf 7010456383720266088468) (lf 106115624304816) (lf 106115624304816)) (lf 206716307161176) (lf 100062672109579)) (node (node (lf 2751766533) (lf 1103503963892465676) (lf 2751766533) (lf 2751766533)) (node (lf 7315480645) (lf 7010528450110397169700) (lf 7315480645) (lf 7315480645)) (lf 3211553) (lf 819740897712603164)))) (node (node (node (node (lf 1138821) (lf 85768618557468) (lf 1138821) (lf 1138821)) (node (lf 100066766635142) (lf 1103475377260806166) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040730831) (lf 8191246172719034187814) (lf 16040730831) (lf 16040730831)) (lf 3244337)) (node (node (lf 95118293082253) (lf 837764095804915756) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 1103496269726875696) (lf 1450033) (lf 1450033)) (lf 12765696389844703002698) (lf 3440993)) (node (node (lf 5704425491) (lf 1008908577824047162) (lf 5704425491) (lf 5704425491)) (node (lf 105015911276715) (lf 6051198665889813790732) (lf 105015911276715) (lf 105015911276715)) (lf 1957999) (lf 100064618266664)) (node (node (lf 1302559) (lf 8053899354) (lf 1302559) (lf 1302559)) (node (lf 14295802051) (lf 693636808134836246) (lf 14295802051) (lf 14295802051)) (lf 15973728446) (lf 105560230330379))) (node (node (node (lf 2483101701) (lf 94564845453352) (lf 2483101701) (lf 2483101701)) (node (lf 837764100167843978) (lf 1103496268250480666) (lf 837764100167843978) (lf 837764100167843978)) (lf 15101206673) (lf 3522875)) (node (node (lf 1187979) (lf 94566053789740) (lf 1187979) (lf 1187979)) (node (lf 450611) (lf 1103500669115629636) (lf 450611) (lf 450611)) (lf 53332690018385) (lf 3309935)) (node (node (lf 12282224791) (lf 105560230510656) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 7674521151578461880332) (lf 35738356211759) (lf 35738356211759)) (lf 974931) (lf 9060679720)) (node (node (lf 35736342749213) (lf 1103466580228128776) (lf 35736342749213) (lf 35736342749213)) (node (lf 1712327) (lf 891797393312579610) (lf 1712327) (lf 1712327)) (lf 3293449) (lf 9060515930))) (node (node (node (lf 7231862348606289805445) (lf 1008911876090232872) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1103473179177041956) (lf 95119232770189) (lf 95119232770189)) (lf 119311307415701) (lf 3195211)) (node (node (lf 1140957193) (lf 954863182332723254) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 6051162634893771505672) (lf 1499191) (lf 1499191)) (lf 7181475939) (lf 3187075)) (node (node (lf 118759605059720) (lf 116556286312532) (lf 118759605059720) (lf 118759605059720)) (node (lf 12819325087) (lf 6272631652368769122316) (lf 12819325087) (lf 12819325087)) (lf 1108019663920054450) (lf 954863185621057590)) (node (node (lf 12013838499) (lf 666609718919331852) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 101166210138144) (lf 1663051) (lf 1663051)) (lf 3277079) (lf 9328967780))) (node (node (node (lf 9731907717) (lf 123152013983784) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 101166210834470) (lf 3154468903) (lf 3154468903)) (lf 103367511432038939215151126) (lf 3490133)) (node (node (lf 936845489248239752) (lf 1008906380142968886) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968320663) (lf 828753600028393480) (lf 135801968320663) (lf 135801968320663)) (lf 13208400242012121219110) (lf 819740903148535836)) (node (node (lf 18143888236565) (lf 8053801046) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 7969687075554907602964) (lf 4765294659) (lf 4765294659)) (lf 1007675) (lf 954865384644313146)) (node (node (lf 88255274378863047984037892) (lf 1103473178103300116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495254454881517580) (lf 7674638258362913259556) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 3195173) (lf 85769020833820))))) (node (node (node (node (node (lf 155653) (lf 819740902141902876) (lf 155653) (lf 155653)) (node (lf 11544076420) (lf 1103490770289606676) (lf 11544076420) (lf 11544076420)) (node (lf 6376005711) (lf 828759099599880230) (lf 6376005711) (lf 6376005711)) (lf 3326247)) (node (node (lf 221195) (lf 8053899304) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1103500667102363686) (lf 7449600047) (lf 7449600047)) (lf 66526963769431) (lf 3178841)) (node (node (lf 3422773267) (lf 100063612059702) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 828759097586614280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 109412288176133265261609002) (lf 85770967367708)) (node (node (lf 1279038238836817932) (lf 7114358870) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 936830091722489876) (lf 14161584323) (lf 14161584323)) (lf 2007229) (lf 1008908580441292858))) (node (node (node (lf 1335431) (lf 85768752889884) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1103490770423824406) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 936856486981271620) (lf 16040714439) (lf 16040714439)) (lf 3424565)) (node (node (lf 774704907479523466) (lf 954857685714108460) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215908654132681342992) (lf 134703463465030) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832803997) (lf 3391845)) (node (node (lf 14295474325) (lf 102262635282490) (lf 14295474325) (lf 14295474325)) (node (lf 855787295844155546) (lf 7010429357724455305228) (lf 855787295844155546) (lf 855787295844155546)) (lf 1958063) (lf 105557411561483)) (node (node (lf 2080595991) (lf 123153356210272) (lf 2080595991) (lf 2080595991)) (node (lf 12027664488512300269574) (lf 6272631657866327261206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 3227907) (lf 116557293060180))) (node (node (node (lf 4630683653) (lf 100062403674152) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 134701583253536) (lf 24741897609229) (lf 24741897609229)) (lf 5839151123) (lf 3350935)) (node (node (lf 1302667) (lf 94565114347564) (lf 1302667) (lf 1302667)) (node (lf 3691405347) (lf 1103496271471706186) (lf 3691405347) (lf 3691405347)) (lf 1585320401457315872) (lf 3424627)) (node (node (lf 12416376969) (lf 1008911876761583680) (lf 12416376969) (lf 12416376969)) (node (lf 11732417495893935505438) (lf 7010456379322219577356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 811091) (lf 954857688331354156)) (node (node (lf 10625612834976808796176) (lf 1103478674856214536) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14564335813) (lf 6493992588950267789338) (lf 14564335813) (lf 14564335813)) (lf 3260685) (lf 9329000538))) (node (node (node (lf 581639) (lf 116554944118824) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 1103486373316771876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 9003002017000365523092) (lf 3490125)) (node (node (lf 3288473609) (lf 100061598629942) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 6493920521460625080328) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 59930162520101) (lf 3441021)) (node (node (lf 50031738740763) (lf 1008922871877861460) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 882806691430170636) (lf 35738356162593) (lf 35738356162593)) (lf 8121147447) (lf 100064886997046)) (node (node (lf 12013887651) (lf 1103478675124649996) (lf 12013887651) (lf 12013887651)) (node (lf 113263322349706) (lf 972886377069330464) (lf 113263322349706) (lf 113263322349706)) (lf 3244315) (lf 9329115236)))) (node (node (node (node (lf 286731) (lf 864776896402423836) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 1103503964429336596) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449731147) (lf 891813892429758502) (lf 7449731147) (lf 7449731147)) (lf 3244331)) (node (node (lf 1269899) (lf 819749696221659180) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1103478677137915946) (lf 16040468655) (lf 16040468655)) (lf 15101272277) (lf 3391835)) (node (node (lf 12013723795) (lf 102261292974138) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 8191210127429340741640) (lf 1531963) (lf 1531963)) (lf 7315742821) (lf 85770967482396)) (node (node (lf 121506572181645) (lf 8053932118) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 6494001592850987663380) (lf 15235342531) (lf 15235342531)) (lf 134156258083004) (lf 102263641915450))) (node (node (node (lf 1335443) (lf 85769960898588) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1103512760656707606) (lf 58827831877675) (lf 58827831877675)) (lf 1513262256791076880) (lf 3359031)) (node (node (lf 253963) (lf 1008900880974135340) (lf 253963) (lf 253963)) (node (lf 12953460911) (lf 134705074077790) (lf 12953460911) (lf 12953460911)) (lf 53332690001999) (lf 3539301)) (node (node (lf 10256632915856606773254) (lf 8265096213702441074752) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685107373) (lf 7674512144379207122956) (lf 12685107373) (lf 12685107373)) (lf 16040730801) (lf 9060433960)) (node (node (lf 6375596055) (lf 8053932134) (lf 6375596055) (lf 6375596055)) (node (lf 13893165251) (lf 828755799991205910) (lf 13893165251) (lf 13893165251)) (lf 3350935) (lf 9060434006))) (node (node (node (lf 11074084997) (lf 102260621656104) (lf 11074084997) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 134703462531104) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 1744981) (lf 3547567)) (node (node (lf 1433735) (lf 837769592020877366) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 1103503968455868496) (lf 12550824083) (lf 12550824083)) (lf 1013431976714764496) (lf 3375481)) (node (node (lf 14563844233) (lf 105561170149440) (lf 14563844233) (lf 14563844233)) (node (lf 12953575611) (lf 7969687071156861091852) (lf 12953575611) (lf 12953575611)) (lf 2023669) (lf 94567060504620)) (node (node (lf 2617548835) (lf 1103490769484300296) (lf 2617548835) (lf 2617548835)) (node (lf 14564237449) (lf 828755800259641370) (lf 14564237449) (lf 14564237449)) (lf 3244303) (lf 123152013983751))) (node (node (node (lf 1630343) (lf 123151745466408) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1103496268921569316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48934106488855) (lf 3260753)) (node (node (lf 5436219409) (lf 100062672371766) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 738665108095631368) (lf 105015777091751) (lf 105015777091751)) (lf 1603340847750594596) (lf 3383707)) (node (node (lf 102815008792731) (lf 116556286427220) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 5682272796012252938260) (lf 106115691389105) (lf 106115691389105)) (lf 2023607) (lf 100064618659894)) (node (node (lf 6778298403) (lf 1103492968776024076) (lf 6778298403) (lf 6778298403)) (node (lf 5436432453) (lf 7674593222366639472676) (lf 5436432453) (lf 5436432453)) (lf 3440925) (lf 8053932043)))) (node (node (node (node (lf 548899) (lf 954848890023739420) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1103472078725873686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 999900283486847014) (lf 14027448523) (lf 14027448523)) (lf 3440941)) (node (node (lf 24740957921293) (lf 819749698234925100) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226791) (lf 1103512761998884906) (lf 12819226791) (lf 12819226791)) (lf 52232909905947) (lf 3277151)) (node (node (lf 7748434236364146507923) (lf 102261427224634) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 5534689831825006821388) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315693613) (lf 85771236081692)) (node (node (lf 990895282651873420) (lf 6845923418) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 7453367392674450538516) (lf 1613893) (lf 1613893)) (lf 16510730462) (lf 102263910498362))) (node (node (node (lf 1089541) (lf 94564040146984) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1103475377529241626) (lf 102815948431523) (lf 102815948431523)) (lf 1843409) (lf 3359035)) (node (node (lf 647199) (lf 1008900880974168108) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 1103503967247908926) (lf 12953460881) (lf 12953460881)) (lf 15101321375) (lf 3441003)) (node (node (lf 84023517546408279781031942) (lf 954868682172563520) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 5682272791614206427148) (lf 12684992669) (lf 12684992669)) (lf 130857723101360) (lf 9060532264)) (node (node (lf 12819095703) (lf 1103463281693196296) (lf 12819095703) (lf 12819095703)) (node (lf 1630405) (lf 747682203089240090) (lf 1630405) (lf 1630405)) (lf 3211529) (lf 7114244107))) (node (node (node (lf 11074183301) (lf 102262634922024) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 118755510911008) (lf 97318390292645) (lf 97318390292645)) (lf 1531272257522515988) (lf 3260743)) (node (node (lf 1695919) (lf 837769594302578742) (lf 1695919) (lf 1695919)) (node (lf 20669939732) (lf 5460866824533992112136) (lf 20669939732) (lf 20669939732)) (lf 123709823844560) (lf 3473785)) (node (node (lf 118757323341960) (lf 116554944135252) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015911309471) (lf 909804095509102604) (lf 105015911309471) (lf 105015911309471)) (lf 2023603) (lf 837769595309211702)) (node (node (lf 6644097059) (lf 1103503963624030216) (lf 6644097059) (lf 6644097059)) (node (lf 1712265) (lf 792723697592205344) (lf 1712265) (lf 1712265)) (lf 3162391) (lf 123152416636939))) (node (node (node (lf 9740061023700435124228) (lf 6711623720) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 1103475378334548006) (lf 3288719399) (lf 3288719399)) (lf 52232641372183) (lf 3391829)) (node (node (lf 11879456905) (lf 100063611928630) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 6493992579054663139336) (lf 135802102669463) (lf 135802102669463)) (lf 56631493189671) (lf 85770966990876)) (node (node (lf 837756402579759242) (lf 6711623766) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115624272048) (lf 7231817312605183361044) (lf 106115624272048) (lf 106115624272048)) (lf 25233924184) (lf 100064887128118)) (node (node (lf 6778331173) (lf 1103464382010146836) (lf 6778331173) (lf 6778331173)) (node (lf 5033730061) (lf 7453250307880231714852) (lf 5033730061) (lf 5033730061)) (lf 3244321) (lf 954848888546983964)))) (node (node (node (node (lf 1204357) (lf 85768752775196) (lf 1204357) (lf 1204357)) (node (lf 100067236438150) (lf 1103478675795738646) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893198023) (lf 8191327237512327004198) (lf 13893198023) (lf 13893198023)) (lf 3260721)) (node (node (lf 95118293049477) (lf 837764096744439852) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 1103500667773452336) (lf 35737416622121) (lf 35737416622121)) (lf 12765696389844703002650) (lf 3490145)) (node (node (lf 5704491029) (lf 1008908577958264890) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 6124985642184786214924) (lf 105015911211163) (lf 105015911211163)) (lf 13503516619794991923246) (lf 100059182333963)) (node (node (lf 2214846491) (lf 8053932122) (lf 2214846491) (lf 2214846491)) (node (lf 116561454579844) (lf 6051225692985136201750) (lf 116561454579844) (lf 116561454579844)) (lf 135255903944894) (lf 105562176946240))) (node (node (node (lf 4630585349) (lf 94565113888808) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 1103500666297057306) (lf 837765199679471754) (lf 837765199679471754)) (lf 1728595) (lf 3162431)) (node (node (lf 1187975) (lf 1008900881242652716) (lf 1187975) (lf 1187975)) (node (lf 483379) (lf 1103512763743715396) (lf 483379) (lf 483379)) (lf 53332690018337) (lf 3342703)) (node (node (lf 819742003734659206) (lf 105559827890240) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 6051225687487578062860) (lf 35738356211743) (lf 35738356211743)) (lf 974899) (lf 9329115176)) (node (node (lf 53330676293663) (lf 134699301470216) (lf 53330676293663) (lf 53330676293663)) (node (lf 14027382921) (lf 936833390257373210) (lf 14027382921) (lf 14027382921)) (lf 3326217) (lf 6711623691))) (node (node (node (lf 1105927) (lf 105560230330408) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 1103475378200330276) (lf 103915728511141) (lf 103915728511141)) (lf 121510330671253) (lf 3260747)) (node (node (lf 2214731789) (lf 954863183272247350) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 6272523563778688778248) (lf 34638307680295) (lf 34638307680295)) (lf 7181492323) (lf 3219847)) (node (node (lf 118759605043336) (lf 116554944168020) (lf 118759605043336) (lf 118759605043336)) (node (lf 12819292335) (lf 828752500785184780) (lf 12819292335) (lf 12819292335)) (lf 2007253) (lf 954863185889493046)) (node (node (lf 15235063971) (lf 1103464381473275916) (lf 15235063971) (lf 15235063971)) (node (lf 6107553867) (lf 891803990382395424) (lf 6107553867) (lf 6107553867)) (lf 3293463) (lf 9060565092))) (node (node (node (lf 1122437) (lf 123153356161064) (lf 1122437) (lf 1122437)) (node (lf 4228243499) (lf 1103489671985922086) (lf 4228243499) (lf 4228243499)) (lf 103367511405016791359471638) (lf 3539285)) (node (node (lf 1204243) (lf 100062404050998) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 7305658325498614562824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 59930564976683) (lf 819740903416971292)) (node (node (lf 18143888236557) (lf 123152013983830) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 101165002129428) (lf 5033730115) (lf 5033730115)) (lf 1007725) (lf 102263641784378)) (node (node (lf 94569074278532) (lf 1103475377126588436) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495254455284170764) (lf 936849888569327652) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 3162407) (lf 85769960357916))))) (node (node (node (node (node (lf 286725) (lf 837755299309240348) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 1103492969312894996) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449747535) (lf 7674638259462424887334) (lf 7449747535) (lf 7449747535)) (lf 3408169)) (node (node (lf 352267) (lf 8053932072) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1103503965637296166) (lf 11879702699) (lf 11879702699)) (lf 66526963769429) (lf 3277145)) (node (node (lf 10134659219) (lf 954865381624414266) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 7674638242969750470664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 109412288167125515646877738) (lf 85771235803164)) (node (node (lf 86322065875085) (lf 8053882966) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 972858889278324756) (lf 15235326147) (lf 15235326147)) (lf 1941725) (lf 102263641899066))) (node (node (node (lf 1597575) (lf 85769021325340) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1103496267982045206) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 936859785516154954) (lf 16040845519) (lf 16040845519)) (lf 3473717)) (node (node (lf 139275) (lf 954857686116761644) (lf 139275) (lf 139275)) (node (lf 11215908654132681310224) (lf 134703731900490) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 123160135106716) (lf 3424613)) (node (node (lf 954848892909928580) (lf 102262635315258) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 846779546229620890) (lf 7231790286609372577804) (lf 846779546229620890) (lf 846779546229620890)) (lf 16040960177) (lf 116557292929064)) (node (node (lf 4228112411) (lf 123153356243040) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 828753600967917590) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3260675) (lf 116555346771979))) (node (node (node (lf 4630814725) (lf 100062672109608) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 16443179040) (lf 59926403964965) (lf 59926403964965)) (lf 14295916739) (lf 3408193)) (node (node (lf 1433739) (lf 94566053871660) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 1103500669518282826) (lf 12550856883) (lf 12550856883)) (lf 1585320401457250336) (lf 3506547)) (node (node (lf 14563860617) (lf 1008911877701107776) (lf 14563860617) (lf 14563860617)) (node (lf 11732417495893667069982) (lf 7231817308207136849932) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 811059) (lf 94567060422700)) (node (node (lf 10625756950164884652048) (lf 134702523547656) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1712325) (lf 7674584209669826576410) (lf 1712325) (lf 1712325)) (lf 3293453) (lf 9060679770))) (node (node (node (lf 1122439) (lf 116555346772008) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 1103489671851704356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9003002018649834291348) (lf 3178833)) (node (node (lf 5435957257) (lf 1008906378532274230) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 7674512142180183867400) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 55531981545509) (lf 3473789)) (node (node (lf 85231410240267290920763402) (lf 1008922872817385556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028272) (lf 909828289194442764) (lf 175926223028272) (lf 175926223028272)) (lf 7986798679) (lf 1008906381418037302)) (node (node (lf 15235113123) (lf 134702523580428) (lf 15235113123) (lf 15235113123)) (node (lf 13826089098) (lf 6272640672762163413028) (lf 13826089098) (lf 13826089098)) (lf 3277083) (lf 7114375179)))) (node (node (node (node (lf 548875) (lf 8265006121918684200988) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1103512760522489876) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989319) (lf 909828290939273254) (lf 6375989319) (lf 6375989319)) (lf 3260715)) (node (node (lf 1400971) (lf 8264961094718503436332) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 134702523826218) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3440987)) (node (node (lf 14161207443) (lf 102262635151418) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 8191246156226359771144) (lf 34638576050203) (lf 34638576050203)) (lf 893035) (lf 85771235934236)) (node (node (lf 846763051944411276) (lf 123152013983834) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 828753600833699860) (lf 14161633475) (lf 14161633475)) (lf 16577847519) (lf 102263910350906))) (node (node (node (lf 1597587) (lf 837764092583575592) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 134700509429786) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101206735) (lf 3408183)) (node (node (lf 385035) (lf 94564711579692) (lf 385035) (lf 385035)) (node (lf 106114751766673) (lf 134706147819630) (lf 106114751766673) (lf 106114751766673)) (lf 53332690001951) (lf 3408231)) (node (node (lf 10256777031044682629126) (lf 954868680830386240) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107357) (lf 7969660049559096819724) (lf 12685107357) (lf 12685107357)) (lf 1941713) (lf 123154362794024)) (node (node (lf 10671579287) (lf 16442679328) (lf 10671579287) (lf 10671579287)) (node (lf 113263053914246) (lf 7453367393773962166294) (lf 113263053914246) (lf 113263053914246)) (lf 3449251) (lf 123154362794070))) (node (node (node (lf 10000375941) (lf 1008908577555300392) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 134703730999328) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 48933972369429) (lf 3162439)) (node (node (lf 1695879) (lf 837769592289312822) (lf 1695879) (lf 1695879)) (node (lf 837769598262853778) (lf 1103503968992739416) (lf 837769598262853778) (lf 837769598262853778)) (lf 123709958095064) (lf 3408249)) (node (node (lf 14564139157) (lf 105561170165824) (lf 14564139157) (lf 14564139157)) (node (lf 12953575607) (lf 855760899175350284) (lf 12953575607) (lf 12953575607)) (lf 2007251) (lf 94567328956460)) (node (node (lf 2885984291) (lf 1103492968507588616) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 8191210137324945391642) (lf 1613961) (lf 1613961)) (lf 3260687) (lf 123154362826848))) (node (node (node (lf 1122313) (lf 6711590952) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1103500666968145956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232641470535) (lf 3293521)) (node (node (lf 9731940489) (lf 100063611895862) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 747672307484590088) (lf 105015777091735) (lf 105015777091735)) (lf 1603336999258325028) (lf 9060024331)) (node (node (lf 102814874558611) (lf 116555346919508) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115557171377) (lf 6125012668180596998164) (lf 106115557171377) (lf 106115557171377)) (lf 206716307161176) (lf 100062672109575)) (node (node (lf 3020234789) (lf 1103496267310956556) (lf 3020234789) (lf 3020234789)) (node (lf 7315529803) (lf 7969741127546529169444) (lf 7315529803) (lf 7315529803)) (lf 3522845) (lf 9329115242)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848890963263516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1103473178237517846) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 1071957877524906022) (lf 14027448519) (lf 14027448519)) (lf 3457325)) (node (node (lf 3020136461) (lf 837764094731173932) (lf 3020136461) (lf 3020136461)) (node (lf 16040452263) (lf 134702523875376) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3318163)) (node (node (lf 1220629) (lf 102261695660090) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 5682263784414951669772) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 892973) (lf 94567060045864)) (node (node (lf 8117414155484147122316) (lf 7114358874) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6778560579) (lf 7674728321559367811092) (lf 6778560579) (lf 6778560579)) (lf 16510730430) (lf 954868683179196480))) (node (node (node (lf 872488965) (lf 1008900880973791272) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 134702523695130) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 15101206673) (lf 3391803)) (node (node (lf 647215) (lf 94564711612460) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 1103490773510832196) (lf 864788446912544912) (lf 864788446912544912)) (lf 123160269275294) (lf 3457387)) (node (node (lf 10671546515) (lf 1008911876090413120) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 7231799293808627335180) (lf 1564735) (lf 1564735)) (lf 1007735) (lf 9060565032)) (node (node (lf 14966579351) (lf 1103464381204840456) (lf 14966579351) (lf 14966579351)) (node (lf 13356277897) (lf 855768595756744730) (lf 13356277897) (lf 13356277897)) (lf 3227913) (lf 9329000534))) (node (node (node (lf 13221666949) (lf 954868679756480552) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 134705073340448) (lf 103915728511147) (lf 103915728511147)) (lf 1531270608053633044) (lf 3293511)) (node (node (lf 7600842271574581133446) (lf 7822284278442500816950) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328146415636) (lf 5682227753418909384712) (lf 169328146415636) (lf 169328146415636)) (lf 1859683) (lf 3506553)) (node (node (lf 118759605059732) (lf 116555078352980) (lf 118759605059732) (lf 118759605059732)) (node (lf 12819325111) (lf 936825693675978764) (lf 12819325111) (lf 12819325111)) (lf 1859763) (lf 837769595577647158)) (node (node (lf 11208532131) (lf 1103512759717183496) (lf 11208532131) (lf 11208532131)) (node (lf 1777801) (lf 101166075904032) (lf 1777801) (lf 1777801)) (lf 3211543) (lf 123154362990688))) (node (node (node (lf 1188972292462395396) (lf 7114276904) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228259887) (lf 1103478676869480486) (lf 4228259887) (lf 4228259887)) (lf 65426780905495) (lf 3424597)) (node (node (lf 14026940553) (lf 1008906378800791606) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 828752500516749320) (lf 100617327796375) (lf 100617327796375)) (lf 61029808136231) (lf 774704906874748956)) (node (node (lf 837756402512576650) (lf 6845841494) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115490054320) (lf 7305604288900155785236) (lf 106115490054320) (lf 106115490054320)) (lf 1007723) (lf 100064618807350)) (node (node (lf 3020201989) (lf 134700106776596) (lf 3020201989) (lf 3020201989)) (node (lf 7315529797) (lf 828759099465662500) (lf 7315529797) (lf 7315529797)) (lf 3277089) (lf 85767678656540)))) (node (node (node (node (lf 1335429) (lf 85769960734748) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 134702523662358) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 909828291207708714) (lf 14966972619) (lf 14966972619)) (lf 3309873)) (node (node (lf 6346382602072256233604) (lf 954857684774584364) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 1103503966308384816) (lf 35737416605737) (lf 35737416605737)) (lf 12765696388194831515674) (lf 3514795)) (node (node (lf 5704425477) (lf 1008908579166224442) (lf 5704425477) (lf 5704425477)) (node (lf 102816351084699) (lf 6272559594774731063308) (lf 102816351084699) (lf 102816351084699)) (lf 1648378493627121710) (lf 100064886702120)) (node (node (lf 2214846487) (lf 123152148234336) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 828747003898052630) (lf 1630279) (lf 1630279)) (lf 3162371) (lf 116557292945492))) (node (node (node (lf 1409392645) (lf 94566053412904) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 134701180551200) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 3244351)) (node (node (lf 1302673) (lf 1008900881645305900) (lf 1302673) (lf 1302673)) (node (lf 417827) (lf 1103496271203270726) (lf 417827) (lf 417827)) (lf 53332689952801) (lf 3482023)) (node (node (lf 10134659209) (lf 105560230543424) (lf 10134659209) (lf 10134659209)) (node (lf 34638576148527) (lf 6125012663782550487052) (lf 34638576148527) (lf 34638576148527)) (lf 1007715) (lf 819749699241558060)) (node (node (lf 53328528777233) (lf 1103472077786349576) (lf 53328528777233) (lf 53328528777233)) (node (lf 1777863) (lf 972862187813208090) (lf 1777863) (lf 1777863)) (lf 3178765) (lf 9060532314))) (node (node (node (lf 73735) (lf 105561169854504) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1103478676735262756) (lf 97318390243469) (lf 97318390243469)) (lf 9003002018649834406084) (lf 3342667)) (node (node (lf 3288473613) (lf 954863183406465078) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 6493884492663606050824) (lf 34638307581975) (lf 34638307581975)) (lf 6913024035) (lf 3375485)) (node (node (lf 1269787) (lf 116555346821204) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 7453223273088327909388) (lf 12819292319) (lf 12819292319)) (lf 2023543) (lf 100064618528822)) (node (node (lf 11476983971) (lf 134699569905676) (lf 11476983971) (lf 11476983971)) (node (lf 7181295691) (lf 972868784883023904) (lf 7181295691) (lf 7181295691)) (lf 3326231) (lf 7114358795))) (node (node (node (lf 1187977) (lf 7114358824) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 1103490771497566246) (lf 7449468971) (lf 7449468971)) (lf 1777753) (lf 3359063)) (node (node (lf 1543675923) (lf 100062672486454) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7674593206973476683784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 61030076604459) (lf 837755301926486044)) (node (node (lf 15944730714125) (lf 123152416637014) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 855765297221861396) (lf 5033746499) (lf 5033746499)) (lf 25502367852) (lf 102263910219834)) (node (node (lf 11544076450) (lf 134702523645972) (lf 11544076450) (lf 11544076450)) (node (lf 1695823) (lf 999900283352629284) (lf 1695823) (lf 1695823)) (lf 3227943) (lf 774704904525938716))))))
set_option maxRecDepth 524288 in
private def p23528 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a6aac0e300be35526acc30f034e09f41a14d5785220d3411e4c9180c63242653c10300c2329a63ac4a518e9085e035821699d315e46744c63811e318a630c08f18c10fa604883e8843f01ac10f421b80d6086a10ec06b043908f6047823c846f023c11b4239811e08e211dc08f047511862ae8460827b01a409e409f8116027a052c08b0149119e2ae846688c71574231445f8aba117a232c55d08c930be0468c2e82e702340b94171811a05c2615c06b1855355667880709aa7094430dc6270c2f1afc30b45b78b6e1b2c30d8cf89aa3089467c41918662099a0c7c1910b16063a6a7c27701d20d941504ceb834e018c16f8cea8bcf02142f343af80da0eba307c5d90c7d179e0b582330c1e179a321c6970c85197e322865e8bc31b6c2f040418106037c12480410131353607f812c9a9700bc1ce4d49811a06cc69a4d4783ea30d26a2c1d71a870a5c10cc06b04313506018839c9a7f075c101460b8c1608ca24cc499186d173e20c85348173173c05c4d3d828a0c1a69dc49309a934e607c841701ad34de2218c3a9a6b03e4699c41901ad34c61b281c49a5f021c6624d2d8c9e16ca2d5c05f011216ac6894d2b8bc61942357c6c30d5d34a61bf8d08992309ec6484d2781f2348a692c6670859196e36e865a9a47023c14380d68b93017c03ac0b90b921b6c2d98075000e340a690c2b301ad32ce05c8cb3025d0fae04883ea9a3f01ac14480d69a1b017c68643e78122107c1f34d1d85be180a68dc56b186d346620a8cc09a2f13dc2904d158d2e1aec2904d138802017c1bf83a69a23017c1d34d0f812210841f34d0d801201ca2e9c5d30171342e02f812e9a1313fc1f14c3f897e30fa683ccc70cd534162e480b89a07081410946c38dc61b0c2a54d0180be088c01d807099ff0ac41b94cfd998e186a67dc0e3044a09d43014cf986ca0a9a64cc4bf0859180e02f8cb90d2e180c1088011000e326265cc05f0b76177465c46418d72190267bc23f056d327600b80b9193a168a308c6970c2132860478ca099eb076413546598c8a19622e5c5cb0171327e18780b9193e059a61fc0b9085a30fc2e44cf381e20ada678ccc9038933be158826a99db017c06d809900e6331c2e14ceb820604b2117c30f045d33a622184ab0939188e371862299cf0a7c1b546378dc618da672c5d90be9183e35c860e8b8f184434b85c699c703c412f82b69963022c078825f196133863688648842f0a2410b4cdf8ae233762bf86cf0dc61b8266dcc8705a9317662e84c48d1b1b8c3464cd98aca15c2368c6d30da117462e880b899af0c241b84cd5886a135233ac6e30ce9334e15e82d499a30af41694ccf8836035a661c2bd1985182e05c8c9d0c15182636d8608999b159465e4ccb83a213dc10a45ff8d9617fa664c5f5198f1b2c2db4cc580c202e4659813499870b4c63983148c6b1bb431a4cc181220f9a65ec2d3190f321c2b840a38116028a311c62305a5170636e85c0991f323c1514c378a9615fc61b86c09963014404f45fd8dba182a2d6c063197916ae32c80b90b5a174a2d0c5fd0c0616842d585b30cae32c22e6c5cd017132c665880748ca71b2c3294cbf8c061a5c32b4cbd83a2084a65dc37f08ea0eaa65cc071000a04b265bc091082a035a65accb3017116a62d480b88bb31b2c2ec4cb38bb21b2c2e645a98b52173a152c0b90ba20a9430fc5ab0c3d32c600483a68bab1b6c2ea4caf80c200ec0718cad80e2323605c8c8d0b6532ae35c85e6995307e443f45db83ea25f22d4c5a90bb604b2050c08b0141325664a85fc994f06940964ca58db617f2651c30906ed178e36e85e29943076411e464f8db6193a64fc5e3193b1b742e54c9b8be2071a0bac08d02e918062ed86b90c0132660968071192f175464ac6db0b65310e0488c42992716ac30146b38dc61aca102c603017216ac2e841ff83fe007c1024177811a05da648c1d1042105de0858176991f02e430c8c8d8db6172236fc6df0afd18ce04681768ae711fc2b945b18b6218ca639cc730c69078e0f081e30ab5322e2b0856e9913045c0aa4c878d9e3216371862299071b3c2b94c818d3616be2d786d10add31fe36885af0c920d9a63ec1db006531ee33b845498f3076402882008c5b1bb43164c7783820da263ac125032531ce37686208c4b0b540eec57f03ba1892638c2bb04160b8a362c6c50a9519de369867698df19cc345c6ed0d1531b62a5868f0da61b1233fc6ed0cfd31ae1918325059608e2632cc650ab531a6369862498cf0ad415680d698cb00b401784e298c7079c149823898c30a3c11c4c5f8ade130c62ec6d10da61a6a62dc43f08a531661918327011e0764148823898af0d341914c55812210741c483ea98a70cb41934c51817e030c25b4c4f884606dc25b463d8db618f2000c009000a0004201846d074a04bc626c65518971ae42ed4c49836e15b409e4c4789e631162bf86a703bb1b4c37241db83b607742ad4c43883e0faa620c42701ad30fe36d866687cb02441c1841507c930f62bf83670dc21b8c3234c3b8af20f84287849b187315fc3458c378dda1b7a61ac57109da1b3c352c6e30d4930ce2bf86170d7e1b9a618c57907c2127a217c42f086f10dc06b4c2f822605ca224c5650ae5111e2238449006530b629e82d29857077c147821e985315e425584430935) (q (ReplayFast.packedGroup 6 0x1cf43e58091011e1fbc0f7822d07c22fd2283c3e10a0d2e7622a82d5173718ac33e4b3d8116023c0468b3d1786090c5e24b6f8666022c04681948ef30ccc045808f011a09b42c381948d7f1de4063801b00561afc10f873d040602343f281f517820b7c5ce4b6d96de0b7c5b68b9b03022cd235fc73d0d7e07d43f24bb5818a00a409e4b6f811602345da8b6f03022cfa70ec20304d9386e28c826a9c331b2435484ea9c2f09b470ac01b0056080a3f3c7e70a09382e70a857099df162c2c3808b011e33ba700c1610f892ede2bd869e96e715ec7004b4f811602345a78b7296ff159470b4b4f9c162dfc0bf8b4e96e72dcc5db4e1785ca15bc70ac5b10db1384e31d83149c2314443ba4e0f8eba121c3b34e0d811602342518194969706040bd8b4a98f731ec3634dc79b8e114a5b9cb7303022d12705c17b02fa2c925acc17f16b138261478e0783be0862702cc970259380e1448dfc9c03144411686df0c6a0c4a0f3c1e503ce156a6ffcc29090a12ac3468699098937f60eb82189bf733b419a80a09bf3018c0e6859e9bef10341bf84f7075537d60818cb297f703940738bfa9be70a1c11c4df189b613c26f7c3f11bdb0fb45934deb99ba11225f1cbe30749147e27f851e9bd3023c14880d69bcf03fc0818b169bcb14640514de38b4616d2659c0611965378613981cf048208c26efc1af021604f265ac19f196a04ca6eec1b1063a0a441b04ddb86960b1c1904dd998520fb42614dd789b213b26eac43f090211526e9c4a3099d3746250858c9b9f128422f41858bde06126e6c6a70d69372e19a85190b19372615d862b05a5371e33d86e49b5314346d44dc58cea1a94275854508a5370e1cc83fa9b831b2435b85069b7f18e46348cd29b7b120c6de8454862f021404383169b7b19ec36b856e9a430aac6904dbb865a16326dcc52501ad338667083689b6f123c2664db588fe36ce09284609b63120c6d347e78d6e1b223e0c7c10a1e1f9a3e0c7e70aee021404480870dca1b7c34986b10a0e151424f87c09b5f15fc29b856e9b5b0ac429a4317857a0c5a6d5c1d9047136a604480871b45369e66e856e9b4b33a42d7c5af0d1d10de20c84369b47136c2834da18882127a6cfc0630cae194c64985cd001a084a357c089081a19320fec01d03f913ee35784fa9b3b014c0504349861e0d226cdc055040536661d38d2d00e1365e03084750dc6313409a45bf807e018406e8d950dba17542df4d95830202621a1c27706ca0d0a6c9c27706ca174432183429b23128c0cc4d8f807a0e9c5f1cd2d00e52d565aa83f917c5363604684b301ae008c0b94d8b8926134a6b2c0991aca071a344c1ab05be04b22e3c27b03a2171a245c19f01fe11b4097848b0d12177a6c4c5270b19361e27a86c29b0b12942c64d838ada16521c6c38d0716156a64fc08704fa327a305c08704fa0c3c3054ceb85be33ac30082109b03148c2ca4d018882126a30dc1cd1a023254108424d8c3609326bfc4050c9935f603481b501ad35ee1b7858c9af301cc6bbc5bd0ce210b26bac5310b19326e2ea8c9a9ae706d4145836d05de0d826b8c04f014135ae07880511ad535be19a851904d935b614581b91a6935ae12f80a2988306e46204d698bee005a6b3c37b074935962e085f29ac7108c1d74c41853231026b0c2bd0625357e1698c850c8e0d9a6aec4c1038d356e0c5858c84c3098c130858c9a9b03cc0c680a09a7318d436f4ce5897a11ac0e38ce5025d34a623a81349a2306e425b4d0b87020eba684c02503f9341618683609a07014405042698b4e1882024c04901410996134858904c933ee62284f099f31a2c24d4ced81e6028a2e3c0990b8e08c21c3c57f0c960da21c2c387070a156a665c0711987325c6534cbf80a2098c05143058dca1a7426142fd85fa15541824cbb997e0e9a657c0631a0516ae20485aa8b4301942d04c99833e32ba117c087045d31262028c988ddb09dc67c46eb81123422374c0891a511b9e0328cca8dc7102c65d46e1810633b236ec19f1a991b6e0368d388da7067c68546cb833e33ea362c4031a211afe2bd8cc28d7b01540fe46bb80d23122038c05f00e101de02f807680e7017c039407980be01e2284c5770a11141e2bb85068a0b15dc28245038aee140a24dc5790935059e04281668423018c1084231810e08c20b4c08502d105ae042816a874f01941d34099810602621d2c06507490eae03283aa875301941d4421580c60852109c063042504d60308134825f0184097413180c204c2099c061026504b6030812c8467021c11943e381120f8a189c57b0625127e2bc849e893b15e424e43178af60c5a18ac57b06291ae636986c48d071b4c34146318da618c2353c6d30d4d1a7e37186e08cc31b8c33045a58d961692326c6db1a09167e36d859e8c971934325463b8c9a18ea315c64d0c5517be32685ee8d3b1a7c34e46938d3e1a4a33dc69f0cf5199634f86648d6f1afc35b46638d7e198a354c6bf0d51169e37685a68d631bb435846458c8a1af2344c6450d1119c632286708d2f1a5c35d46958d721a52343c6b90d0d17de35c85f68b471b742d145fb8dba17ea2bfc6eb0afd1b96374857e8dc31b842bf46c98dce15fa363c6e50afd152e364854a8d831b1c2a545a78d82152a00bc5a7002d16962d280168b47168c00b459f8b3e) (ReplayFast.packedGroup 6 0x84a3b0c1d10ec12efe02a812696b30e646f84b4d969a2d645df4e0d8942118262cc32704aa31626fac39912e1376e08986329b971304216404981de01226c1c255040307641004c6183be318264dc1a51936329a4a3cd8306c10e462518dca85ef024403482fb05ee078c2ad8391006524b66ed892d0906251a6edc481090a24d26d8c33306e1366614482189b23021408181a519391ebe28984ea8e8b158426c87450ae11e8e3d787a3090a1e7a3d7c48709061eba6c7c2bb186d35d62898c348eff13dc3bf4c078302301a6afc44108a5352e63f85749a73132c25b4d0985b6377237ac727023a1bd21b7c36f1ae92d360c0817b169933860d68c1f88ea04ba603c24901312fde05e801901452dc608b8b7097eb006468446cb85be1b2a5f6c5630add2f9e0e88cae8b5b09ec2d6461b8446186a5e6cc870c712cee2b68b3a967f2cfc66941d58a7a0b520e9c1d503a6169a5e2c56f1787169c3664bc1819e032c25b4bbb8caa194c62585cd001604ba5dac20b0e752ec626d850d09d92eb638981c10f392e961408d1c96a7321416c4b4996922eec0bf8b52969306040bd8b48974706946fa4b9f824e054a5cec6230d9d2bae0fa8cd095b3028456bcad715b205fc5754ad7830205ec56b4b7d802a001c6cc4b73822e054a5b8c06900ce054a5b7c2bb1abd2db61bd8d8e96c701ac0338aff17da089c6034b5f8f0a0b4a5adc7b30ebe082c3954b4f842a180409a4b4384aa0ada59ec34d06560dca3a6c1ef03ea1d3259dc06b00d20d5c1638306966f08941118bf685fb01ac034834f05f91f2e067802707d51ede2c28e1c8b4316e432a8d0d07490d0e0d0834284271684109478f847a08e41638783865a0c8a3bfc28304251de61c183ea8ed715b42cb40df84f2037c2e64767892e05aa3b2c1a5020604d23b0c27b04291d760ef82388a3b08c430986450a391d5e67085748ea70cd40ca8d91021218ca348c6b70d211d461958dda8e9f01a403381548e9707e40f787308e9301ac10c802b01ad1d1636786a509d51d0e195858c8e83136c27547198a7614f45ce471589461342388c56d069e1662387c6650d55061600e8d4a818f1b1c63482d2810306140408757018e00ac10f87230e1e082c3c7470f8e86022c00d808f0056300c5b0824504022fa2116c3ed1815020604081850122023c3a987cb045a1fba385c56909ba30da381c11d0e291bf626c8c368df31be459d83ed166d1be61f883f517611af6015821e898f30e46744081830a1af404084c70df21c0c37e47078ac636c2381c76502c2022c046809716851be65da81850d7a159428b857b0afe1a7c31586cf19a615bc08b847f02ad131e38f84c70ecd0d0636082478cf6114a116c22d07c2307a040c6bd01160234040824706820ccc3bf43418d7a0204385857b06821b7c34587110e0e0f8461443418a221c42123c341098e06141a085650af6022c0478703090e15bc3678c850d3e3344125824716c5131e161857b011602340c7811705aa18ac5d14341897215ec045808d1c221bf41a08e0f0eba1b9433d818f022e1de21a0c3330f05020635e857b0102384436f868b0eca0584674876081032ed40c280810d79025625b859a810315942bd809101160204047808d0a2e1b9434f869d0d9e15bc24287b7058608b45b98bcd175a2d8c60f8341067e02540be8df50802102c26346bd830a1d0435e87450e1e1be4045802900360234093811d16fa2dc40be8b228e1f159438f874b090e15bc367867516791af63a08185176a031c045802b011a1d2410f87190e1e1af43a0808d02c22f24105874e8e1f1d24161857b011a129437c81610ea22e7c5e4857f05be384a35ec6f906661daa0c2c6bd030a1c3c37f87410aca15ec3a88cde968b1b3c2b84b4185aa2cfe31586d90add2cf6045808d031e045c5b787488ea3143c3a84b358116006c047802b1c391f6e045808f1c2a09923c5c4ed0f0b1aa4313470f830a1d0c37fc3310116023c1588e1a8c730aec16a41858d7a06143ab86390e3e1e1438786ff0d9d1e0e045808d0eff12943b5c125032d1c7e1998e0c8dff1bfc38f4733822e065a38fc69f0aee1e42387c449090a1dfa37fc5110f2118e637f87830e4608fc048808b003600ac3c8878b040207c404b83e116bd18c61ea8534830b06145da86bd17821c7c399823f0056006c10080c7043e023c046863103e22f0c5f38b5b0dfa082c38746318ed6159416183130c7218c4171820b0fb51cce11f802b0036080419b8bf5018e00ac10f808f011a38845e1471f847e00ac00d8201018e087c2bd808f0e3e1ccc16185151a720c4c19b8bf5174906165da8bc1018e00ac10f822d167a0db40c24775966a2cfc16f8b44830b15ec3ba8711178a2d0408b8517012e06142bf4b41811602345b68b4e967b00ac11f801b1c3e2d041008b3c9c3f2f0470f4e2383ba3342710cba516b61bf270fc22d178938062b786cf19df32146684b4181160234122824116812fd60f781f90e652f4e26d84ec96b7022c0478b5b02fa2f4a5e2ce010e212f06045808d031e045c669862b0af62e8a5d2cbf3174a0b7c5f34ba38a2e15fa5b7c44108a91de622a84410ec91afe0fa820b17451af65da87950d7e1af438a81610f951af63bc8b6f0d7a33bc3a946bd811600ac046823f0d7a063a3bcc7790ea6))) (q (ReplayFast.packedGroup 6 0x3a3a49ecc7f0ae124ee16383288b5f12142d748118886256a355c56119bd113e2278d0f1d3e33041f480d501a610542108d81006200bc2cd85550a9a157c19b86ab0472204449e84d090233a7c687844f198236042aa854d0abe10842cd83370d563adc1f4803101aa08e41ed88110b120c9c0af893b1286269c4c6899d090231ba4a1c5710d9e1a3434f8da10a7e22e40fc8d749277265c2bc894290233a7c687844f198236042a6855f0842166c19b8eb50d5733041ed85191b76396414d86ab09463a6c4a2895110ba24ec40881f509063aa24a2c3670c921b442b88905110e07d45b746ab85361aac4a889451cfe15c2355c3670c8e192434686d10ae219964d3898d18522672123c2470d55113e3328d1919820fa406a8031005e31ec11c844e927b162c2518173064d15ce21f897a889f36042af855507b6113c2c38589099a0c9c23f815f0a1e15dc49e8eab18de3b82227cd810abe15540698e290a1e15dc74f844f02e63b44193869f0b161b3c2b984cc9c530cbc2518e5a98f733041f48d810a9a1554332802f01a634641ed85191b76128c0b98c530456392c7738c7a9a1f0d34687859a92730cac1a6859b1c5210842928e308ccb0f6c66083e901aa360401885550abe24e428585890a3208e4193815f0aee250c7378eab090e120c33288ac9cdf15dc7378ee098df0e6472f4943927a3b0c73a493d8dca1a7c34986cf1b4215bc4cc4939998210842cd834d07d200c401083db1cb224f449c4189831209b249ecd810a9a155406180d5056e0cb46dd84a7040624f473b826c92733a7c6c0834d0a9a155406180d5056e0a6c2bb832d1b76129c101893d0a1e24e249ec32d031209641934939866e09b46ee818f022e30f44a1893918de24f2616c62b18593bae1cc8dc69dd31a9c3244ee788fe134a772c5110dc93b8e2208dc69dc3199445d4bc585762f1276fc3991b893b76289869e9db72d7c6eb4ed9965211d45984ed783de21926d1c22b1b453b5621a8d8a8ccb15dc3324ed3857615a42d34e799cf2258a72ace551ba93b0647d8ec711812e760fc8449973a112275fc47f1b4d363e15d8825904a189c169482589b61aa4276444f889e143c75f8828889f143c7608577104a200426e856905761b1c6c78da718d2113c16a4ed18a1e15dc2bf862b1d7e047431c89009d9f165428d85029d9b15842b84ecb8aee337a764c1f91d113b1e0fc8ec585760b4a332c3990a1e1b943638e4b0cca1a9c1fd824516b13b0e241848712f93ad606a80c31d693b062878ebf87323af626d85771c313aee6e4857e9d730cac163834b06453ade289851711893ad615b8e589d67121c758c11d1c9d3abe0e083869d5b0e643d7492d925a24da727c7191c9d3aae2bb8da69d53047438c84469cb3105472c4ea783ea375a752c51319bd3a8e2aa8c569d4310541f547458a261d1274fc3571d3b15b42cc4e999c9a115a731c50f1cc531ee74d857718f60474414881b0a1e391a63dc5771d32261c287843f18f539d673a89a29d3726ac4c28dbd104d3a662bb87190a1e369a74bc39918b53a561c783ea9d2715dc287869e9c5338a42cc4e918a1a1a7a747c2bb088630da746c1f51d113a2e18581529d1315dc26d850d1d0f31142764b9d85762e72742c5290b293a0e66982d50576234a740c9911cc312144bc44479cc215ba091c091088e117c2308383024600ca6ffcdff104d39fe367868d1cfd320664084c49cff24fc614893a9bff252c6ff89849cfb158c7204e7b9852262a73cc48512a939de1158e4a9b4714346d14e758902261a739c3571ce52d162bb84dd0ac21b0c5a24e738ada1672738c67b0d5538d636f8dc10d1638d2737cc391b4139b6241897e9cd70aec13486389cd306bc08581729c9f15bc3678c850cea393a637cc2918de3752733c69f0d8e1b3c63481d50ae1399631082d29cc713746e04e6196a61b3a72fc4411b4231bc2294e5b9cb636026dec43f1b7937fe0e08dfe9cbb00841014e5b8a9a163272cc4210a69395e157826e9b7b04742b18dbc9cab19f431586389ca71b1c6348638996b018465a4dc18aee3702728c48709021ee2722ce450976130452b4e4b8aee14347254e4f88aa39362a482d49c97136c6e04e4999ba15d2723c5631b4d391652984bf159d390e1858aaa9c8312146d3475389461d4a6b2c0dd1ac933960d18ce4993f069c64f460b834e182a71fc0e71b95326e0718c9a980f03a460347b78b021eda2d0c0e70b41037e04180de9c7b038c0e34d97835a365a1a4c27d069136360d98d8c99d70a0467545ab81ce16aa5acc50d16b11d9e0d487669bcb03cc6f24d95807e3652117c27d045d31260758c488ddb03a437646eb881a1baa374c4090dd11b9e13f86e68dc7019437146e1806e1b82709c1e11c25360e02c8d829c7706cc0b94df18a1a37c26fdc0f31bf51b7603086dc98af0cac62b4ddb8366376a71cc1b3185d35360278d4c9c6f13dc1094e358a8a127a719c0c3198138c611c803107d538be213829301ad38b609284648f6b02243da8c290f8538ae2bd86c89c5315541904e2783f20942712c1d7043d388616382fe8b5f16bc6144e1f869e1daa0f8c1f10a2a375a70ec2890439181e35286069c3700b400e82029c270ba410d4e1183ae086a707c0e50425353e64b807296fb09046a7421396fa) (q (ReplayFast.packedGroup 6 0x228c73788fa914710fc26d850d0aee3bc2332c96512ce228c4a988a709b607e42b18c348b5f15ac1a044e79d7e236c27384871b7607e47708deb0e0e39bc44544e791b638a43638c690d4e139c240898d116607e46f8845105b1139e71486c718d239bc6378dff0cca136c27385ae9bff38a43638c6918de11046ff8ec50d7207e44594ebb8aee143477548db9df2229c73788da914f145428688a691b7236c0fc88a7113e22242bb864891b736ec242895911b615dc75d4ef9865e256c45489730a2a15dc0fc8ef912723aec4714ef982be131c4b04ecf920a22544778ecf11e93bde5cd84569deb3aa43104b599ce22d62710ce711be133e667c86a2901b0b1c4068e209de715ac1348ec49de31ae43634eef8ad60aec134494983ea2522128c1f90576094235cc2bb0ad61ae2776c53106ed3b9e1ca84f09dcb07e41284d5383f2354a771c4db0a09363e0fa8d8e9dc315e42bb88b88c0f07e441242298c0e08a2768c5790aee265a767cce90d263aaa765c41f096d39de34885029cbf115c7388740818f07e406346778cee39da6d1c15f19d119e61f083991abe397c33c815f0d6e368c1934db7873236da68dc2bb0886346a764c3990cc93afe2878eb69d6b0e341d74c458aee31145ac4eab8aee3b926d2c5631b493aa6345849c8cef1a3c33b8d5e9d4700b4018844a864b0d341924e9b89523b3a6f9c1d91be513862548598802f15e461d86b9186206a42708101002d39fe2b28cde802f059c65580169cef110424e48d78ea231842b688d69cdf0cbc49c816d1cdd39ce2bc8577132139be1ab8e9f0ed6148c25b4e638a76371a6ddcdaf0c5636ec1694b5f8a1e2d7a72dc50f12c9354e6a982d29cb315e42bb895e9c9b15b41854db7887e371a405c08d0056202a2a4c549057637fa165c2cb059a00ca0cbc08d0116065a192c3250646023c2aa8db69c973a8c6ba4e31865e31d2714c5790aee26726ffc8f511de24142558c3a927f15e42bb893e9b8315e42bb88f29b5f1b646d74dbb8a8614f46d34db7869a31ae63583250526165a6d6c5630aca239a6d0c2c706ae15b4406830698c70c84631855a9aeb0d342cc4d0f8dbe1a2c6184cdd9c9a12725afc5171171298e0af832291af0d2c46b473383de0b4a324c5651c810b5e08b8b40849f0cbc30a864906ce0cdc19081990456024c12742518d8e1b24634861705ae09440498732928b057c49cc2c706ae0c8a498c2c706ae0c8242ec1ef1d8919962bc8ee28c470e0c1f445af9d8a2412227cc350d9e151c31141d58a7a2d7a091c44f126216bc09183db1356267428985790cc9048e6608421082a048c2d8832d0a320fa401080310b5e113c1ed81d51ce636042cd8e5b0abe0cdc25289451a1e080c42e830b0ae224e40fa8a6319b924e6289894a8f9715e466f41d5932226842bc851319be157c6c041238b5e048c75b8e9f133a232c4d581d51209048e49c8122888f13646ba438f9d6e264445f89a111f207562bc893c824716bc1f48eb70062330406a823907060e3c017842101a6113c09181731b02166c2aa855f066e0c9c2c4858b128a117c49f847f0af2369a091ceb707d20e0c1c7802100621f2c252812308ca11fc08b81d50af214dc45c8447132d343e6ff89968ccb1b7c345866498ff14646dd45ef8bda17bc634857f0a860b5263dc7851bad2dbe0fc8c7a926b07e40fa88368b5f113c2d78931894234646db45af87d2330474f8d810842166c1a685550b5e0e3c018844f0aba0f6c5b784a5065e163428585191016057c2bb86c70dbe31a4345893509b63b04637849f1852152449888b298df22ec76388f4926b266449a89a296df0fa4660802f01a60f6c0b98b6f18a608ac2878c6e96df0e0c1c7803107b6202c5b7850f0b16119408b85770d8e3b246348639112931be7258dc109ba26a2498c1f912612dbe2bb8829118e268c4a689a9120214440e084dd0d3e1b1c6e0864718d20dac1208ec4927b07e475d483f83f207d441f49359852261a407c50f19bd2036630832090170c9c1918291047116be68787cb089e24f466083e90062008449a8d810842166c19b855f0b5e129419781231cb611fc2858eaa8b5f0f6c5b7880f101a16bc4054b6f8aee2dba223c1f9088d25260fc8834927b0f6c0bc893d19820fa4069802f02e625246c085551cee314a4a4c3e9005e05e466080d302e60e0c1c78031089e035449e850d0aee08e46c085550abe0c9c2c58c6e83ab1b1c634845f08ca11fc08b81d51b4d24f60bc83db19820fa40698421005e05cc63f85191b02166c72c85550abe0cdc14d8c53045624f47318948926b128449a4c7f87d200bc0bc8cc101a605cc1c1838f0062035422782391b021554193858b0922117a63dc6c7126331a435382d7126213c2637cebf08bd25be08b8638928707bc43d4935882a36da498c395022e1192495c49108c1169e2428958889f113c2d3895f0af225ac28989730d8e1b44766896e925331a476248d7861238822d3cd0f0b4d1b062b2850f1d9516c628c8dac8b4f113c4a18935089e3a7c46b82bb126213742bb856512560f6c66084210b360cdc49484430d82152c2d386930b621b3424d82e508d615ba4a1c44f1d3e33042108d810b36157c19b857712862dbe4a2850b19bd251672c829b1279250e2bb89610a1e25b4471895b09b6) (ReplayFast.packedGroup 6 0x55233ccc05166e2c12324c87d04162692312c09b032916be06b809b0ea51416251858c88cb026c1354393866a026c157826a871f0064013806700da0e741ec42b983f223220b6c16d002e128c66a416d802e123c0b6425187260b2a0fbc4db0a0505b6128816d058e0ae428281f684a30944286816d058e07dc6dd81f91d923b02128c16d058e07dc2868577111637ac444416d83ee05b4128838f08ca15e42208dff1126112447384e51bd50e3e0b6832f0cf2136c2bb8dff0dc90946128816d82da005c197880b094636842b6835716763a7c273838f101909460fb88a71cb237ac36386d11916237a0fbc25103ed16762498cd48a4f0d341b985270b2d094616382b91c52167412888cb133a24141cc864884a3136c12884410c4a22cc2d788948c4b07e41cc862484a325ec21f82508b3b38a44ad88a912e6238c4b084430b3916be1cc85ae8c933b1c5cd8d5e8c4b38846af46159d521b7a2cec4db049d05b6197835b02da0c8a1c7c437071d139e1ac85250b2d0e3e0a484d484a323d47778c6e849b12cc2cd41f783ee07ac2bc8ebf065e093426d86c70cf207ac2bc895b0d7222344a288e2849b3bac4b941f79d7e38a44b08db712f507ae2208810802f093412884e7131e268445e89a3061a005c73788f6802f15dc288857f0c561b7c34586c7094a1f443e681790aca0aec1c7862505a610f40f581f7002d15263488c3084a3093412889ab0a9212144c24549849a09444c2824d04a226ac2b18ed11d6e369a128ce6f0a1e09421c7c2bb0c2a37aa128c24d04a215dc1c788910c9222ba1c7c251049a139c25285770afe18ac1c78e7d11d2257415d847f05aa045c2308e31087a057c446438f92ea12144ae4251849a231c2888577065e1c2c126898704a2093446385110aee155436f868b13321f94674859d02be2532128c24d118e266419785770a221b7c345859d1142261a126c24d05720b1c128838f134e22fc47c81f919990e3e126855909ce12946da838f09ce129426d857704a2093416382b90ab2152444788b511ce110c4564251849a156427384a51b6a0942232c8f3173a22e2128c24d08ca094416382b90a0b3adc6d7862b05a607e477088a284a31194465824d0a0a139c25285591c520942332cc6706ed185623f866508c1181e203827f0171152626d850d0aee2dba232c549094a0e3c26d850d0aee093416382b90ab211945b7883508fe22aa2a4c38f0a1a093416382b908ca131c30a8834898f1434303438f89b614342bb824d058e0e3c44a88b30ad63a3c45d438f849a156427382b903f2129416986270d5237c41ca8e2c849b093426388bf0a2a139c2a4838e911b15dc6874665822e18920eac1d509d9131e263824d0a1a136c33288ad0ac6351c41b466583f2131c26d850d09ce09342a48dad1869131e12684e71326230426d850d0aee260422185490cc9093646b824d111a1214263857909ce22c428a893d0a2a152447648d78a1a223423f84c709ce22ae2528579065e049463a846102be10f468748a194c633a2446c88d098e228412648a39bd6224a450c5791bfe22c475b8e46913f19c42fc488d898e0934286832f111620d449c815f0e0e20cc0fa8dba911714345e248358af2391c6f5888a8dcb228444688ab0d2710fc4734615890a121c44f44c7849a2d7c26388b91156136c2b18d471069131e2738b5f098e15260fc84a5065e0d5c4988da10ada0494115880d0332052404984671c4e354c1ca86150a8e1a4a263c24d16be119637284651dc2390445544659bfe121474088e50aee24f2128c1f90d8e1a9c63482d905a6045c2a38ee708c9093e0fc82bb1de50936737824d04a2057c12742518af21414263825103f222cc22188a2898f14142a284db098e2632128c5790a0a1b1c4948ece849f09342bc84e7094a141419783270456094426d824f03f2225468d88b284a3141446582511209093e2bc84e7094a14143638c69049e3b1444a424f865e1524772424d849e22ec282832f03f2315c1a688d7064223d415d824c849f139c45d81f9024a093a383c4851b491b962b1856511c91a4e35384f0849f267445d89410a0a129443c829f049e1a9c5e9424d84560c741b9829b049a0b4a282c5150a1a232a273c6e509ce14144b188bd134214442bb870712f9141637284e70d2614144628577115e3afc38345058dca139c349832f1da2141461c8e6f11fd30e62438ebf1bd5141676884870a2230e41ab856d127224c40af822b0e0e369c29c853b0a0a25d261cc511090e37ac6dd81ef108525762bb85111bd6391c4744693914a25ac1978eab0d26257461c88dd1272057c6748954987325ac2bb88a50a221b1c6348ed71d891b9627386e512d91c2e192815f133230e467489868dcb231c4d585110aee268c19786e50d26266438589391b46261a385c8c71356266422085770a22240415d870b135125361978c6a8b3b25342888577066e30f414f88808a0b3aac36f86930d6212742ce85049d833b8445c888d0a1a37aa6ffc515178b07e46dd459d8952146c2ce48e78aca2f1246dc22b0a361412263ce291146136c263899c91471b1c37286b90d2633a447a466591f63bbc76044e789ce19944518e6f11ce15dc28688da91cf22fc4bf88f903f2120c22448db8d8e1c1c63488ad1d8e239a451c9a71302)))) (q (q (ReplayFast.packedGroup 6 0x74c5d68ba1098a2f7c52a84731b0e1a621a2c2d70236154c23882d7088e15b43bb82bb02361b4c2af806900ce1ea421f84790d0232141a282d48da70b5c3dc444785ae1ee416b84468a03137c3e744718e5e01b424881d3175a2f92223c72f09561f1a16bc2d70e5e157c2a9856f0d9e321433a856d088e15e42558da70ebe1ecc7628a890f3e357c27487b0888f15b42af811b088e1d8a16bc56d05ad111e0348067088d111607f844508f50b5e397855f08e214042a9811b0ade1b5c34e893d05ae1b4c08b806900ce3a2a369c56f0d9e19d46ea8b4105761d6a16bc06900ce12440e986fb02aa0aec16b450188e21cbc08d855f00d2019c3ac82bb0a021e5c2488c89168114062b786cf0cea01a403383451ba911c608d856d0abe01a4033875f088f0aec5a08345822e3a2a125c411039a1b4a0e9c4a51b65046e1a2811b0e5e111c0e9858f0abe15b42b786d70d3a1b3c35284c30852092c22485b10e961d3438b424b88521db42d8873f0e3607c43b441d382361cbc22383450f76157c2b6856f0d9e1a3405e801908e20cc4199809f03a61d7c3b187550df6058467441d38abe15bc36b869d098a130c07580cb004618cc366867f06c60aec2248b410086074c19b81a104961c24382844308f60b7c4dc424b80d601a40bd81810ee9074e15d855f0ada15bc366862d1682112406580230c661b5c34e86cf06c6019c3df85790986369c07581d30b222dac5868bcf02fe092c37044718abe15b42b786d70d3a1b3431686cf06c611c419b85910986131407587bf03a615e434686370abe1d7c3aa844318520af46b086c30a021dc20e9c5790cfe18b43468637190a017415d82e305ca22243d9878d088630a46748cd319a2358423c81d306fe1024021827b1b2122261058a19033e1a3464280790b6616e42ea85f7038a18e40bd8ce9111128660368067161e13dc58947bf8ec61efc15d8a6305c511c6238859a937301ac0338b01179601cc0bd8cf0888f1cbc24284468f770d342cd834d065611c62958372868b1cbc08d8345088e12ac23887be8e5b047431c44718abe15b4242856f0d9e11c423a84ab035a12a43968a190abe26e42bd82bd0d8613643dd4a198aa6032c0118e4b02e61e84495c4a5024a24aa396c675090a37543b1836300da01ac5b8872d0416286460c4447888e1eca544c491151225bc23144478abe1cac3d881f5088d2a261ca87450f6126e63be84ab0f0112be15e831488fb144c73e43458236157c2b683450ebe0aec5ad8e0b05cd0d1639784ab0f7e1cbc25584af023612141b1855f00d2019c544856f0d9a18b433f847d15ee0aec1738b7f09ea082c10788e70af626e45a08345007218fc663807695ef15b43b14a898e5e12ac237806d00d201ac5d4856d0ec6298e105872c85fb0b0c171411b819e032c17e84b702350bf617e856d0eee1fa43dc88e10f520d8c036806b00d22ed460c8ba90256303450cc06d00ce01ac57e814f17222f7408e811f0d7f038c0e28cc900e5046e17e87b9023615b43bb87e90f52157c23a86bf143213643f14a1980d601a450c82bb087e1b0c31782e68d7f1fa42b68bb50eed046e17e87b911c21cbc2b687770f5210fc2af87e902361a0423d812b0d320aec26184c501d61afc33e862b05aa0d8c0358067023a047c0e285f50e76331c105807316011afe075843f06c601ac03384531baa04740e285f50e76331c10586731601046e15d843f0de60d8c036806b00d2019c02e86751baa047408f811b0e76082c60d8b0117562a245f083a102561b0c07181c509be35a217ec06d00d601a43dc86bf05fa2e9c606846d0922304a17ec6bf0e76298c17e877694c7082c3f446bf8e761ee400c80250d7e1fa43f1820303ea298c10583090eed298e036806b17d611b42488bee8d7f15b43bb806b00d2006401287e90fc6080c35f47d7890e32023e7cde300e11cbe39787cf0fad264e161833905c5263e28686a50d66375c3e9c92910051f3e3e987ce925307a411582668fa71f4c26c85610a26351a479c30905f923863d187a909021f5a423c03f180d0d260d3834883ef14340fb48038a1a3b8a3a0c50d0e811dce06e8d94893315e424c45a980c216a23b7c1a11b251c660308bba8da713dc65d877e8ce700f403945a18b42312c3698013000a2f8a157c2af0552035a0f9c43503e50afe08e8cd283e734ec25188030942238408e892911da23cc22184550cfa18ac16a82bf05820b64339867f0d161c643b9876f1b1612a424e849b08f211ec1bf8ca70bae168c0f98846925311fc26a84a1125224124bdc4b509a1258636c8ecc92bb123c706494d8a4636e24a2c4b31b0125061a9835101ad24f60e084c49253238424188ec91cb026c72b48df8bc616d2230c125091e133c0c78ddb08c1235e24784ce917f0cbc28248bb8a2e22c62bd8e229157023404783269117024444548a381aa030c15b423b83b208ea450c18f036218ca0fec02d03f9224e5888c1d044a3082447c97b07c22632445c3830065222607f812e906b0ac41374811852208f22abc4ff046109462ac855704a1125631b86c3092a0c52406c2ff02920c1a2b9c475174507ae0f5857312c1202e01c80728cf319e457b8b3717d11f460f78cd08f9b123c26a470b80a633b2372c30b0272055233cc679044e088457d46918276) (q (ReplayFast.packedGroup 6 0x29fc53e8ce107da2a1c20f8a808e5317ec01d805f0aba088c0e681fb157a2adc1cc83970e52168a55ecce10efe2af456983ed083e2b225d4c4d1007603f405982ab004600a4690843102b200b45138ba90b6617541df8abf19c22b3420f8ac5043202241bf8df915052ea63e684d082b3039c0718a5081671b94268806f1c3603f41588a6f0076390c16d813902b228a4059812d189616e403980e70a662b2a059c2db016602a40d5861b15660bb454246e588fe1344037802300520acc15582b10dca10c406b813702a91b9623f858309aa1b925d1c0e71af11b9603786e4973b29844ff881992860ff2372c47f1c362e8c4a186e514c1134670d8023005200b42c182ab05621344299852b07860f5c1e78219173a34841ff8ba9049604fc085859d148e290c5548a61155627fc260894310312ea670d80fd0b060c2c0a5814505b616744b18acb158228a45688a8514a613dc14180eb033e1f042d449639746250c50a846d14d1250e4a189630906268c0fa887c92871574240848512852e8e1fe89f9141227dc2edc4c10bb52e7670d854d0aa2153c09b824b0616052c5ce8306849729845518aaf1556287c5528a7906f611b427b824b03ea260a5d0c46d08d228aa5cec1b102292e6e5128ac1140a2c441fe49cf884a0eba268c4d10f5714cc4e844d185661eac26849cb8616271a3d5c121005e00742ae839d0142272c1fc89b289a30ac4159801d005e008c014855d055613441ce89cb07da0fe44e789b3083e1eac05044d1936a26f407584290b0613444ea8c49097e19ac33685d90bee068c07e81c702f62e6c51b89c70216287c0ab8ce107822a925cdce1b06160b6c09c86dd142a04744b14a4f87e206045274b919c12380c13647b7806200843db4b8781ce1f343398a668a3f09fc28f4b8399661c645c0c01307492236287888c96ff128c2ce47e18a26143c3f04b4d887e120c22a48df969a237a5a4c48d19a92bd6045808f1add2b7e1f0850f1cee126a56ec27d0b511276221849c8fa72d243e94adb95ba2bd456d824115bd2bd6121824515e92dee047808d06ae24ea581c17d038d2bce32983a68dc71b8c695876695bb2b74579824916052c4e2868d8e858309b407880a082330b0408c82d4915715442c28581011e022c455826b01012a6e4be8a251446039c5b64a1d81ce039454d49af99fa0a9a4beca270a6628724aaca6d0a66297a4a1c96d03ea21a249ac565190e3b1245ec935128622f240fc1f50ff90ff64aa811d07fa1fdc40f8b130e1f07d45bb43fd822e255422885830b0a0664049870f090e21cc4c381f50a260ff462384c1135d1c3e2c1847f0e1e33542edc5db10d91c3e4be847f09e7160c66a43fd8a260ff438784f292fb25f44c08b778a2607525bac54705a525562ae895b12aa2dd40ea850d12b12dd62ae886103ea2552342c64f0d09258e2ae896303ea218a5b8c0591a82080a5b7cd2d06d12c1628a8b0496d734b403b4b5f88fe391452884bd09822b32381c70310512d6e1da89ca96a3136470c4b4781ce19ca5a0c50d1d79207e2ae895b023a207a59bc7a30f71208e21d84d48f57035c0d98a428e07157440984871045065e08b85830b0a15740cb87030f552c4e08e881a8193032425b48198aba206408e8952962311b42358ac2863f0c7c71c8c62961f026c1374b0d8aba0cd46c24b0583f20752580cdc519052bf60fa81d485fb082c17e4af783ae366a3bac771044e1dd2544c5630956317a531c5870b1609aa52ac44109b60e643d783e119f1290e2c28583032528662088e3693730a4c11e499f928216624c9c5771c6925a64b4817f02f62d424b4cb4703022ee23e9c7d31651237e5978b7b02fa2e1a444cb7502fa2e023e9cb8302fa2dda3e7c1f503de224235ec6bd01ad1dc601d87708f9b00ec03941e3843a086417981e28f7f00dc04c47bb820604ba3cec33303291e5e0cf86be8eeb33f41504771844e01c23b6c46d09111da601b80728eb312843e6474d85860c523a5c3c909a91cfe0758d5c8e13386c09e46fb933e25a424389a88da70e241d746b79b3e0e9c350c00f002a32ba34dc38318850b9e030806305cd064628c8190889f0a5c10e41d5889e14e40ea444f889e15c2262c4ab09890dd618483748d07136c35486b70fa613b233bc33119fd152e13a8e0e8a03144c4d544e1830e05ca238c05f1959040601c810102f6038c0b488df00e5111e70983af1d6a00c4179821a888b103c6b343a3880611b46b343a181ee019c0dc8d3286d7023c14780d686d310241bf83a4868b12f40d18e3c8647042c71d42d7835a34a2106ccd3173637520e1c33709c106f607186dd0072353a094c06900ce056a08dc11b025211fc03480671c9a056a094c11b05ae111c36983450aa6157c397879d0fd215b43bb82bb08e21ea421f83a107461bcc035806700ba0da45d681bd03860dac3178681088a0c8c23d812904190c8e2b687770de6157c2aa80cf019601ac033805d13260b8c3c9833706760cbc32683230f8e12dc2d9815f160219cc33b420d8576083c10684f5193a152c1a080471b910dae64286751d8a316c1b5869f088b15e43e3436b89d21f8a1b4c43f0576131434c869b0d42321433a86830c963b1416a8c5b08f611141b58369008e0b7c5218aef0d86089c072850088e31cbc03580690922) (ReplayFast.packedGroup 6 0xfa418582db0a6614ac528815914b2101c16a413187d2021c05081fb0292016401d805f0536038c0988a21034209f4295897d145a101c2e68cc700e504c6071805907d2073c05081fb029e061411f819f09ca280413e808700be14cc2958a09141e101c2e585cd0bfa331c118867309fe280c0988a0689cb038c02c82b101420c2c16d803b1a9e1b721f4c2b101420c2c0fd8149029e0b6c0c2825900b200ec50d89fd148a1b740718d4e83f70ac4050830b05b6061412c805900de02cc2ae83e90a3e055409c8179030e07ec51a8a1b1526291464d84c10a662a420fdc18500de0ac4050805904b20c2c1f4851f02aa15740598139030e0b6c11f81cf09ca292450981fb145d13960c2806f0562028402c825906160fa428f81550aba02cc09c818702f20b6c2728a2114722acc64d84c10a662ac2272c059039e061403782b1014205542ae80b30272061c18582db047e13945148a3d03f707ec65344e580b2073c0c2806f02aa15740598139030e08fc2f08a11045e184c33884e48bc306840c2806f056202840aa855d016604e40c3817906160b6c02c85830bc238f42fa85d9026614cc37245e1834201640e782b101420c2c16d823f097213044a181330bae17f411785331475147e16d814105e227dc4fe8a0113f6038c13e861a87d30ac4050830b05b6061412c805900de160c08b81550d2201a4178811507d2206421884d487d3294c5498a8501c609ec30d42d5810e2b720fdc5d70bfa08ba082ca1f146e2a3c2a6855106c20b6c1818ca700d6347c2ee894d07fe360434b8aaf083e147c55340a1948e038c02c818504b22a3c0e7805f0142088c53c85330a5601ac5548aaf080e04142d987cc820b09fc043823f0c121934118819b034613fc08a8aad083e2a9a050ca4701c601640c28259151e073c01d82b3053608fc03885b30b6a18242f085fb03f602840bc83e9022e061c51b822f033a35541b38647190a334c16a810502cd0fa64d8806f0aba057423f83cb154613a41cc8e4910d102866ce80a1154600842998aa907d20fb4553454f8a6629420c2c05900760ac40c2842901ce01cc2d985d50a9e279c185862305b627643db814913be1b744ee47b78c4627642c189f107fa1b9626a89428c470c2c16d8583029e05044f889dd09aa1edc4ef454f830a0fe41f8854f056208fc3708179030a039c02c803b00e60fe42d985d5085202cc2c1855d06160b6c3728623024e053c0a0805709aa292c55d8a230f6f250c0cf81328c4706141f883f91406188c50346e58302293c3118a4a8a9f2a8c3118aa6830b02cc2ae823f0dca1edc093802100ae153c29983e903091fce209864c8f6f05e4370854e8dcb1b942998a088dcb08fc29986e48e5311b41fe46e593de1b840c08a508bd310841f54185830a2ae22a7c53313dd134620284bb174504e602781268263014c2ae84d080b30aac158805901c6036c51f8ce313bd016609885330aba0aac158813914da2ae4671825500b21edc1ce4139826202cc2ae823f0272153c2f48a4b13d21b840bc8181177e280a2f4c2550f6e157402c839c8b3f0ffc0d981148a9f157451f8a6713c21b840bc818113f2015c09341398262157412f8a6700a604e4268c383073904e6098825f14ce014c12c8a5d010e28fc02f80b30aba29ac20084d100e6001401c89f9024e061c0bc8a31193e067453281390bd2174c0b4827f092e29cc2c98a708273100409c44d1880216f409cc6711c7e0f2c53741318a660aac158803d026204e412f8a6d00e616f426883ed14d5134612f8a6d0ce231241f38a7082730ac41558533026200f409c89ef13c209543db80730b7a19c462489f318860fb44f64139816608fc09c418587ea2b1209cc13907f229b209cc55d0dc205e40c08bbf07f22822098ca3f14a2338c1fc89de824327d43b989dc822b161415985191a42348c0458e1681670ac414d8e1b09a202cc0838109022a0c2c16d8121142a28c46538c4b0b7225542ae8185170d048626880b302420074159813101c6036c05089de82630ac408a830b05b602cc0a7810709a203f42c181390f9a16cc2de85d50ce233544a181311426139614d852b12fa28b42038e3e82730ac408a830b05b602cc0a78109020e134451e8a2919861f3208ac4d1022a038c52341158166041c2688e1b14c2045401180291a4201bc0ad84310e522aa208ac0b3020e287c0848a371c362984268802d055604540dc8aad148e038c2728aa30ce604e42d981cd0baa29e465382db042d13962ae81848273134405981071c3629840848a37148e038c50f80850076017c07e86730b6617542cf8ce106fa2a9409bcc55154d045650f854d0aa20c04550821f14f2088c0e68cea81670aac01680b30aa2153c09b81150362153415884d100de054c1858219060d02ce05986e509a2386c016855d055629f409c81490216087c5238a43146e29844d889ff14f205ec11187f90fea1fdc3fe87f3087e15ac6d384e511cd29f607e8e1b09a202cc01180291a4210c40ac802f003a157453e8a6d13f2285401c83bf00e629a42d985d519c229c420f839d14d60fb45334a7d89a202cc01180291a4210c40ac8ba90e53134401d83ff01fa00bc00e802d0aba0aac14d823f077e01cc2d985b50baa32941ce852b04321ca45168a25142e13dc54d47298e52))) (q (ReplayFast.packedGroup 6 0x2dc1ff840908222cac599809101ae0a4c1468b1f1642074411287038422325403c46e784460e1659182f1163900ce03589d90ee201c458d803503ae00f40198385164d1b961e78dee8dbb14ac59946918cce3122334c27104e609d458f8e071639191e590822701da09e470482a304822c7a311c13d1629181e2038b328743103c1d08b308bf7359c1e48b268bf3039c03845e181da10b22edc21b0baf0bc4591451d84fe14722e7c41f1b01171e1768b228b8b329c58b45c386fe0df459483b7164d16fe0438be68b3f0b6c2a7cb1f1bba2c5a1d4c22515aa0de610283d51659081627b841101da12bc56a8b2302a22cbc58c824b0cd6194c1d383a906f20dfc23482048a3f2cbc272c151164512be0768283044a28621d0c40908062cac596809107410fa668e8b1486072c5c118c19d163108a67048b1e840b2cac6218b3083f72c640ce8ddf162d07160a28b2282b313dc1bd8411075504de6df84ae8263035c4a685cf1b0102ce2bb80b2822b038c0e240b38af215ec48b40a19bde2e5a02cc05917320fd4596405987f20fb4595404b80962fc413b8bf2809709cc13e8bf88003016400089bd00020ac4025830b148d012e0258067000215342a880b302a205144fb8a53142608141fe846d08d60c1c5268a5703720282059c001148d0286211811480fb29bc50a8a690e5227e2025c0010296291a000c05901661574158800105b60c2c4e5807d009604fc093814d143e05e4721819f0a662aa407584c10e7e17e4338824b085a2a94200813680fb14cc158800105b60c2c4ff823f00fa279c3b985c50bee060402c89cb0b062aa40508a1f028e390c26a8b9d0e7e066c38440a18ee617142fb81810616067c39f8e43079a04c203ec2b100020b6c18589ff00b2272c2c1825f14c2167440c83d71c85000602c82b1047e00040358533014205644e589d1136e03ac0cf807d02a626d417685bf01fe1b744e489b30bae096412f85fd138626fc0e782d5045e0ffc20289bb022a06cc4ea407d856201640ac80a1136e14cc4e889cb00fa000403580b30a9a15442c282b3055614640a7830103f62e4410c822900620ffc1d741fb8a9a154405082b100b205644e5807d029e0c044db853313a2000403580b305662734201822903f60002114c19f01d6157404582590272061c4e181791376021c0818ca70b52176413f85f513ae071c62084bf13a905661eb807c820b013469f40a180fa01640a3812080fb14cc2c184d502b202840008105027e2aac03e8d3f173904162c184d502b2028400080b30a9a15442ae82b305560ac40ab804b024e34fc57a81fb04b2061c62981050602390c5548a8f146e2a84260830f11a104160ab81870a560f0c11481b9020908a650f8aa9154a2a3c51b8aad155e03ac207808704fe15ca0fdc5850a322e42050c0a102b5056600080590b060ac418582f102b2274c0aa8af7137e14cc26a89d11286176a0acc53302960004158830b05e207ec0ac8a0a83f7052c158800106160bb4178806b047e081451481fb156601840cf80ff0dba096412f85d70bbe2a4c53785fd0ce2021c0e7827d046208bc02185a3147a0de41148acb01d6312416a859f159d08a62968ea115a213fc563420582960ac418582f10a6605662c184d500fa34fc1e18962807f10946a18031075d000602c8001138200fc5428a79029605144fd8a1707fa11b41e18a7e807f054453c400180b2000401f80a1024305244e340a180d20ac402c89cb027604541ff823f13a6028421889d101d6130421689c70cd205042e089b50ee620644d9825f137d00fe000813f028a27fc00082b1027e051c050814500b20aac01f8aaa814301a42c184d5099e10cc0db8114807f160c2c2829b047e20645308ce304aa06644f38a8f01ba06043b9803f0b8e1c0c2e185ff192208a45d84001847e02841f480010242054450f85bf029a05444ff412182a2279a000c3e9040a028405982b1047e0c0c299800102b204844f58a250b7e2812090c0eb049619ac33485d90b820484099c19f08da04ca000c55d0296012c093817913ce287c5528aa9033e13040008d64860715342a88e4303f6052c18143e9840a028402c854d0aa20ac411f89cb136e27344d98303033e03742df89b5029e274c23681330bbe19c43d5824b8806372a102c0a100b20f0c4d9853313a20fe45ad41fb93e228a42df8a0a82b327bc50485bf144d04c61fc8aa28143097c12c80590a6614ac05081fb02b204c44df41fb8a56097c02c854d0aa20ac418189cb07ae0f3c1e1824a82b3028412c852b07d214cc12f805902b204c61e783c3026105662c189b7138627440fd808701d6101c0a78cb50dca274a098c3e90b06167409881fb07ae258c0ac41fb936e270c4e889b5033e021c0758407030b03fc2d4415980c62a4c5608acb1452021c373840301d6067c10241318296053c1ec40a18a5614cc12f80590b06275c1e183d7079e1674568824b0296258a02cc0b3056201640c2825901420c2c16d813105da0bbc0ac80e30a6614ac0fd861b07d309ec1418a9483f7038c02f8a75142e07ec5418a8b010e067c625860683f7157450b86dd194e27ec51981870271056605082b1061604c417682db030a096402c8a45148209ec30d80e70a9d04c605082b103f605240988a13029e27dc07f8a490356) (q (ReplayFast.packedGroup 6 0xec03889ef162a11d45c082d6842b021c13f841100ca111c2e986590c9a16cc68686c48413382410c8b1f0396078613f8556836b021c1208c8e83371c641d2413399261d82008c619165a004409987aa80231864596819b1632004459281b5036206e458a8de716620784597846b025e1dd42ef41e18b922802008c619165a111c10485c915aa27b458c81e1163a018c0cd82810022134c58a401183c22c740318619165a111c4f6819b050217342ff82df042a00442d449ed8c322cb422381331652078458e8085015e2c5c0d781b103662c545928b3113d211ac1e08b2e8b931864596844703c22c742e480850006002c58b81af03622c545928d4f0d1127ae2de87758ce231222e4c1e1163a1dd459989ed0eea2ccc30c8b2d088e08240f08b1d0336172411289ea8eeb1864596844702662ca40f08b1d00c6066c14185cd198e19cc1da8b268bf71b74590444781d62c62104c1331652082456a83b7164e04cc5948c550c320162104c2090bf5083e6f78b2a8413078458e8281041e082459289fd088d17ee0998b2901a617ec6858b268bf7078458e8063033600f433987750b66082c2ea864d010a002c58b812d035e2c52099c619165a04cc58a81af162e02140cd81e1163a018c58c80eb036a2c9414084d3836e26c459841338c322cb420181e1163a066c58c80eb026611d459881b903662c9458b8de705020b7c50841338c322cb458c840301d6168456a851f1632186459680eb13e2078458e813309a617ea3f9c1c515a9186630c83d515a9186630c8b25036a06c40dc8b19162a379c59880e3078e0eec5938b29007a353c670461992c6285c58a8b1901c606bc58b8085036e2cc40f08b1d044a078458e828100c6066c29486ed16661fcc30c4a1783c22c7450b822512c5285e0f08b1d03362e94072896293fb325c03c477583c22c74031819b195a021458b81af03621dd20f3c1e704791e3e2d980788eeb0fa459245fb85be2c922e2c0e91631134e0cd81b5036206e458a8de7183e2cc2223c1b50362171458a41e189a6111c56a85d703c1111e3ba84d31632038c02f81b7166206d459284470336034403885bb198e187c2fd821f1856075c58f8b1b16fa04ec5908413080a2ccc2968b2c8bf7175c26944e59bfa2c6a269c5fb09ca134a2fdcb19162a055456a844701c617ec5998a2103ae077c58d8b1f007601c42d985bb0baa187c3c78b2516fa27aa3c7c19b036227f46f3812e8bf72b5450d85fb0eeb00ec3ba8b1a8bf7111c50b80e3033617ec038800b1c0917ee02f84470336038c50b8ccb195a2c5c14281b11649134e1e18157165e2c540f082db1632111c594846d0266177c32c878f1662103c25e85fb09a621b23c7c1e105d20bb422380d1036628940ef878e944b06cc58b8b2514622c7a0f0c44701a2087c61581e107862c7c5948a25162a2c8c0a88b2f08da28bc0dc81b3164a2c5c518c329061e212a517c4471856034410f81e107862ca45128b1516460544597846d16322cc425e886d086a134a512cb1f036a06bc0db8147164a2c5c1948b31165e0c3c234884a888f289458a81c5088d28965128446945b03a44b14a2581a2087416d8b1907ae0f3c1e183d5165e2c9c5948b2d026631341d1444781a22b546fe821d16361b9c58a8b2305da111c58c4a2181a2086250dc411080e2ca41dc8b2c942f0b6c068821c888f034422382db0439283e2998b2c888f2b540718b2501a627643ba8b1b044e2c84591852b1666283c2238b28941f066c1428411141e11d459881b3162e379c508c0850b51283e65a8a07810e08a23bac0d11bf91d7656a8b2506ca09dc0718e2516361dd411f82410eba2c7a3b8c771163528166158087163d280e2968b209403139456a49fd8062273c594847513f7164c59849f5836a04f24f9c277050a2c8459980f90836347a4f8c24b0ce2177a4f7c2891c0608743738b1a808f011c1bd80eb0806019433586710ca60e8c6b38b1508d22cc470481b7163e021c0e7827f0b4a174c07e82f9027927b613a89eb8a562c824f4c1ab00c20b7c4f385cd198a17fc008821493cf002c0068b4e93bf0a541028b1c93bb09c4144828b163a2c940e882df0ecb0854300876493af0d9432685f10ba2190c16d82f10686356458a830d162e16a408a80fd10b50be60cf81a1162a0be459242a384e6090415149c3897207224ddc0f9165a1edc06c80f515aa03e45968b1913862c7406089bb1652275c10c49bb963203d456a819f010e017c07c8b2d01b2168423a87cd166216cc663864d027609fc4dd8b2493af00c406183ae93a3315459449c3810e067c13d822319322e942028407164a2cc44ddc5931665188e23a86229367068c58c49b1880a30fa4bec3bb1659258e2998b2092ab024459583d50dca2cb2473c06701ea035a468c30d10b705e40b84859834209dc326413b810e09f42e640b7816e04ec3fac149164502de0a380b6874309d413d8b211a4e2c7a05bc7b7165a02dc59283bd165210441d0829916651ede20187ab88021dce594872998aa2caa09dc3ff13b2057417a82eb05de2c9405b8b2d08063ad459440b7963204ec0348b2f016e02ec06080f901ee2c8456a815d06ca0bc41848b1d044a217c42c8485085e216a05bc13b00d20b6c0e28ad502ba0bc458e80b70e130eec59440b78156) (ReplayFast.packedGroup 6 0x35b407c8b251a3e0b7c58e422f81562c5405780fd07fe108c20e841716622cac59681ad0112111c6598417165a111c0558b1500c20ffc2118b31035a02bc20e8b2b011219342d9846b165e0ecc1e08b270ce62b520fec071000e08420b5c19f16310436300876081730b6c10d40ab815602e4599828d16420a5c58e810d05322c942e280af1646051456a80790b6e2c62086c2250fe5042e2238a0e817305ac055810d16420a2458e806302162c5c05c8085015e0c642e581c515aa038c58c416b82162c5c055810d16420a2c5928287163e0c3c1448b1d03a20354057802f0bfa08cc27f822e821b043458e802d0bb50436086822507522b54087c3c31651043618c80630b8a02e4055810b162e0214057802f0ba2187c649810d164a1bb458c410d81aa0a4458f81d10efe043205cc10b060502ae01780b9015604361d78b288157043459980ab0052008c00880b901ae03641388b1d02162c5c05784f7082208c435b40ab8052008c00880b901ae03640558b2504e22c74031810b162e0214057810f16520ed41dd83c3164e2cb456a803d1632067426987ab0b662cc432685930c0d043e0148023002202e406b8271163a042c58b80af005e043459984f707522c8447380f915aa2c64596819d0b5608ba086c0ab164a2764086810f005e00b42c884e30ab505a61778b22817302ac5928271163a018c0858b17010a043405780fd13b6030c1ff81fd02d22c7c16e834916520e84599842708422cc459581a9092e0dfc05c85cd0ba632ac329865f0ece05ac1b483e3062213d427c82e087430ea45908b231ae60db462982b686930b741388b1d03fa05a458f81d107fe02ac592806302162c5c04280af01fa108c20e842516622cac59981a9092e13fc2e985e70cbe0c3437585c315aa08945918d7316410b760fe8169163e042c58b82dd1652108c20e842516622cac599849709fe21da16ec271163a07f40b48b1f03a20ffc031810b162e021405780fd13b60b74599842708422cc459581a9092e0dfc05c85cd0ba632bc65586530cbe13d427c876706d20f8c18882e188de13f461b42dd83a20ffc0858b17015e1dfc27b86050b7e19640d4816b16620dfc165c41f165507f62238b2d145a2c620b4c0ab164a05a459182ef03f505a60b4841f005a048c11e416b87fe0e9a0b4c10b162e021405783ff04e22c7403180b9195605a459985cd0ca603f40168b2b047a0c343b38b3108462ca427b837f074d05a607e802d084e10845988b2b05961d9a055c10b162e043407e802d066e02ac0fe8cab02d6109c2108169166108e6204822f87d62caa0b5c02f096205ac0d3cc43165505ae01780ab096206fc0858b17010a02bc0d38271163a018c086810f0742174430881fd0c8232ac19b80fd005a276411c8b1f0b1e07441878349045e156c305816b05c20b7426b8511093112c60858b17005e04340fe8cab066e03f40168b3107d605a65958767061e05a21d0c3a11662103c4e78b288743273c5948c4308122caa0fec0ab037e042c58b81a704e22c740318085015e02e43db80ab02162c5c0d38085015e09c458e8063037e02e4014802300220ffc06b81fd166218745968d3501ee2c645908d5115a907f6202840f12fa2ca20dfc0230052004406c844701ae106c59640ab82162c5c0d38337021a03f40118029005a004459981fd01b2111c06b8b2d082e106420a8b2916622cac24b80ab0cba1ba40b4c239163d02ae2238b2d08322cc420a8b2b092e02ac655869502d212c40df8b1883fb2ccc1388b1d03fa0ca627b8b2918aa0eec59583b51bda2cb20fec10b162e069c19b8271163a018c08680af005a08e458f81d1061e0ca41178233164608fc27f814516562b541d085bf044607f458d43a1805e0ffc1f54329810a02bc2fe85cb063310442068772847308f43c1823884e3175c13842cb861a08f2138c02d043d02be0578271039b00b410c40b18f06318419440af84e2008c014802d00222c7413a827b16422c7c0578d21047102be58e827b163e09c4016823d05062ccc2108b2b084a2ca41bf84271662008c1d08b2d04f62c7c13a8b2105022c9405880af01fa00bc00e8029061a0b2c18e8319162e1d9c2f283ed164e316458d81cd0b4a00ec1e78ad487430a0c599801108360e823d5c05f080a111c2e68cc70ce51d9662a876516551dd60d189b08ecb0ed46f740bb850611d427b876480df2c640cf82db01b202ec5908297002201bc07d8b2305da2c944f98365068e18fc66387719bfa1dc238cc19f01fa00146f3885b1aa918660d58061088e186438c85b3198e1754096800b050a2ccc01f8b29080608a609d82288e33111c03946198076380c58d4285880e0a142e642f7964a068458c404796520bdc27b8b1d07ae380c5978b1b008e312217bcb2906f6100c1d386530cd6312202dcb2716520dec20180650122111c008841f0a562ccc58c805b00ce03d44738d1f1a460a2c58e8b1f164a13dc0d08af30275016e048841f0a562ccc5948b270022276456a861909ee2c7470182891a3e2c6c02d8e091c3a086458f802d13763a5417b8b148c33100c2238b6c8b93315402c4557851a333a269c0e300e501de3028ca50cb216cc1d3800900ed08564d984470822019413f8087017219342e98c4b0b66196410a84f7163a380c70e8b1b05b6))))) (q (q (q (ReplayFast.packedGroup 6 0x11e4aa805b008e2cca02dc3d5165a004409a86e51655011e1e78b2707aa2cb458c83c3008e1b94598805b165504d6210828d11cd04ce0cf846d0335044e5948b1d04ea019422383ff005200441028b330842109c5958b3101120dfc4d985d10c9a173464985b30ca60e94311846905b62cbc0fe8a0081572ccc2138b3100ca111c1ff81d703be2c6c58f8273136606d201ac3af07020e241074033964600cc590828904fa021c17c80e305b601ac00882f102162c545968035196a0b546f3808d1a921b6c76c403581f200441ff80ab1a3d00ce13e822b010e0be407182db00be004414d8033044e2c8c58d89d703ae044c03983ff00d600a401a803d164e222c6858b2b08122ca2089c3650b66044c31e830d0685044e01480110b6616e431e85f71ab2045442d8b1680670be416d8b210b8a00a400885c7164a0d94099811316460bc417982e9162a00cc38c8e0482672c9458f808d162e24ec187872282270be416d85c500520c3416383430c7e190c6638cb900660bec58a41119c3a03e4596810d9646042e16d82f105da2c5430c8b2481fb08942e28cc700f102e658a81ab07d102be14b8748814f03e42ab406f96322b5403780a7140501be055801100de0a3469a40ab81222cac054c4090e11029e03580a9163901be58c8ad51642029c1ff801101ae02a458e859300de2b54053875c81531b2c17040a7852e0a6458e86cb164900a6017822f165200a41ff823880532c64054802916660c640538b31021604340558b15015e03f40cf8cb28053029c59880a90216043405c8b17045e2ca40558b15015e03f40118029002204445908d49165a2c640cf85a115aa239c20f8b2b011232ca088c22f1652044458e84f7014e2cc4054810b021a02ac58a80af075205ac11940a9821a044458e822f165202ac58a80af0152044c59984f713d22c94145829116422c7c1d489df0b5a2cb430286591bee056459583e5164d02a606a810d02222c740538b31045e2ca40558b1501fa02a422385c5165a2c84118828d050e04d45998b1f0bba13dc0994113821a044458e80ab162a02bc07e829905262c9458f81ab05be34ba086c0a7166208bc59480ab162a00442368b2f021a111c0858b2d01aa34e2086c0ab162a05ac08680ab162a044458e8113034e2c941178b2908da2cbc0538b3100c202bc2e685d3198e19140df85930a422cca0dfc20b00f228020d3c0ab162a044458e82df022702ac58a80af01fa04342d44111814e2cc40e6828f163e021c0578289164217140558b1500c20a5459281ab0c9a17c406a801116320d940d589c3096d04360538b31005e02240d3410b804600a400880d9088e035c20c8b2c814f029c58e810b052a0732085c0a7163a00b41818b25021a08bc59480fd01562c5408582d70bb2029c58e81ad01722c5c0888061005a04ec58f828f043e15b4180410d845e2ca407e80ab162a042c16b85d9014e2c740d68061045202e458b811313b21714590828903c5042e0538b1d05b600b410d40a786222c841178b29037e2ccc27b810d01562c540d6847501722c5c05780110216021c05389e7163e27a416d8b2516460db418e8360821b08bc59480ab162a03f4143828b163e2c9416f810d05ad042e1888b2102160b720dfc311164202ac58a81ad045e2ca423a80af01fa0a340df8cb3063300bc04485e916550c460558b15035a08bc5948475015e03f42e28b1906322ccc659802d010e2c7c18889b8863317140558b15035a08bc5948475015e13dc1d48232862302e458b822f165202ac58a80fd061a0c7459282df05ae183c1a142dd81562c5405781ad045e2ca423a80fd196508ce6cf86a1075502e61178b2901562c54057808505ba2c842e280b91662103c2b940bb8a522cb205cc0bb16660b8416e8b2101722c740558b1505be08ca16ec0bb166602e458e80ab162a0694042822f165202bc07e80230052004414681bf05ba035c07c8b2d080615cc2d48b3105be0b862c98b2485bb02ec59980ab162a0694042822f1652018405783ff0842109c2e98b2b166219641bf8475074908ce11985c501722c7416e822f165202ac58a8023005200441ff840301ae2cb407b8ad50d962c62119c5c501762ccc05c8b1d01562c541178b29005e035414c8b2505be08e416e40bb81722c740558b15034a08bc59480af09ee104418880bb164217141bc82e115aa0b7c1198b2481770c4406a822f165202e458e84f701562c54008828705162c7c59281d113ba0b7c05d846d05c22cc459784471a722cb2188c22f165202e458e84f701562c5407e80230052004418c834901b2111c2e2831101ae2cb459082df083210545928b2316622cac1b68d050dc50d260558b1501722c741178b2908220694057808500c2174434b8d1685c308bc1708b28863308bc594841101722c7427b80ab162a069404280af01fa0b6c2d48311845e2ca40558b1501fa008c014801101b2111c06b8b2d083210545988d97165502e601680b9060717146cc8b2081730c0c01680b905b90c0e1178b2901562c540118029005a00441ff8411081e100c5998b31165a0a5c69a821f01ae03dc0378ad485c3104416ec0ab162a02140d280fd015e16a2138c417165908ce145829116422c7c2e282250b7d08c60558b15004600a40088230845f00bc11783ae8463) (q (ReplayFast.packedGroup 6 0x2c5458c819f010e02142cf800a805300cc06c804700e62b52006c035162a00cc06c804715aa017c59281ab001a2c840148b1d05be186c03a8b1a80530034008cb21008e2b540888032801b00440238ad5001a089c11280ab1636075c58e400d806603640238ad5006a2c5459281ab001a2e9458e400d8022011c56a800d00762c6c0eb80330182087a006c035162a2c940d5804715aa017c01980d9195a00445928035162a00cc06080870006003458f80291636076405580910b6632940578e25163902be16f8210815700cc060804715aa089410f8b1c812300cc06c804700e22b52014c011006a2c54592804715aa089c0148b1d05be1c72014ca0500232c940488b1d140e0b6c01a8b15035600cc06c804715aa017c32685cd0be217640558035162a06ac01980d9008e2b5402f802900222cb407c8b191642329c1b2876f162e234408a40ab808e00cc21480fb008e043456a409185b600d458a8b25035600cc06c804715aa017c5d2861b044a2c6c5908075801619342d485b3000a01ca005c033006a2c5406c804715aa021c0058b1f025a360c6258b270b7219ca01ac029002204f41c28075006a2ca40198047012202ec07d409180ea2c8413a804715aa089401a8b290052004409e80b70066036410940758052004409e807502d22c9203ac035165200a4008813d016e0b6c03a8b1d012213dc36e4091806603640238ad50502186c58d8b190342017c5b68b271b0604ec58f4075805200442eb813c806b1fd40238029002204f401980c313b2057417a82eb1d6900ce03a8b29006600d421189b3166100d60998b2d00ea00d45944033812201d459480af00662c7413a804715aa08942e280ab164e00f423880890e5102ae04880af00662c7413a804715aa171402f80ab0b9a01d459480891656107468540ab808e2b54057803301fa2c72048c09102662cb2048c113166202bc0198b1d04ea17140238ad5044a02ac05c8b2500ea2ca4036840708022ccc5958091188104ce03a8708822702bc0198b1d04ea17140238ad5044a02ac05c8b2500ea2ca40368011080a104c2058b2d16662cac14c8cb6815700a4008811280eb02ac05a8074822702dc09e40ab80662c740558b2d0176011c56a80af044a09d42e28212817713dc2948b3280eb02bc0198b1d04ea011c56a82250b8a017c05d8b3309ee10443e08074817702ec055c39f015e00cc58e8275008e2b5411285c5002212bc0898403166602ac58f808f0526035c0348b1502d61bbc08540ab80662c740238ad5015e08942578b33073e044c0558b25053204cc0b58b151afa023458b81a913f504ce0198b1d010e100c0238ad5015e09d411285c50217017c08540ab80662c740e880870806011c56a80af04ea08942e2805f0156042e326878e8157011c56a80af00662c7413a82250b8a1c0c0d581648067011c56a80af0b8a02ac1478b1f052a2c940858b1b00663842085c03b044e01c42dd861f054500ce0198b18815701ac057804715aa00440558b2d196e2cac085822709c9042e0558b2d00d600440998b3108320dac06b8b1f0a52042a099c0ab165a02bc2948b33136609e42e2804715aa017c35785b30ee102ae3b28b29015e0a6c0238ad5002237f458d803b044e17e42dd861f0c8e08640558748815f2c8405789630269042e59984ff0e7102be299810b1652011c56a8011165a056459580af163e023c68f8b1d0a562ccc6f78283034e360c1118b1a815f2ca4099804715aa2cb40ac8b2b1a26195c64981b5015e2c7413d876102c616ac0b2c2db03f62c52057c1b504562ca4099804715aa2cb40ac8b2b1a26194432d810b002201ac14486bd015e347c3a88b33011a09fc27f86e9162e16ac0b28790836b05645958b29165a042c00881b5163a0a243a441b58266011c56a8d130ca217f40e8827b0b5614ac59982f703c20a2c67b41638806011c56a844700be2c8c1b68b2505ee0b7c09dc13b0bfe1d820acc10b0022024468f8b1d165a2ca40238ad50a562ccc14181a704462c6c0ac82b117ea319a0acc52b16662cb40238ad50506069c1118b1b02b22c7c10a8b310806111c099869b16da2c9a0acc2871685042e594813302b2161c2c5810b0a5614cc5998b2d02c62e4458e4163847e0ffc0238ad50506069c1118b1b04aa2c7c10a81d102c5069e0238ad5088e2862085c1330a562ccc0238ad50a662cb422388a307fe017c0d38b1d1c062c6c591836d16322c9408581a118562c7c3e68cc70275069e0238ad507fe0a0c591836d16322c940d085ab1656107c5988c491a2a19ba0accb2913b2069c451853102b1069e298823f02660ffc0238ad513b214ac2998b33165a163412b825d163e2c6c0e7821502c7147459884ff059505666bd8b22826714ac599813306522c7209ac3b50b922c9a099ca0f1c122c7c008852b166609fc04382890e9204cc594804715aa380c58d803b0432072c1ff805f0052111c10a8b31083e14c4595837f09fe04d4451823f1722082419683350c1a184c2fe81710b4a197c2e58b1702c61ba209ac04715aa380c58d803b051208640e58e1d1c12017c4ec8751056204d43738b15164636440f18ddb162d04d6654883c82671d94138410f84f21732023c10f008e2c8433481c5162a0f545968b19088e147c02dc403033e11b4099800f1705) (ReplayFast.packedGroup 6 0x27244da89c1136e27340d5828105be03fc20186f10b5108de2c481fb06e60e141a6838e813f027c11b8ad715b61bda1c7c0cb004605c428580bd00ce006456c838e86df07ec0358067137a0dbc055439f858601a4033802300322e7a1a4c2c306910de64708b36868f0b0c01180190692049c035806900ce054c1c3834707a22bfa1a3c3d103f60d8c034806715ce2ba457c819f01fe0884583836d16160a0416f86890c1e0d1a1a4c06900ce008c00c8348867f10ac64e42c385860cfc3c9857b0fc607d42898e22867f07ec1a1811b178235d2161c343070e0b0c3d1833f029e0e040fd833317ee066219fc1fb06660cfc1bc858c867f01ac0338019004a080c4e98a85044629ba161c1fb066601ac0338019004a0b0c2c6820314c2271c1118a78858707ec1998eec840f0b0c103833f05c50e160358067070a0e7c571822115c90e7e111822717190e3e3898afd0e190e1e00c802504050e16035806717122b841128b8a81470e44051438183f600940648d570ced0de6297838e850f100c1d2420d832637ec0c741fb86f208342488b3b03f60e0414387b2870308342488b3b03f60e043f187b90f521e4c26c843f0ace15ec57582bd04d10e06106849116760e043d887a50f0e10fc15e8b450fb90e06106849116761c3c0fdc73b0e621cd4393872b0e423b342b084d9087e15ec0fd4379841a01a403383790e761cd476686cf190a2cec3908c8919a50de61c087b106f21ecc1c0c2870ace08341a18b3b0e5e01a403383790fc61e1c2428c89167d0de61068b3b09b207d41bc851309d90de635686a90c561b545758ecd0f250a1e10687d90fd2158c2b88b3b0d9e0a1c3c64343860a0d0a1b8c33504cd0dae2bc86c683a312140e8436989b202421b0cc9703490d2609381548687124c21a838e83c3144c0f0420d86160442094c51316a10446106834302520d24397879f02221b3c64285630f4601a40338153022e2cfc31c877b16761d6a1a4c06900ce0ca21a1c20d00d2019c3d483298922056a094c49302510836034806716e60832192c3030fad0c860d181c6841b04a423f8e4f0f72124c3978dd5041a19f43c9862b167618e43bb4319891e373a188c72b169a1c9a187c4350a690c36035806711250c162508b488607158c2b2875e860315842b2884483cf0a440f342fd894a119a17dc74103ef37340fb417f85f605fc0be8b8485f700240bd8b56833716141bb400f9706003c0cd42f9865a0c8217bc48d0942119a07ec6f901fa2ce41fc8bb285eb120c243886c85e7101c21642eb8b12142c1ab893111b6165a174c05104050b864a3859a85bb023c71742d783de215216ac08704e61732165c34d00190a8e31c8c7304ed0a562cc869d095224f2147c1c30ead055e185815684cb022c132428783ea33ba13fc513025900be0178021024d09f60b08ef519a5060e0c185ed0bd631a43458cdc82c704742f7816284f715ec19c838684ef0ce43a6421b857a07d410d42719012047448541e78aaa15442ac81e6840b0674102425d8a263b7a080c19d0201095e01e80b680b703ac02d424b81d6092a11cc33311c908ce2018d668463096c63c419181b61da2064c2b10321031606280c8842711a422241af8a32084a0bbc1af02ed08be0798d9c845315ec24a421b8a1a209210cc51318890856251846084270cc441a421186560c92107c1ff04060764531420980aa31f2102c0dd160506960d287ba83fb090c3df41fb857a2f0a0f8c1b11bd1078e14a821c82d71364241816a83c30e642438b0083bf146458641d38ad20bf20e8cc5d17d905ae0b58c5a839f01fc04d80fa839b0ccc66b41cb83e23ba467341c5891e074a0dfc1610c2906d625184d483530cdc74e41a78b3614b41b9416b9ce213aa0b4c4a111ad05962ae8dd082c704740c14159812e30cc129413b852a087a09ac3e10a92140a099c4d91d5904b60fa8112822b15ec16186c282271b242bf86a90c562dd42764111890a2fb2087c1ff0406146467a410d88061682085c19f038d03f637c8bae8177103c25e8469074a1a1424440b987da0fcc18240b7868a332426940af8d8e14fc27540ad8732397a048c1f501220b62055c0ab015a2bc41118bd8815b089c1108aee81572f54576822517a102a62b1856112ed02463c284ee80eb0cac1b8406f83663b2a023c333065605c201ac9451046035a019c4831d2d00a608484e0802303a4087400d86660dca005c0eb1afd0026004800b163a09d414185fa801700240058b2504ee0042004c009008e00a401980fb01522cac00689d0805300240068b290066030c07c8b2d08021b4c595400d806a2c5402384030822103c5968b3300de2cc2004c00d00122c74005c5c70066030410e4009801200cc06c8029164201d41b189af001200cc06c804715aa01c40488003001501d6004800d006a2c5403a816b0015024601a816b1629002e004800b006501d601a8b15006603640238ad5010e02140568b1f162e342430140298012003401a8b15006603640238ad51632067c3018b2305b60db40148087010a153a014c035162a00cc58c819f00170364023810b15a900260068035162a00cc06c804715aa017c112822316422c6c59180f906da2cb458c819f001619342e685b30ca619cc0148b27001200142d4820b0d8a0ed4594400b806a))) (q (ReplayFast.packedGroup 6 0x9b21a1c5191669073e1a481ce867b2bd408f8b0f0199079e2aa89b903ce165a172c30b068504ae19e812b05c9119e1f083fa86871284247834308cd014e19780528327128c24981571bbe064c0c784cf09aa06dc6fd801d0279011e1cc804688f721fc42e88c488f3144c4b5447192d6219c237c1f51d89113e70e844f0a6901b6036882686ab2644055899681630d5405840ab890e02aa18dc3310c490bce07682f283fb036c0fe410d81c604320f3c31b03cd06fe2bd81be88c315dc3f340ad8a2602b209ac50f0269117607488588017068c005406d80da205222ac51902c911160ad844513e9114e20c841b0b29111e7598826888b0574083815a886f15942b088fc8863121c2d3442f8a1e2682215c57b0aee214a210cec31cf1107625a859a847b164c11e43f38ac20fca20bc8a7114a14444b5441582be22321f9c5630aca23aa1f5c2b105950e3e1c7826687d307bc22443e38a82114a05cc2bf023a02e431443b386ba15b42508247091e00d21d5c57b0aee226a1d4c9cf1ac616521d0c0f11ae10146028805503310e7e0db830686bb0d74292876a86871d2c0ae42f585ea0d0a1c7cd0304d5091e2b6835f048d0e1e250855d024a123c02982fd09aa0cbc63f870b03310e1628d876a87030d7c1a443799c1237f4133436f8b0e1672189c57b06250d2e0b0888c869310c421c80cc839f033408f81ce868f34f417f434390c2121443142e984ce0ba4135432b803a027445043299d7e1a7a192c711084e387a0acc51702b1032e24982c30196135203ac34b00e90c7e1a78cd6862715dc49043118a2615fa186c50d0d0502c616381b7036602c418343039cd20c1a17dc34d065615b43888e1f063e1d42175c4a1091e25742a982ce85bb077c00b42cf8586139c01a42c3896a133a157c6a30d62200a152c56d05d509762528198849b0934128c25107e20fb45b2425198460fe45b3424d96d2309c1fa8c24848f12d42cc4215896612d4106c35102e107161ca82fc80a7129410a81c5024a123c17e84d5099e014c6ed820c847b12d41b981b5856a06d211bc52d0b3506d606781cd0499035e6e981b5096a035a114c56319bd029607880a48033006416e4209803208220f8c01903e100d600c8034814f00640534131803204c2110c019133d081e00c82ae83f700644a041cd803225320bdc01904a105c600c85ae82ab0064332411f8032348208dc019086d045600c8c40822300646b640d7803234d2067c01918cd033600c80d68197006421740b98cf62d32055c39903c214e429d82470f5d01b612e8c8280d707d426c806985763b4c7324067869e073202ec23d13720a442cb404787c20bea012c33106ed008e7568e711d2d0066023801903f601a4033802306861cbc3958563090a15bc3678675004a01740a9836d023614ac2cb405d822e04946ea8726804b008c1a1872f00321cac24285630ade1b3c64281fb004a045c31c88f30e35009601183430e5e006439584850ac615bc3678675004a1bd41884047808e0f4400c81fb00d2019c0ad81550e760c2408b871b179a159438d40478032008c0fd804706621cc439a85190b623b3428d86cf131e1cda023c717160a1cc2013c51306d50096248874e80471cec00cc3430236011c00c80cf019601b403384910e9e12dc22e80aa80330d0c397806900ce00643d487c700461884314868b0cf61a74012811702aa11fc3dc8d5f09563762012c7a90882394422a402383f600641a1811b019e032c0118cd3004a1e4a011c019022207ec18487770f521cb401186990d0218bc15d87330f8e1104379834302361cbc1b180cf019601a4033805d022e047c0aa847f0f7212dc2b584ab098a16646ba847b08f2130c075836d0f2604ac3cb8403040e0a94584402380321f1c2bc87a906861cbc03480670cea1a34011811702aa11fc3dc8d5f185212ac05c40238cea0d0c3978dd50f7100661a180470b0604440fd830900460062012c4b71ae9008e08d81fb004e008c01284a90f4616646ba844b06060cdc167856f0ab61b3c26b80cd0af201ac15e8228819b1d8c3d087ad0f0210fc08a401983f60d0c08883090e5e006401280cd0ec61e842b284870ade1b3c642885d0e8e080c1c040cd83f6011c1a184a702220c2408d85830b16161c06780cb004e008c0128579096e112c1bc83030b3235d42b7833706da0b3c367830d0ab618dc0a784d711422fdc03582bd062624a4700406b8ef61d54349877c808f01a4033804700d60ca205ec485151101ae0238343004e0094248874f09c607ec08d83090922157406780cb00da019c011802500d60b3c2ad8459096e02ae74283d880d70cac2938742808f0d0c39782c3008e0e7c1a4814f03f6046c1c3806b06120de405580bd0f723ac43cf40bd817a1ea43bb811d1ca902f6758875b089207d43d240ab83f60d8c38987010e0a158c2ba843f064a1b3c36686750cfe375423d80390f2d01ae0fd8363019601ac0338023095235d42cc817106da0e140558039097e068c1e886bf16c605ec1118bc6808f0e1c1a18349058607ec1cf8309029e046c1b7834701d6011c2c08589046e0db46c48596808f01ac033838f070a011c2c689bf138a027e11089c0808f07ec06680cb017a019c0118019004a0cc4023832b013d0e3e0fd806d00d601a40338d7b06da) (q (ReplayFast.packedGroup 6 0x3a8c0ed428f871a0ea2141c2c918c9099664382d882ff05fc5de817f16962de212ac4ab15bd094e26e8ade847b0cb449c423983ea221210fc971023a20aa10ac11d10d105a65ac8168842310fc2b3834083cf023c13241e5894634ea0b7c16f064d078e218821e83b32bf417a411b83a20822031c11b0552018a0e8c0311cb9046e38f8dd3001a0b2c10a405d823600b40da8e1505620034165835106a601742c882a680bb146415881310726076402e41b583fe00b20d3c1f50ff505ae4a481d48237144c04081e903a9035e12a8cde8103035c040816b0452046a040c0811da1046e0b58081130a15dc36f8cdf0d6214e408d416b805a020406b816b0a1e252c4138985085e15b40e08485051e07420b5c0810a1e035c4c287e1104e36f41d9896a82d30e6422b4155823a0b642748e98810305a40aa80d706ae0b1c289806d072a2bf4067811705ee05ac040878302be069c73e87070835069e0d381af8af215dc4bc41a78a262bf466f86df0a761a2c4388c3110d505ae2898b0515fa0d5c1638e7302d6337c3c1853b0ac602a420a887082d722b445a85630f9505a6289806d073239641ba41558a262bf40598cdf0a76158c438884b0fee0d2c435411b8a7615b405483e11d3630ea06bc02d006501b603685390a6e3862067ce670a6e150c66d40c983ca079a021c225008500d61618034814b03ac3ba409785f63ae2031c71f01ad010e201854a805b00b4033802d0086146415886ff047200341a981cd054d010e0168063002e3afc0218afd0602025a021c0170085025e2158cde80c700b404b871f066608f403140978e3e094c1a9833300c612cc052815480c71c7c19987150876069a016c063092a018c04b802d08fa10ac1808ea4812f1c3c016c063019206bc024809708fa02e44dc8437005a19dc189857119be1b3c2238c8509223a0c4fa8c8881731bfc1538676812f1bfc1988097047a3b5204bc4350b61018e04b80631d7e01d405c842b160a1aac41d40b99d7e2bf2031c063012e020675f8afd160a20dc419883d0aee39f2031c2110102033c1a8811b0422018c0b480970172131c0b5416985760af442040b9905e20cc3f880b91061033e108808102d1018e108809703ea02040318168814b10d41b681b480c7084421a80630b26362a031c43503c60d4c04082b5014a0db40678be917ae2d746008bfd0966018c141808301c21dd45ff42b5886a06d61b7853482d306d4129411b82d21d6425a811a836b149421a82b5036a12d46c542b586e6032e2c580ca84a7166c25984b5019e0e5c1b94097812e094c03a8ebf06260cf475f831319be15fc29e85610c561ccc4614043856a0fdc428804310850ad615a856511221f3c45d88d2856b3afc66f84710961094e75f84371da2337a04bc34f0422025c4288305095d025e75f83050102126425683e9056a07bc3e886270c2e025c21a859d1daa094c2c3858b053608f429a42b5915e02e44524211869a084459e82ad056a3634295859a896315ec44c44af8ff221bc05c8864895b200446e80b911d10fa63ff88131036120c1f44499900e24246de890c838b11fc0e2449793a62a741138a6e888f10bc287844712d501d61848074892b0cc41588ca2890f227c624448198a2006223dc5790aee398473943e387c61b3c2b785371cc50f8e33a83e284e3143c138437599be158c2b0881d08f6255a1a7ce1f069e14ac1ba447d869a19da0d3c433034d11ee08e8e6688f3047477b872c88e315c43678c850e66150c66f441b8aee21da11bc1b512f612d411b43e387c61a7a181c3030f050fde289851710710cfe19f82c0872f16241874355883610642cd433f9d1206c2157c2af17610cf643d8e7d10dd0cee28c833c85cf143c28042e5915222cc24088c0826b0584221813482d7219c43f888310e20e64289816a858339d44b64129873204a2153c35106a60d242d84297852e23bc2b38902852f15a42b5898a843f39b44b241b1931a269c240897282770bd443e8873090221a2004c96911120022095c21f027604aa0bac175036206cc2cc403b807617e212ac5630ac2260a0fbc2c104cd02b62bc857b1231028622080ac80b301640508b9483db173c66041a783f6069a038c27500e103961a8813080e3039411282a719fa01c20e4c2551be5064e0fb8bb08233038c0e44033823200cc0f98119006623b4019811911f223fc6e0847c82570a5c2cb41198a1e15dc36386d107e615c2019c0330d8215942b886cf190a1b4423d8b05117202be75f836a80db15c436786d10d4a02ba021c57b1cfd00ce01986c1008615942b886cf190a18e435286d100da1cb4238406d80da209c40a84510a2602ba021c0430aca15c43678c850c72045c17240438d8200cc0c980430aca15c436b869d0a26209c4d08985038212142628996808715942b886d106d620842b285710d9e321408c8e7f0da20dac31c893500861b3431682bb05ce1b6432586d70d3a1a944bc8e73132e1f0c242812b038231dc49e80af03da132419d84ad072e0cfa0f0c54508ad064e360894b0a26159449f8cde806700cc2b285710d9e32144b78192806715942b886cf0cea11e4360803303c226142438c5b092a0fdc05e8354806725fc01989a0892b15940f089851da239f223cc6c103be25944ac84791cb239f2246c08f0116) (ReplayFast.packedGroup 6 0x40e608810d01f2302c0818ba702b60edc60682a70d21040e608810d182612ec09f800b95f631240d180eb0cd619b40058cc70bee064403c87cd02322d8414e8be91962301207cc10d182630440918c1517b603e45d3813f15f6046c12b40f981d603e45e481030236339207cc065030e03e2091cbdb072a04340918ba7027e313c1ec41239822048c0324143800635c2091c19f1822043460984c1008205e439f85f50be6194c2ec85e307460fe46068b610846061c5e48103194e059c25b81b9181236c419c892c821b04341df8c0c823705e4032410d8796050c5d38bdb1822053457d840301d6000c53d8c0b007a2d1c1bd8b6d0b6616d466385d507f22d840868bc9030e35c2086c10d08e611dc0cf805f01d602140818ca70b460b1426f86c309f618bc14282e281e303ac25f82a70be2042a032c00300c9034e6b88b608083034c60980411822048c605811b181a0f640be80f082370fb406f40f181a6048c6058c130082304422680f1181a0f0c57d811b168d03c60918c0b01a6304c0208c11089a08cc07886548247034c609804118221134001845907360f3c1da8afb181a048c5b0892b1ae1048e0918469182a0fc46218c0e8247064408dc5b901e31a1c24484c117b5034e22d8c0b00823044001812500cb35c407c4041878e302c68c8c0f000604946b883f516c100ee5b78190805308fc1218249180608045f440119c2a046a001c0651826048c57d814716c22f6c0208c11098203c4602805f01b202fc0088c0d080600ec60b827905e62e8c3338003007219345c7819d00522f2201dc041182200446068403028e2d840328c1302462bec5ed80f1180a00ec0ac84d30006034c2c98c0881a7017c22e80d282b301046088011181a100c0328c1302462bec5ed85bd0ce238fa008c011076a302a008c14716c20104608803b00220fb460783891ac5051e0ac803a824703bc5b0803b00823044091814682fb11b40bbc13f174d048e077812316c1058e1fc8c0a80cb00ec0328b6102b3010460883f9028f302c037c3f10d36303a032c03b077e00441e58c0a802303bc57d8c0d01b200f403985b30b7a331c338804118222f6c0788c050806019406c83ed085a303c25c806f179202140ce845d002230242c98c16824701041fc8c10807700ec0208c11182a12fc5ed403b8082304401d8b6102b2010460880c307f21de460540a5998e064201dc123181a38cc60a8c0f01122f6c0788c0500ca0104608803b014a300a01dc0f101de010460880c1028e00ec12d8daa80772bec33c803b17d1051e2de86710082304420280d90859048e0918147181e0e240b18b6101e205da0b1cc150246051c607838902c62bec07a8177980a09e42f48c1682c70104608840501b235dc0c84147808230441da822c824701046088c15080a048c5b080ef01e230140a38afb17b6010460880d90017017c3358667198e002c0018072828f01042f08c1082472f6c0418041182230540918147001505661f88c0e828f017c03f8afa8247010460880d90b660fe460583b70ed22bea07cc3f916c103de1f68c0e81e7051c5d34041808214a460b409987ea303a020c0f9180a09e407b8afb00be03cc5b0803701062f6c06c84d30b66010460a841303461932020c0d901f203dc0798b6117b62bec01b84d3008216d42e08c050182048c5e4817d03fa0264601823f1b55048e2da85c10b6603e4602827901ee2bec02f80f316c2020c5ed80d9024611743268c09033e2e9c191817702f207f418e8c02824710442068c0d01bf315460740418b76187c2da85c1198e301413c8afb00be19e45f48847008209245c7817902fa0a845e481bb0212037c71d84131829034e3338e3e80eb01d44a78239124a048c415815903ca25c406989a50382087c0ee816302be08f448182731ca5079611c892502b20cb44cd857903ca0594285898b135a26a41b586df0886136c35886b9054a240a0f2c9a5133615e44d6850f07c21b7c3458e7a82b322144648123105601d44a7829f03de266c2bc81588247034c4d28239124a0b744b8899b088226b461d84ab1315034e4cd85791352144c2bf86c70c561a9c06982b905a6151c27883051be901de2bd857f0c7622c40f48c3d1ac20a6c115807681a70c144b889a9110a034c41581f5023a0b6431386a9176226b2069c0d30a520792069c519061e00041558123124a01d44a787eb072220ac069811f048e12d448185950aa6266c0b082a3022e257410f40d381a612cc17041238a3201d4196816512e20bd406184330a6a0004282899b105611044a284b3135a15b4091821f07c2240c1858479184e2e4c1ca8d7104a10bd63f582f5023e0d6c20e42f58a320c3a03ac239124a0d3433b8074847326a4289823884e715dc4d641e18cf60782052c273014901d646480751206145c4d685770d8e31a442e888483bb143c4d6407580ea249424a88c90a2e15ec0ee8495119201d449282bd05e908e611c88b085eb1ccc44242cb900a0474471425580722e8a03bc51906e100562218254800f104427b80770efe00540038b6b074d0b2641f888103de231a161c57f185a337a15ac065011210242e641c580da071472442a980ba00ca11dc99b11ea082c43c42018552128c11d832f00a20802154c01704750a9e2ea864f08ea103c5c08ce083b7)))) (q (q (ReplayFast.packedGroup 6 0x1214084c08103d204241614111812611ec04081e902160b0a049c47b01263afc11481c5058621bc086c1ef115d024e23f82fd072a11ec19a825d012604343648229038a198c4c2846712e9043608484850217144c21741098a1e041e2898984820715b4196893906ae24c474f81b30902165a080c9790906257a07cc399042103de668806481e723ec15488f681e30cd42c3818881d3136423781f50f1502460fa82d90122078431440e787e60a5a070c3350675037e08e844102c209f40e1813681bb386c0b940db89ba0842069c64911f502ee7008064816f0cdc0e940b58a1e141a051c5771d2102661af811e80df0d5c1638c63185e24e2032c91f123a15842b886cf0d4a01bc032800a80df247c04c891b00de3b3448e40999236247c08b89110a2615e40ea81c500e707a4040406f8d9e2d4c0fa884e80cb04cc48d40579dba1b3a027c9f51d1501161638302808320b4414880516261ff201ec2c914c100ee4da89bf1032274a017c51b055d00a60e087570aea0cdc14a86d68033082c001401383c606c2005c9650aee259c72d8cdf0ac6254a002c31d1021000e5ed80191822002c607822d005e303400c802916c2004c60884bf034600145c78003076e2bec032804e805f00640148b61002630440d1800b181e000c1bf802f18160f2c6098469050e19542fb80650e7d00be0058c0f007a006600981a30016303c0028b8f0032302c022803b005e0f4c1dc8afb181a038c0398cc7056900be609800b181e022400c8c0b0026102c0d1803b005e2bec0028b8f08a20df41de80bb181900ee29985290081006605b80190026068c0028b8f097a00ec027c03909a6332471e4019800a2e3c0bc8181045e2d82009c00b181e004c2048401181a304400c83b11815006660a800b181e004c2008c11081a305c0028b8f00ae2bec01c84d30b7217dc2d98609016a0ffc00183f507be0f745b0810101162f240d98019019a029c601804f180a05e46f08d0317d1015e0058c0f00261024606840100ad01960bc8d9c80af0ef4608402f80be038c646802e8027004c002815d07aa004c6098005171e3044260805704aa2bea02bcc110016303c1e7822c805300145c7818100c9004e1e583d11816004c005c00b00de2d82005cbdb014630440758cc1083e305401481a3097e071c0bc8049001500a604c8c0b00ae17d46638b4715f600a41e08c0c8053026460585f5198e2d1c57d8653182a00a411940a58806338423a85df0cb2359a051c3d100ad02661e5805780ae0f9c60a40579a32304460984bb00ae2f6c0d180eb090e071a02bc06f16c20f6c68c8c1100ae05e4024405795f6039c02b406f800a2e3c5ed81811a32019202bcc13181e00145c78afb0072015c2688c1080af00145c78afb007201cc2d9864f07ca304c605821300ad01966088163013201946098c1117b6130403783b715f502660328c13182230341f88c0f07062f6c1f88c0f01c21304125866d0bee071c0d18c43182901966088163079a304457d83f9181606442de83f10ce2303c032869b182901966248bda80af3154606404f851a0a646028c0901d234c2014c46908ea03cc609401381ee3042002c0290026302c02784350009013e0328c10807b0fb4608402f807a134a009c04f002630441e48afb005208bc5b08099181a015c60981910b6616e42ea85f70d0e00bc2268127020e04245d38bc908da0692017c04f182600a400284b90eda12245d38469020e305471d802e80270264606804f182600a40018403014619ac3338cc71ae22d840c88afb027e2e9c5ed846d033e004a017c02f1791028e04c8c0d009e304c1258bda813302641d88c10813302645b083f101bd026600180291ae1013e2498004805329e4002802916c2000c02780a280770f2457d4029800a05e425c8029181600ec57d8bdb01323044037c0db032201bc2dc8c150bee0c8204cc09917922f6c01d8afb0052302c00280a5016f0f1460940a5811a036c0bc84b9000606442da85b90b8217dc0e3834503423054604841903e2044460181fd180902665ed803b15f6001425c8205014a17d201dcbdb013230440028029181600ec0a68c1302f212e41db8c0d080605dc0cf810b08da004c2f8409980520f246054041982e09e4602403b81ba2f6a017c20517b500a61fc83f5182234646074005805e05e4002803b16c20f542998afb180a00a4370403b805e034c002402f800a010401d802f1d4100ee04c8b61008200ec05b800501322d84069c04f1bca353453c8d5a816f041c09c4099816e0264605403b981e00140018ba707a20eec1ea8c13181a2bec23680f10076034a078c0b7181600f41fa8b61030e2f6c5e4836109a502de1e3800581f2302c0868c1318222f6c00283b7027e30345d3846d0806067c00986670495004e32785d5074a004c09740059822001460a80f9181602dc0a1806f16c102de57d8c1117b603ac0028c1501f2302c0868c1302f201bc5b081871792067439f85f70b721f345f4815b020e001460a8041000629e40c58cbf0d7608c40ff81db1ad60ba2002c10d182630440818179000a2e9c09f8afb17b6121c1a24005820605e4608810d182606b423580f115f6046c2ea812f17b6001405b40f1820605e460880f918160edc60680f117b5040e0818bda8237039c20284bb1a49) (q (ReplayFast.packedGroup 6 0x157409d894303ea10844c3405183fe0b2401e89bf147e053c0a4805080df294c5428ab314de038c140861a807b07fc01e4057861615740ff8a6100a700a41644051942a06f44fc404586ae091c2b6806e805304cc3678c850cea01140148051023a0554067405180a201140298577034e050a029c057008900a602281330d9e014401480a31029011609986cf00a2014c014806d1d6100a6006804500d2002c0a3806d0051014e749882680a301ec02881330dae1a74367868d008a0034081805301020d7c74e84a9016602a426180570d3e0fbc287896b1a02265a040c051066a0d0c0068045020614641ae81330d9e01a404080e10186022c098833705360234054c06502162eda046c1330d9e1b6432580b3011a014c6a580ab028d023634f83670a1e252a02bc05702650206028833506860114081835d00d232840408001023e386c0e881db0116112c10182090655020628c833508ca04c2028c04502661b3c00b832907562c141894045808a01ec09986cf01020d741238069128a128c19a80e107220d0c00080cd00a2026c0874081810200340298ebf0d3e0f8c1cc8ed08103105c34f806b8af2019a022c08103fe01ec1ae806902661b3c0408dfd011a0114035408d82661b3c1ab806b81661a7c04081e902661b3c642815a80d301a42b6807b00d6240404681f5109101ae015854d072215b403d807500c638a40f5806b1da61884396804080d315b403d807500c638a40f582c900d202362b6807b005607ac03581f3120205a45bf82ca80d715b4046807503d6238c4b6806b10d100ae015808d8ada01ee006803280c7136426e89aa805700ac4b68987087e268c4cc84ab133230ec4d5402b80c601ec43488730056021603a84d9004501ee03a851301d101ae035857d01d1018e03a84d9005615b4471802311dd00ae03680130aee04ec05482c080370db4222400d801a0d4c33b81b4801b06d403d842900c6049c092802d03d2003419b834d0036157c03680bd0175006e092807b001a0d34016801b010a161c015400d86aa046c006408586a2114c650839303f500ae092802b0c6600b400d83330f3a0c6c131808501ca0dca03dc07b0ced022e2cc84270b2d01ee092801b00f6030c0e685b0810b097c016402b9c3600b200dc333011a00ac00d808b0222065203dc125040e07ec04d80fb024a0ccc1bb814b00f600b4107819880c70494199871f036a057403187150966081c59e820d06e5018e09281b502ba018c38f84cb010a02d40978453044104be092871f036a018c265815d010a1d4c04e84a30a9a04bc016415d89461c7c1a98237001904960b1812500ba10dc039815c82cb22f407b415d80da15bc3678c8502b90496092808082c711f40da415d99a21124469411b8236081a0adccd104e20b62068c56d01a1039e073810c81331dac04c853481cf01d4069820b11b2070440240bd81ce15c4366862d0d9e3214668815b017a05344258c711199056e467884d18e224520acc56d0051053603a81330d9e3a4c4c4414790ae24bc0fa8e891265036e45980db11950066185801881ab0d742b680cd02620c9445140d186be0e7c74e409581a203541a885250129050e29b85431979020e04181848273020c14241378106323a097c26119d904b61cc80908033006403a411b9c2a2bd205bc3530ced019e0338999133a38a443c80a98a1a04b2033c0a900ba019c04081e9132e3b4408d406780ce017443a88f119b20aec36786cd190a18b439988b707d619dc4ca80b71225049e0168125892a07fa054c125015224542b080b3101e245a054c0a90af6265c2878126815302a45828b77112e07a4040891503be1d141cc8906815315ec28980a919bd04960928ebf02d63b44093c6ab132904960928033065a15b41ab89311c122dfc0224125820600ca060ce09008902d606080c302e1029e053824504922a32053ca5d0486297a044c1f51355021e03a823b01a612ac00cc8ef003221ca042c34d0b36029c59e4083810e02d409b86cf0cc2020c09c87a68107021c289808901061984042839507f50216346808506320492042c0b5010a022421e849f0f85049605a81250faa049c2ba86cf0d1a1ed205ac087024a02d46d4412780da049205ac6b50da204ca043c7c1026e1b3c3598637024a02d41b180330112021c3ef812f09ba0d5c1c28508816b049405a8ecd0f8102d605a81268273022404185131b8502d6367868d0d66049402e8085010e1ef43ef8c310a8a02d2097c3170f11049e09781270f3104be3cd812f0f3104de092813380da15d2097cbb11b9a36a2093c1f50e4904960428089010e1fb428789930f91048e67a826e8223161c101848c821b217c3fe81c110f901be0378596821327fc2c6410783ea043206bc26f009a083a049c11506e501b603683050125014e049806d00a606bc1c3810880a700cc036809301ae08a403680930a1605940298101810238541d940d78af215dc3e283b280db01b42418e5901ae144c11440d780da120c72c896b0a1e08a2036c10100da143c06b8b411d1a033c228886080db26144ac851300da114406741018af215dc08040938126108404981e30a1a0762049c093022e0494091810700e60442083c117020e033a091c093022e143c067411b8a1e0b0a088c56304c9024e23d80930222) (ReplayFast.packedGroup 6 0x7c006807b104e05644a5404382661b440578066803f04cc368801e800b09ac002818e807700ec4d180670086261a01dcb7f1052012c0338045124625b4220811d00d215e44d582e7007a394c01d404b9356012c4918067130e110c250848f0af21f941d982cf05d624042af811700ea1374735404b96fe20a4033898708860d2a022c96d00d2037a021c4ab135634dc4c3403f8af2110c24e856718d900f62cc859700ea12a428d825280770d5c48040018002011201cc00103b500de000828e80670004141401180020042018c001012d00b60008390804f000445f402390e60aa4437401f804e019a00dc515018d003e0008c7e800f00a401983571d3a1dac2b680b10a4612dc5bd83b28003001c00780010b0218c2007c007001e05140a8814b003e0f541e183cf1736008c00d8a2915962aec56780ff0149008e007800702a2052c0a2801f07862e6c1ea8583099e01445af8ba11301007e003800f0b02161401181ff009a080c0a58001024605140778e15020a15342a88115060e007a011c00707ae001c1e18023006200b41fe403180a2008c0cb8117001e001c00085850b0229bc1ea83c3079e2b2c5608abb059209bc13380ef028a0a4c5298a29033e03fc0528acf022a0de4037402d822e003c0038583028a01f42ce89428047003c011801b800e054400d4023801e001c1ea814b007602044fc401f800e01fc007814502a200042c281571156024a00dc14b1415003e0078007079e2a8c1eb8aab07862a941ea8aa900022a5c2c185850aba1604523819b0982002c2288109027e287c09d805b08da0a7449b400f8a5200ea003c54d000e003c2948596801f003c003843508323442003c00f0002160429a85930b06003c00085810a6a109c00385510b0a0dcc2ce84b7036e03444e5830b152e2a840018037148d001e2ae8023086a00042a685850b02001c014812b185601d400f81d704ce33b400d88951152231c46582e505760e642bb80da800f008c21a8439001e00042a685850b0200b4704800704ce031406a81b90b2d00b62948023804600042c2855d0b0214d46a28d43089e3824133801f006200b44df8a6d14be29a45fd8a5d14c2017c20182f105da285453281ab05aa331c1ce8b86805b15740294023877600041da83bf0b0214d42ae89cf007e31540e8802d004613cc09d402395762b2c1f68ac6801f15347428023001e00e401e8a27145628a41e58a23168e16f43388c49142500f601c803d079605245518aad1552291c4f58b46807b000401c8a1d001e2b2c5558acf080a05047228a0b085a341c40540398046003c4db812113a5008e00085810a6a146c01c81e9004601444c3898d111e064a011c0010b0214d401c81d1139e07fc11f8d45001e157401e8acd13aa2a7c5618a87044a010c02884f50096008c434403d80c206b423a8001157e2a644e68a7f007a101413a8225026d00e600780010b0214d42c2855d0072015c0168e09007e099c0298a7108ea29a202bc55d00960144042886880a31574014404b8aba00a444040398aba00e4014887280730004030800f0b0214d42c2802d1c1200fc13380390796041c4df8a6d14e2297c52e8a6914ce28740d6840505aa194c11940398002125a007c0010b0214d42c1855d08fe133401c813b010201445308a7114be00b40d6846b089e3824176803f009629b420280ed001e29a2028c47f007215742c184cd000204ec02b85810a6a07444e783d916220e540a683fd06d100f600080508073000401e803900a3287407689c4807b160c23f84cd0002160429a8a27159a00f450483fd08d22afc21283af10320744536403d82822aa201cc58308fe133401c89d5007a19b42fb80508073017401c84bb007a19ac3368cc70bee2d1c3e6880b00e201e44fb8141142501e60d1811880e315745518b7114c100e6515858308fe133403c8aad00022a7c2c0814106122834227803900e22a1a03cc47f0aba3914496405d80020d8c02e8a9f14562ab418582ef14ae0d9455a405d8b0611fc26684bb007a19ac3368cc70bee01442ae800b00f21f345a3880b05b2024431589a312c21bea028c55d0976002c4db89c7028226f44da81a3023a1cfa01ec4bb080a10b201dc5831a7500de3658a1e805b00b401b89bf044a296a01bc227013d00b600089c514be088c53b4007800216142c081d7000d006e00080a713ca278412089e2800f0ba40ff4001800200dc2c2831e8003000401d821c800300dc01e85830b3a006c1df800103fe14ac01689c700062a945578a610446001a016c037007a160c2ce801b000207fc1b68149005a07fc164805114b6299416f8a14803700040ff852b0a9a020c00d8596807b00dc2c183d507ae34ec000803d006e14ac2a6836d0b2d00f62ae803d15560174210408386122aac0408a6080df28a45298acb150a2acc5608a0b05be03ac14084030105015e21082c080770ab401bc55d006e0a2429980010a5607fc02b82b719e6036407a8053147e29844df8a6d13c229cc17882ed00be064450a8a65198e067c09c40378aba00ec299802900de00042958057056e33cc1648a7305b603d451f89bf14da27842038051006e29bc2608ba280df00040ff403b8b0615342a8855d051600040ff805705b60bfc4068347060e16740a0803b00de0204036833e8103))) (q (ReplayFast.packedGroup 5 0x2a002c00504b20a6c0008577063a0cb419b80230076004c0178195031e129408b8c3d005a04b40a3402f8026008c01d8005039200042bb8235004e0cdc1ab830b042e0104001807b00de2f5c75781f5005900360a38eaf0019009626d850d0aee33ea002c235065a1464012802f04b6080c02a8004805f0094013832d0a3209bc04d835b009500967048291011e08ac013832d00461464007835b069214d401781cd03d20094000803b0a1a15dc19b835706160104001867900de3abc01640278a320cb4033802700761154000857900a2001c0fa801b00ea0282028c0130225011610d8044805f000428c803b005e14d2025c7db0a320d640ef802b0261008e0118000804b03bc06b402381720ac4012867705320cc401d851b0a320c3431386ff0612012c05f80c3039e2cf40208023057e1cb401a404b8cee1bfc29181fa8047014418280670af200ec26d80230096014c07984430ad60aec134846e804700ec028830500ce136c1f086ff0562146405b8095069214d428d8015032607d401140518076144c24a80510076006c074806c800f001c40f403b800e00ea01ec0070079018e003806280f7001c0734079800e0b5a00cc007003101d6003821480e7001c0434071800e0432037c00701a50106003804080db001c03a4061800e0b2202fc00703d50176003848a80b7001c4ad4057800e243a029c0071301014600388e28097001c43e4045800e1cf2021c007113900d600388d48067001c3ca4031800e2152016c00710bd00a600388488037001c434400d800e205a000c007110e022401d80130002249c66886270d523a9c03a4001800e00044a8800d069a01d433b80e900622412009c00705cd0006003800d105a00044d381c10026006c03a801f119600ec0e58886803f15b41ab8e9d01620b1c3c18e39006605ca000c01300360d5c163856d001a000406082f88003001c009801b0ada139c00687ef0196000200dc007120a0aec4c6856b000e26340338e29088600ec17386fd00e9004e0038067131a110c1738007001a20b4033892702c20af405686df037e18d42548277062a06a4482400d800e00340568927057a007c01d801b119601d40ef806312e6263400980f8803f001c0068927005a232c01d81f919a218ac0568310801b0034251800f000e019c006898d0886232c2518e290fde00ec0b6847f00ea018c12789050ada0d7401a400d800e019c71482dd00760b9c4b983990882004c6e34007805204cc3678c85003e001c0ef800d002e0592006c029070e001e03d802902020034003801f02661b3c642807301ed007e014804300da04cc36781df1d26) (q (ReplayFast.packedGroup 4 0x1e0068067000200ec2868577092a002400383d908fe124402f803d1d760cdc0054007803e01b401d8001001a14647448007004a07a40338063075200dc1df802107160eb4064809903ee146c2c58015026a011c22f805a801307b400f800102ea019c1e1804900763a241eb800707c209340a2814b01fa00240bf805911be1f4c1cc805d16a90056032801500ad00960198001008a00ea00ec51b00da0004031801308c100460308e88801f00ec289800f00c207d4011800d006200a4016827b067201dc038400f8076144c0368c7b00760044237800e802300ec289806d09b213b43548e2b0061003e6688034801b019c00083e1060a017c034800f0b2a12a424d868f0d4e00ec52a800d1761003e0338001060a01a402f803d0b263b52006c1f5003500160118519065a0014007800106b60d5c0ef800d04ce09b40fb804907420074027400d83be00ec0f4800d0ab215541668025072a12440088462801b0cb4006400f865a1464002802f04ce0acc136848d004e008c007835b06ae00ac0e6830b023e16541f38423094e012c078809d031a04f46298153079e05ea017c005004e0cdc01181e906b60d5c0158001002615dc017832d0046012c09e803904060c2c02a804d02a5012e166816e805f00ec10c800a801b0374193400b801a) (ReplayFast.packedGroup 3 0x4001806d1d7e001401d857b0a86010c03c8eda800b000c036803b09b2018474340038002000c0ef803b0166002400080b3007604a403640018006003419782dd00d2001c28c8005007601ac2cb80010026146c295830d0d91001e001800d002d000e0018001002200ea001c00d000e15542b6800f000a01b400080230076018c3c182f902be30ac033801906160104001806f00e601ec674803f03061a3c16886a71761001e28c8007001e0cb400680050b2e1664295801d18a208ac1c7400984fe006a003c03b00023a240f4806d06ba00241ca80070a5214cc2cb81e707010026286857716a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23528 : (runProg 6 (evenMask 217) (s23528,get4 s23528 0) p23528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h64 h76 h80 h84 h90 h100 h102 h107 h109 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4960 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z6134,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1981 7),(R Z7530 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3503⟩,⟨⟨Z194,(R (R (R Z5181 u84 84) u114 114) u124 124),Z194,Z194⟩,⟨(R u7 Z1146 7),Z6426,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2243,Z3718⟩,⟨⟨(R u1 Z392 1),(R (R Z5497 u114 114) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,Z6815,Z1390,Z1390⟩,Z2738,Z4082⟩,⟨⟨Z663,(R (R Z5800 u107 107) u124 124),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z7074 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3204 126),(R Z4390 u109 109)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5032 u109 109) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z6198,Z971,Z971⟩,⟨(R u71 Z2019 71),Z7727,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3563⟩,⟨⟨(R Z295 u102 102),(R Z5269 u109 109),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1203,(R Z6534 u28 28),Z1203,Z1203⟩,(R u126 Z2386 126),Z3764⟩,⟨⟨(R u76 Z467 76),(R (R Z5573 u114 114) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1495 u125 125),Z6890,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R Z2850 u56 56) u63 63),(R Z4134 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z5839 u114 114) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R Z7198 u80 80),Z1779,Z1779⟩,Z3318,(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5088 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R Z6298 u80 80),Z1077,Z1077⟩,(R u57 Z2089 57),Z3610⟩,⟨⟨(R u71 Z321 71),(R Z5296 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z6638,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2472,Z3833⟩,⟨⟨(R u76 Z575 76),(R (R Z5630 u109 109) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1565,Z6921,Z1565,Z1565⟩,(R u57 Z2943 57),Z4196⟩,⟨⟨Z774,Z5978,Z774,Z774⟩,⟨(R u100 Z1853 100),Z7307,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3373,(R (R Z4631 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5148 u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R Z6362 u28 28),Z1119,Z1119⟩,Z2185,Z3672⟩,⟨⟨(R u7 Z338 7),(R Z5469 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1359,Z6734,Z1359,Z1359⟩,(R u57 Z2524 57),Z3874⟩,⟨⟨Z609,(R (R Z5766 u109 109) u124 124),Z609,Z609⟩,⟨Z1600,(R Z6961 u28 28),Z1600,Z1600⟩,(R u57 Z3020 57),(R Z4336 u107 107)⟩,⟨⟨(R u65 Z851 65),Z6046,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1879 38),(R Z7420 u80 80),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3441,(R (R Z4680 u114 114) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4975 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,Z6150,Z924,Z924⟩,⟨(R u7 Z1990 7),(R Z7588 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3517⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5212,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z6439,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2264 u12 12) u36 36),Z3732⟩,⟨⟨(R u65 Z418 65),(R Z5545 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1426 76),Z6836,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2745,(R Z4090 u109 109)⟩,⟨⟨Z687,(R (R (R Z5807 u107 107) u115 115) u117 117),Z687,Z687⟩,⟨(R u65 Z1698 65),Z7082,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z3208 126),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5045 u114 114) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z6218,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2030,Z3569⟩,⟨⟨(R u7 Z304 7),(R Z5275 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z6550 u28 28),Z1210,Z1210⟩,Z2401,Z3780⟩,⟨⟨Z509,(R Z5608 u107 107),Z509,Z509⟩,⟨(R Z1499 u125 125),Z6894,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4151 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1790 u36 36),Z7220,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z3324,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5100 u84 84) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1088,(R Z6314 u80 80),Z1088,Z1088⟩,(R u121 Z2119 121),Z3616⟩,⟨⟨(R u71 Z326 71),(R (R Z5305 u115 115) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z6670,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2480 u46 46) u64 64),Z3841⟩,⟨⟨(R u76 Z582 76),(R (R Z5638 u114 114) u115 115),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1579 u63 63),Z6925,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u57 Z2947 57),(R Z4224 u109 109)⟩,⟨⟨(R Z783 u12 12),Z5994,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1857 100),(R Z7322 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z3382,(R (R Z4643 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5155 u84 84) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z6374,Z1125,Z1125⟩,Z2194,Z3690⟩,⟨⟨(R u7 Z342 7),(R (R Z5475 u107 107) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,Z6759,Z1369,Z1369⟩,Z2579,Z3878⟩,⟨⟨Z621,(R (R Z5774 u114 114) u115 115),Z621,Z621⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6996 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3033 57),(R Z4346 u114 114)⟩,⟨⟨Z864,Z6070,Z864,Z864⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z7491 u28 28),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3449,(R (R Z4702 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4987 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z6170,Z938,Z938⟩,⟨(R u7 Z1996 7),(R Z7592 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3524⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5216 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z6474,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 (R u76 Z2283 76) 100),Z3738⟩,⟨⟨(R u65 Z430 65),(R Z5559 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,Z6878,Z1464,Z1464⟩,(R u62 Z2781 62),(R Z4108 u117 117)⟩,⟨⟨(R Z700 u80 80),(R (R Z5819 u109 109) u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),Z7100,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u127 Z3255 127),(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5063 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,Z6238,Z1046,Z1046⟩,(R u120 (R u100 Z2062 100) 120),Z3575⟩,⟨⟨(R u7 Z312 7),(R (R Z5281 u107 107) u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u120 Z1223 120),Z6582,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2425 u63 63),Z3801⟩,⟨⟨(R Z517 u12 12),(R Z5612 u115 115),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u126 Z1541 126),Z6898,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨(R u71 Z745 71),(R Z5915 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1845 100),Z7267,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z3339,(R (R Z4598 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5109 u84 84) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R Z6330 u80 80),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2151,Z3644⟩,⟨⟨(R u71 Z330 71),Z5424,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u26 Z1296 26),Z6698,(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R (R Z2504 u80 80) u128 128),Z3860⟩,⟨⟨(R u76 Z592 76),(R (R Z5648 u117 117) u124 124),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u127 Z1588 127),(R Z6938 u80 80),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u121 Z2953 121),(R Z4240 u117 117)⟩,⟨⟨(R u1 Z823 1),Z6010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7398 u80 80),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,Z3388,(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,Z6390,Z1129,Z1129⟩,Z2202,Z3696⟩,⟨⟨(R u71 Z363 71),(R (R Z5482 u109 109) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z6782 u80 80),Z1375,Z1375⟩,(R Z2585 u58 58),Z3915⟩,⟨⟨Z646,(R (R Z5781 u115 115) u124 124),Z646,Z646⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7058 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4354 u117 117)⟩,⟨⟨Z877,Z6086,Z877,Z877⟩,⟨(R u38 Z1928 38),Z7501,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3469,(R Z4904 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5022 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z6183,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u71 Z2012 71),Z7614,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3545⟩,⟨⟨Z268,(R Z5229 u114 114),Z268,Z268⟩,⟨(R u71 Z1175 71),Z6506,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2313,Z3759⟩,⟨⟨(R u26 Z446 26),(R (R Z5564 u109 109) u124 124),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1475,(R Z6886 u80 80),Z1475,Z1475⟩,(R u126 (R u120 Z2813 120) 126),(R Z4124 u84 84)⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5826 u109 109) u114 114) u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1729 38),Z7158,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5067 u84 84) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),Z6258,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u120 (R u100 Z2075 100) 120),Z3593⟩,⟨⟨(R u7 Z317 7),(R (R Z5288 u109 109) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z6610,Z1235,Z1235⟩,Z2454,Z3823⟩,⟨⟨(R u76 Z522 76),(R (R Z5619 u107 107) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1554,Z6911,Z1554,Z1554⟩,(R u57 Z2939 57),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u71 Z751 71),Z5963,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1849 100),(R Z7299 u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,Z3355,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5118 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z6346 u80 80),Z1105,Z1105⟩,Z2171,Z3651⟩,⟨⟨Z334,(R Z5441 u124 124),Z334,Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6716 u80 80),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u57 Z2509 57),Z3864⟩,⟨⟨(R u76 Z596 76),(R (R Z5757 u107 107) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u127 Z1594 127),(R Z6942 u80 80),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u121 Z2963 121),Z4318⟩,⟨⟨(R u65 Z843 65),Z6030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1866 100),(R Z7412 u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z3425,(R (R Z4674 u114 114) u115 115)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z5170 u84 84) u109 109) u124 124),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1139 7),(R Z6410 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2210,Z3712⟩,⟨⟨(R u71 Z370 71),(R Z5490 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z6801,Z1384,Z1384⟩,Z2633,Z4056⟩,⟨⟨Z652,(R (R (R Z5792 u107 107) u109 109) u117 117),Z652,Z652⟩,⟨Z1659,Z7063,Z1659,Z1659⟩,(R u62 (R u57 Z3130 57) 62),(R Z4364 u124 124)⟩,⟨⟨(R u26 Z882 26),Z6114,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u38 Z1937 38),Z7513,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3475,(R (R Z4915 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4962 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6138,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1984 7),(R Z7568 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3505⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5183 u84 84) u115 115) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z6430,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2245,Z3719⟩,⟨⟨(R u1 Z398 1),(R (R Z5501 u115 115) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,Z6818,Z1391,Z1391⟩,Z2740,Z4084⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5802 u107 107) u114 114) u115 115),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),(R Z7075 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z3205 126),(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5036 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z6202,Z973,Z973⟩,⟨(R u71 Z2021 71),(R Z7742 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3564⟩,⟨⟨(R Z296 u102 102),Z5270,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1205 u56 56),(R Z6538 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u126 Z2390 126),Z3775⟩,⟨⟨Z473,(R (R Z5575 u114 114) u124 124),Z473,Z473⟩,⟨(R Z1496 u125 125),(R Z6891 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4136 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5841 u114 114) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,Z7202,Z1782,Z1782⟩,Z3319,Z4562⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5096 u84 84) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1079,(R Z6299 u80 80),Z1079,Z1079⟩,(R u57 Z2095 57),Z3611⟩,⟨⟨(R u71 Z322 71),(R (R Z5298 u114 114) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),Z6642,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2475 u46 46) u64 64),Z3835⟩,⟨⟨(R u76 Z576 76),(R Z5632 u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1574,(R Z6922 u28 28),Z1574,Z1574⟩,(R u57 Z2944 57),Z4200⟩,⟨⟨Z778,Z5982,Z778,Z778⟩,⟨(R u116 (R u100 Z1854 100) 116),Z7308,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z3375,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z6363 u28 28),Z1121,Z1121⟩,Z2186,Z3675⟩,⟨⟨(R u7 Z339 7),(R Z5471 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),Z6735,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),Z3875⟩,⟨⟨Z612,(R Z5768 u114 114),Z612,Z612⟩,⟨Z1606,(R Z6972 u28 28),Z1606,Z1606⟩,(R u57 Z3021 57),(R Z4338 u109 109)⟩,⟨⟨(R u65 Z853 65),Z6054,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1897,(R Z7462 u80 80),Z1897,Z1897⟩,Z3443,(R (R Z4686 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4982 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z6154,Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z7589 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3519⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5213 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z6446,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2266 u12 12) u36 36),Z3733⟩,⟨⟨(R u65 Z424 65),(R Z5547 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6851,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2772,(R Z4092 u109 109)⟩,⟨⟨Z695,(R (R (R Z5809 u107 107) u115 115) u124 124),Z695,Z695⟩,⟨(R u65 Z1700 65),Z7084,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z3209 126),(R Z4400 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5049 u115 115) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z6222,Z1023,Z1023⟩,(R u38 Z2045 38),Z3570⟩,⟨⟨(R u7 Z306 7),(R (R Z5277 u107 107) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R Z6554 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2402,Z3782⟩,⟨⟨Z512,(R Z5609 u109 109),Z512,Z512⟩,⟨(R u126 Z1530 126),Z6895,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z7224,Z1791,Z1791⟩,Z3326,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5106 u84 84) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R Z6318 u80 80),Z1095,Z1095⟩,(R (R Z2131 u107 107) u109 109),Z3619⟩,⟨⟨(R u71 Z327 71),(R (R Z5308 u117 117) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z6674,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2485,Z3854⟩,⟨⟨(R u76 Z586 76),(R (R Z5639 u114 114) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1580,Z6927,Z1580,Z1580⟩,(R (R u57 Z2948 57) u58 58),Z4228⟩,⟨⟨Z811,Z5998,Z811,Z811⟩,⟨(R u116 (R u100 Z1858 100) 116),Z7329,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,Z3384,(R (R Z4644 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z6378,Z1126,Z1126⟩,Z2196,Z3691⟩,⟨⟨(R u7 Z343 7),(R (R Z5476 u107 107) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1370,(R Z6764 u80 80),Z1370,Z1370⟩,(R (R Z2581 u52 52) u58 58),Z3879⟩,⟨⟨Z625,(R (R Z5775 u114 114) u117 117),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7006,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3034 57),(R Z4348 u114 114)⟩,⟨⟨(R u26 Z869 26),Z6074,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7494,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3451,(R (R Z4704 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5015 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z6174 u80 80),Z940,Z940⟩,⟨(R u7 Z1997 7),(R Z7593 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3525⟩,⟨⟨Z247,(R Z5218 u117 117),Z247,Z247⟩,⟨(R u71 Z1171 71),Z6478,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 (R u76 Z2286 76) 100),Z3739⟩,⟨⟨(R u65 Z431 65),(R (R Z5560 u109 109) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),Z6882,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4114 u124 124)⟩,⟨⟨(R Z701 u80 80),(R (R Z5821 u109 109) u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1706,(R Z7131 u28 28),Z1706,Z1706⟩,(R u127 Z3257 127),(R Z4414 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5064 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,Z6242,Z1049,Z1049⟩,(R u120 Z2064 120),Z3579⟩,⟨⟨(R u7 Z314 7),(R (R Z5283 u107 107) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),Z6586,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u127 Z2435 127),Z3803⟩,⟨⟨(R Z518 u12 12),(R Z5613 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1542 126),Z6900,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4168 u84 84) u114 114)⟩,⟨⟨(R u71 Z746 71),Z5954,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1846 100),Z7278,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z3351,(R (R Z4602 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5111 u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1102 u30 30),(R Z6334 u80 80),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R Z2157 u46 46) u58 58),Z3645⟩,⟨⟨(R u71 Z331 71),(R Z5425 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6706,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2505 u80 80) u128 128),Z3861⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5754 u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u127 Z1589 127),(R Z6939 u80 80),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u121 Z2956 121),(R Z4248 u124 124)⟩,⟨⟨(R u1 Z825 1),Z6014,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1862 100),(R Z7399 u80 80),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z3390,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z5163 u84 84) u107 107) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1132 7),Z6398,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2204,Z3707⟩,⟨⟨(R u71 Z364 71),(R (R Z5484 u109 109) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,Z6794,Z1376,Z1376⟩,(R (R Z2586 u52 52) u58 58),(R Z3967 u124 124)⟩,⟨⟨(R Z647 u109 109),(R (R Z5784 u117 117) u124 124),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7059,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4355 u117 117)⟩,⟨⟨(R u26 Z878 26),Z6090,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u38 Z1930 38),Z7503,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z3470,(R Z4906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5023 u107 107) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z6186,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u71 Z2013 71),Z7615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3547⟩,⟨⟨Z287,(R Z5231 u117 117),Z287,Z287⟩,⟨Z1182,Z6514,Z1182,Z1182⟩,(R Z2316 u46 46),Z3760⟩,⟨⟨(R u26 Z450 26),(R Z5566 u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1484,Z6887,Z1484,Z1484⟩,Z2825,(R Z4130 u84 84)⟩,⟨⟨Z705,(R (R (R Z5830 u109 109) u115 115) u124 124),Z705,Z705⟩,⟨(R u100 Z1740 100),(R Z7173 u80 80),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5068 u84 84) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u117 117),Z6274,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u120 Z2076 120),Z3596⟩,⟨⟨(R u71 Z318 71),(R (R Z5290 u109 109) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6614,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2459,Z3824⟩,⟨⟨(R u76 Z525 76),(R (R Z5621 u107 107) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1558,Z6912,Z1558,Z1558⟩,(R u57 Z2940 57),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z761,Z5966,Z761,Z761⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z7300 u80 80),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,Z3357,(R (R Z4626 u109 109) u114 114)⟩⟩,⟨⟨⟨Z87,(R Z5120 u84 84),Z87,Z87⟩,⟨Z1108,Z6350,Z1108,Z1108⟩,Z2177,Z3663⟩,⟨⟨(R u7 Z335 7),(R Z5464 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z6717,Z1341,Z1341⟩,(R u57 Z2512 57),Z3866⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5759 u107 107) u124 124),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u127 Z1595 127),Z6947,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R u121 Z2964 121) u125 125),Z4330⟩,⟨⟨(R u65 Z845 65),Z6031,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R (R Z7413 u28 28) u80 80),Z1871,Z1871⟩,Z3427,(R (R Z4676 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5172 u84 84) u114 114),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1141 7),(R Z6411 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2212,Z3713⟩,⟨⟨(R Z386 u80 80),(R Z5492 u124 124),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1387,(R Z6808 u28 28),Z1387,Z1387⟩,(R Z2635 u52 52),Z4062⟩,⟨⟨Z653,(R (R (R Z5794 u107 107) u109 109) u124 124),Z653,Z653⟩,⟨(R u1 Z1663 1),Z7064,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z3131 57) 62),Z4382⟩,⟨⟨Z887,Z6118,Z887,Z887⟩,⟨(R (R u38 Z1949 38) u46 46),Z7517,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z3489,(R (R Z4917 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4964 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6142,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1986 7),(R Z7578 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3506⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z6434,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2248,Z3725⟩,⟨⟨(R u1 Z404 1),(R (R Z5504 u117 117) u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1392,(R Z6829 u28 28),Z1392,Z1392⟩,Z2741,(R Z4086 u107 107)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5803 u107 107) u114 114) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z7077 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z3206 126),Z4396⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5042 u114 114) u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z6206,Z976,Z976⟩,⟨(R u71 Z2022 71),(R Z7743 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3566⟩,⟨⟨(R Z297 u102 102),(R Z5271 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1206 u56 56),(R Z6542 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u126 Z2393 126),Z3776⟩,⟨⟨(R u76 Z479 76),(R (R Z5579 u115 115) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1497 u125 125),Z6892,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4139 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5845 u115 115) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u36 36),Z7203,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3321,(R Z4566 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5097 u84 84) u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1082,(R Z6302 u80 80),Z1082,Z1082⟩,(R u57 Z2099 57),Z3613⟩,⟨⟨(R u71 Z324 71),(R (R Z5299 u114 114) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1250 57),Z6654,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2477 u46 46) u64 64),Z3837⟩,⟨⟨(R u76 Z580 76),(R Z5634 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1577 u63 63),Z6923,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u57 Z2945 57),Z4216⟩,⟨⟨(R Z779 u12 12),Z5986,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1855 100),Z7309,(R u100 Z1855 100),(R u100 Z1855 100)⟩,Z3376,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5151 u84 84) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,Z6366,Z1123,Z1123⟩,Z2187,Z3677⟩,⟨⟨(R u7 Z340 7),(R (R Z5473 u107 107) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),Z6737,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2567,Z3876⟩,⟨⟨Z615,(R Z5770 u117 117),Z615,Z615⟩,⟨Z1614,(R Z6993 u28 28),Z1614,Z1614⟩,(R u57 Z3022 57),(R Z4340 u109 109)⟩,⟨⟨(R u65 Z854 65),Z6058,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z7470 u80 80),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3445,(R (R Z4688 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4983 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,Z6158,Z932,Z932⟩,⟨(R u7 Z1993 7),(R Z7590 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3521⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5214 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z6450,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 Z2279 100),Z3735⟩,⟨⟨(R u65 Z427 65),(R (R Z5553 u107 107) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,Z6853,Z1447,Z1447⟩,(R u62 Z2777 62),(R Z4098 u114 114)⟩,⟨⟨Z696,(R (R (R Z5812 u107 107) u117 117) u124 124),Z696,Z696⟩,⟨(R u65 Z1701 65),Z7096,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4402 u115 115)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5052 u117 117) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z6230,Z1032,Z1032⟩,(R (R Z2055 u36 36) u56 56),Z3572⟩,⟨⟨(R u7 Z308 7),(R Z5278 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),(R Z6558 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2406,Z3783⟩,⟨⟨(R Z514 u12 12),Z5610,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1535 126),Z6896,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u120 Z2914 120),(R (R Z4158 u84 84) u109 109)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1792 100),(R Z7228 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z3328,(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5107 u84 84) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),(R Z6322 u80 80),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2136,Z3620⟩,⟨⟨(R u71 Z328 71),(R Z5422 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z6678,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2501 u128 128),Z3858⟩,⟨⟨(R u76 Z587 76),(R (R Z5641 u114 114) u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u127 Z1583 127),Z6928,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u121 Z2949 121),(R Z4230 u114 114)⟩,⟨⟨(R u1 Z814 1),Z6002,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1859 100),(R Z7333 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3385,(R Z4649 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5158 u84 84) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1127,Z6382,Z1127,Z1127⟩,Z2198,Z3692⟩,⟨⟨(R u7 Z344 7),(R (R Z5477 u107 107) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,(R Z6779 u80 80),Z1372,Z1372⟩,(R (R Z2582 u52 52) u58 58),Z3881⟩,⟨⟨Z628,(R (R Z5777 u114 114) u124 124),Z628,Z628⟩,⟨Z1637,Z7037,Z1637,Z1637⟩,(R u127 (R u121 Z3057 121) 127),(R Z4350 u115 115)⟩,⟨⟨(R u26 Z873 26),Z6078,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u38 Z1925 38),Z7496,(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3454,(R (R Z4715 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5017 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z6178,Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z7594 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3530⟩,⟨⟨Z261,(R Z5220 u124 124),Z261,Z261⟩,⟨(R u71 Z1172 71),Z6490,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2308,Z3754⟩,⟨⟨Z436,(R (R Z5561 u109 109) u115 115),Z436,Z436⟩,⟨(R Z1470 u30 30),Z6884,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u62 Z2790 62),(R Z4116 u124 124)⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5823 u109 109) u114 114) u115 115),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1712,Z7146,Z1712,Z1712⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4416 u124 124)⟩⟩,⟨⟨⟨Z35,(R (R Z5065 u84 84) u109 109),Z35,Z35⟩,⟨Z1054,Z6246,Z1054,Z1054⟩,(R u120 (R u100 Z2073 100) 120),Z3589⟩,⟨⟨(R u7 Z315 7),(R Z5285 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1228 120),Z6590,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u127 Z2437 127),Z3805⟩,⟨⟨Z519,(R Z5615 u124 124),Z519,Z519⟩,⟨(R u126 Z1546 126),Z6901,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u71 Z748 71),Z5958,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z7294 u80 80),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,Z3352,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5113 u84 84) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z6335 u80 80),Z1103,Z1103⟩,(R (R Z2159 u46 46) u58 58),Z3647⟩,⟨⟨(R u71 Z332 71),(R Z5429 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6713,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2506 u80 80) u128 128),Z3862⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5755 u107 107) u114 114),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1591,(R Z6940 u80 80),Z1591,Z1591⟩,(R u121 Z2957 121),Z4314⟩,⟨⟨(R u1 Z827 1),Z6018,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7400 u80 80),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,Z3422,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5166 u84 84) u109 109) u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1135 7),Z6402,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2207,Z3708⟩,⟨⟨(R u71 Z366 71),(R (R Z5486 u109 109) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,Z6795,Z1377,Z1377⟩,Z2629,(R Z4050 u84 84)⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5790 u107 107) u109 109) u114 114),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1657 u80 80) u128 128),Z7060,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4356 u117 117)⟩,⟨⟨(R u26 Z879 26),Z6102,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u38 Z1931 38),Z7506,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3471,(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5024 u107 107) u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u115 115),Z6190,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u71 Z2016 71),Z7627,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3548⟩,⟨⟨Z290,(R Z5233 u124 124),Z290,Z290⟩,⟨Z1187,Z6518,Z1187,Z1187⟩,(R Z2318 u46 46),Z3762⟩,⟨⟨(R u26 Z459 26),(R Z5567 u115 115),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1487,Z6888,Z1487,Z1487⟩,(R Z2848 u56 56),(R Z4131 u84 84)⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7174,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u127 (R Z3263 u125 125) 127),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5069 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u117 117),Z6278,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2083,Z3606⟩,⟨⟨(R u71 Z319 71),(R Z5292 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6626,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2461,Z3825⟩,⟨⟨(R Z545 u107 107),(R (R Z5626 u109 109) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1559,Z6918,Z1559,Z1559⟩,(R u57 Z2941 57),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨Z768,(R Z5970 u80 80),Z768,Z768⟩,⟨(R u100 Z1851 100),(R Z7302 u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z3359,(R (R Z4627 u109 109) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5123 u84 84) u117 117),Z88,Z88⟩,⟨Z1113,Z6354,Z1113,Z1113⟩,Z2180,Z3666⟩,⟨⟨(R u7 Z336 7),(R Z5467 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,Z6719,Z1352,Z1352⟩,(R u57 Z2518 57),Z3868⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5762 u109 109) u114 114),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u127 Z1597 127),(R Z6949 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u126 (R u121 Z2997 121) 126),Z4332⟩,⟨⟨(R u65 Z847 65),Z6034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1873 38),(R Z7416 u80 80),(R u38 Z1873 38),(R u38 Z1873 38)⟩,Z3428,(R (R Z4678 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z5176 u84 84) u124 124),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1143 7),Z6418,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2213,Z3715⟩,⟨⟨Z387,(R (R Z5494 u114 114) u115 115),Z387,Z387⟩,⟨Z1388,Z6811,Z1388,Z1388⟩,Z2729,Z4064⟩,⟨⟨Z654,(R (R Z5796 u107 107) u114 114),Z654,Z654⟩,⟨(R u1 Z1666 1),(R (R Z7072 u28 28) u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z3181 62),(R Z4386 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6122,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z7526 u28 28),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z3498,(R (R Z4919 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4973 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z6146,Z922,Z922⟩,⟨(R u7 Z1987 7),Z7583,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3509⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5188 u84 84) u117 117) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6438,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2254,Z3729⟩,⟨⟨(R u65 Z415 65),(R Z5543 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z6834,Z1393,Z1393⟩,Z2744,(R Z4088 u107 107)⟩,⟨⟨Z683,(R (R (R Z5805 u107 107) u114 114) u124 124),Z683,Z683⟩,⟨(R u65 Z1695 65),(R Z7078 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z3207 126),(R Z4398 u114 114)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5043 u114 114) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z6214,Z982,Z982⟩,⟨(R u71 Z2023 71),(R Z7754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3568⟩,⟨⟨(R u7 Z302 7),(R Z5273 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u56 56),(R Z6546 u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R (R Z2396 u102 102) u109 109),Z3778⟩,⟨⟨(R Z491 u90 90),(R (R Z5582 u117 117) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1498 u125 125),Z6893,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u120 Z2908 120),(R Z4150 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5848 u117 117) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1788 u36 36),(R Z7217 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3323,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5098 u84 84) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1083,(R (R Z6310 u28 28) u80 80),Z1083,Z1083⟩,(R u121 Z2117 121),Z3615⟩,⟨⟨(R u71 Z325 71),(R (R Z5301 u114 114) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),Z6658,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2478 u46 46) u64 64),Z3840⟩,⟨⟨(R u76 Z581 76),(R Z5636 u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1578 u63 63),Z6924,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u57 Z2946 57),(R Z4222 u109 109)⟩,⟨⟨(R Z780 u12 12),(R Z5990 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z7315,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,Z3378,(R (R Z4642 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5153 u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,Z6370,Z1124,Z1124⟩,Z2188,Z3689⟩,⟨⟨(R u7 Z341 7),(R Z5474 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),Z6743,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2570,Z3877⟩,⟨⟨Z620,(R Z5772 u124 124),Z620,Z620⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6995 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3032 57),Z4344⟩,⟨⟨(R u65 Z856 65),(R Z6062 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z7489,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3446,(R (R Z4695 u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4984,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z6166,Z935,Z935⟩,⟨(R u7 Z1995 7),(R Z7591 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3522⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5215,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),(R Z6454 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2281 76),Z3737⟩,⟨⟨(R u65 Z428 65),(R (R Z5557 u107 107) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,Z6866,Z1461,Z1461⟩,(R u62 (R u38 Z2780 38) 62),(R Z4104 u115 115)⟩,⟨⟨(R Z699 u80 80),(R (R Z5817 u109 109) u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1703 65),(R Z7097 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 Z3254 127),(R Z4404 u115 115)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5059 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z6234 u80 80),Z1044,Z1044⟩,(R u100 Z2061 100),Z3574⟩,⟨⟨(R u7 Z309 7),(R (R Z5279 u107 107) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1222,(R Z6566 u28 28),Z1222,Z1222⟩,Z2408,Z3786⟩,⟨⟨(R Z515 u12 12),(R Z5611 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1536 126),Z6897,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u120 (R u116 Z2916 116) 120),(R Z4162 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5895 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z7266,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z3333,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5108 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1100 u30 30),(R Z6326 u80 80),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2140,Z3642⟩,⟨⟨(R u71 Z329 71),(R Z5423 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1282 u90 90),Z6690,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2503 u80 80) u128 128),Z3859⟩,⟨⟨(R u76 Z588 76),(R (R Z5645 u115 115) u124 124),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u127 Z1586 127),(R Z6937 u80 80),(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u121 Z2952 121),(R Z4236 u115 115)⟩,⟨⟨(R u1 Z817 1),Z6006,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z7367,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,Z3386,(R Z4650 u114 114)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5159 u84 84) u107 107) u114 114),Z141,Z141⟩,⟨Z1128,Z6386,Z1128,Z1128⟩,Z2200,Z3694⟩,⟨⟨(R u71 Z361 71),(R (R Z5479 u107 107) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z6780 u80 80),Z1373,Z1373⟩,(R (R Z2584 u52 52) u58 58),(R Z3903 u84 84)⟩,⟨⟨Z631,(R (R Z5779 u115 115) u117 117),Z631,Z631⟩,⟨Z1643,Z7055,Z1643,Z1643⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4353 u117 117)⟩,⟨⟨(R u26 Z875 26),Z6082,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1927 38),Z7497,(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z3458,(R (R Z4716 u117 117) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5019 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),Z6182,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),(R Z7596 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3531⟩,⟨⟨(R u38 Z267 38),(R Z5227 u109 109),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1174 71),(R Z6494 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3756⟩,⟨⟨Z440,(R (R Z5562 u109 109) u117 117),Z440,Z440⟩,⟨(R Z1472 u30 30),Z6885,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 (R u38 Z2792 38) 62),(R Z4122 u84 84)⟩,⟨⟨Z703,(R (R (R Z5824 u109 109) u114 114) u117 117),Z703,Z703⟩,⟨(R u38 Z1718 38),Z7147,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4430⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5066 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R Z6254 u28 28),Z1070,Z1070⟩,(R u100 Z2074 100),Z3591⟩,⟨⟨(R u7 Z316 7),(R (R Z5286 u109 109) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),Z6602,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2449 u107 107) u109 109),Z3806⟩,⟨⟨(R u76 Z520 76),(R Z5618 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1553,Z6909,Z1553,Z1553⟩,(R u57 Z2938 57),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5962,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1848 100),(R Z7298 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3353,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5117 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,(R Z6338 u80 80),Z1104,Z1104⟩,(R (R Z2161 u46 46) u58 58),Z3649⟩,⟨⟨(R u71 Z333 71),Z5433,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6715,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2507,Z3863⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5756 u107 107) u115 115),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u127 Z1592 127),(R Z6941 u80 80),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u121 Z2962 121),Z4316⟩,⟨⟨(R u65 Z840 65),Z6026,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z7401 u28 28) u80 80),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,Z3424,(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1137 7),Z6406,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2209,Z3710⟩,⟨⟨(R u71 Z367 71),(R Z5488 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z6796 u28 28),Z1381,Z1381⟩,Z2632,Z4054⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5791 u107 107) u109 109) u115 115),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1658 u80 80) u128 128),Z7061,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4362 u124 124)⟩,⟨⟨(R u26 Z881 26),(R Z6110 u80 80),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1936 38),(R Z7512 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3472,(R (R Z4912 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5027 u107 107) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u115 115),(R Z6194 u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2018 71),(R Z7646 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3550⟩,⟨⟨Z294,(R Z5268 u107 107),Z294,Z294⟩,⟨Z1193,Z6522,Z1193,Z1193⟩,(R Z2320 u46 46),Z3763⟩,⟨⟨(R u26 Z460 26),(R Z5570 u124 124),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1490,Z6889,Z1490,Z1490⟩,(R (R Z2849 u56 56) u63 63),(R Z4132 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5838 u114 114) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z7178 u28 28),Z1765,Z1765⟩,Z3317,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5071 u84 84) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z6294 u80 80),Z1076,Z1076⟩,(R u57 Z2086 57),Z3609⟩,⟨⟨(R u71 Z320 71),(R Z5294 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z6634,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2463,Z3830⟩,⟨⟨(R u76 Z574 76),(R (R Z5628 u109 109) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1564,Z6919,Z1564,Z1564⟩,(R u57 Z2942 57),Z4194⟩,⟨⟨Z773,Z5974,Z773,Z773⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z7303 u80 80),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,Z3372,(R (R Z4630 u109 109) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5125 u84 84) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z6358,Z1114,Z1114⟩,Z2183,Z3670⟩,⟨⟨(R u7 Z337 7),(R Z5468 u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z6720,Z1358,Z1358⟩,(R u57 Z2522 57),Z3873⟩,⟨⟨Z599,(R (R Z5764 u109 109) u117 117),Z599,Z599⟩,⟨(R u127 Z1598 127),Z6953,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z3018,(R Z4334 u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z6042 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1874 38),(R Z7419 u80 80),(R u38 Z1874 38),(R u38 Z1874 38)⟩,Z3430,(R (R Z4679 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z5179 u84 84) u114 114) u117 117),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1145 7),Z6422,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2242,Z3716⟩,⟨⟨(R u1 Z389 1),(R (R Z5495 u114 114) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,Z6813,Z1389,Z1389⟩,Z2735,Z4068⟩,⟨⟨Z657,(R (R Z5798 u107 107) u117 117),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z7073 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R Z4388 u107 107)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6130 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1977,(R Z7528 u28 28),Z1977,Z1977⟩,Z3501,(R Z4931 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23528 ok23528)
