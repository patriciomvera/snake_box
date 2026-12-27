import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23642 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130534361642156102) (lf 155653) (lf 155653)) (node (lf 65425170161703) (lf 8191291214212866113584) (lf 65425170161703) (lf 65425170161703)) (lf 128108474425509) (lf 109962706092076)) (node (node (lf 114361021636748) (lf 936857579513495560) (lf 114361021636748) (lf 114361021636748)) (lf 175926223028272) (lf 811059) (lf 9150611975841031946284)) (node (node (lf 12819095707) (lf 1044957169273520148) (lf 12819095707) (lf 12819095707)) (lf 13826089154) (lf 3178761) (lf 1130488178260787212)) (node (node (lf 26941055131685) (lf 999900283352629284) (lf 26941055131685) (lf 26941055131685)) (lf 6375923735) (lf 3211591) (lf 138003608223776))) (node (node (node (lf 2483101701) (lf 693635708220506120) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 127556637884486) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135805324288199) (lf 112163608428616)) (node (node (lf 10537312403) (lf 6051198665889813790732) (lf 10537312403) (lf 10537312403)) (lf 6644359235) (lf 974951) (lf 7379562422871689527354)) (node (node (lf 12013838499) (lf 84666959003674) (lf 12013838499) (lf 12013838499)) (lf 6376005711) (lf 3326223) (lf 1130493676355878932)) (node (node (lf 103915460010125) (lf 828759099599880230) (lf 103915460010125) (lf 103915460010125)) (lf 190221820592154) (lf 3514795) (lf 1130507971215212582))) (node (node (node (lf 9887797121270329483268) (lf 891802890870751240) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015911211163) (lf 972891874627551300) (lf 105015911211163) (lf 105015911211163)) (lf 136904835899593) (lf 8264916049926136627228)) (node (node (lf 102815008792731) (lf 693631312992616460) (lf 102815008792731) (lf 102815008792731)) (lf 126457663258823) (lf 141303956185305) (lf 126457259802696)) (node (node (lf 125355869642914) (lf 999892582073188384) (lf 125355869642914) (lf 125355869642914)) (lf 16040714439) (lf 3260711) (lf 138001058545686)) (node (node (lf 7449468967) (lf 972868784883269670) (lf 7449468967) (lf 7449468967)) (lf 14966964382) (lf 3482023) (lf 1130534359763107882))) (node (node (node (lf 1695889) (lf 972874282441244680) (lf 1695889) (lf 1695889)) (node (lf 35738356211759) (lf 1044957172897398858) (lf 35738356211759) (lf 35738356211759)) (lf 909415) (lf 126454307012636)) (node (node (lf 103914386137229) (lf 127555697999884) (lf 103914386137229) (lf 103914386137229)) (lf 128107668971721) (lf 1941693) (lf 137999715434504)) (node (node (lf 2617548809) (lf 7969741127546529169444) (lf 2617548809) (lf 2617548809)) (lf 941365585509941392) (lf 3359031) (lf 137999044608026)) (node (node (lf 483379) (lf 891813893100847152) (lf 483379) (lf 483379)) (lf 140752589668568) (lf 3375485) (lf 138004682702958)))) (node (node (node (node (lf 548899) (lf 138004280197194) (lf 548899) (lf 548899)) (node (lf 101717107957927) (lf 936853188446388286) (lf 101717107957927) (lf 101717107957927)) (lf 127558718603428) (lf 112162400469046)) (node (node (lf 1812127763) (lf 936859778536783880) (lf 1812127763) (lf 1812127763)) (lf 141300197744825) (lf 2023635) (lf 7379562420672666271798)) (node (node (lf 14966841503) (lf 8191093041535610290198) (lf 14966841503) (lf 14966841503)) (lf 42336231399437) (lf 3326217) (lf 1130496974353940492)) (node (node (lf 1351106279510458404) (lf 127554355232804) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8120901705) (lf 3178833) (lf 1130500274499485732))) (node (node (node (lf 4630618117) (lf 738672804676943880) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184567) (lf 999913478834339920) (lf 136902151184567) (lf 136902151184567)) (lf 135805726941383) (lf 123158993305676)) (node (node (lf 2080563219) (lf 828743704692031500) (lf 2080563219) (lf 2080563219)) (lf 14161633475) (lf 16712130743) (lf 112162668904506)) (node (node (lf 15235080355) (lf 6493992588950267789338) (lf 15235080355) (lf 15235080355)) (lf 7449731147) (lf 3211543) (lf 1130507970007253012)) (node (node (lf 8707655931444491223180) (lf 1044931881713664038) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 761885) (lf 3457381) (lf 1130517866820010022))) (node (node (node (lf 112710479093893) (lf 127554354970632) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150619963546) (lf 127558247759940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 136355080077512) (lf 7527109337371195686940)) (node (node (lf 86871888846994) (lf 76970377609228) (lf 86871888846994) (lf 86871888846994)) (lf 48933166964805) (lf 1153058410315186392) (lf 125358016593996)) (node (node (lf 3691307043) (lf 15570763808) (lf 3691307043) (lf 3691307043)) (lf 5436448841) (lf 3195179) (lf 1130514567211335702)) (node (node (lf 4362477615) (lf 7969930279830390702118) (lf 4362477615) (lf 4362477615)) (lf 53332690018337) (lf 3424627) (lf 1130512369932877872))) (node (node (node (lf 1140957193) (lf 108863999754248) (lf 1140957193) (lf 1140957193)) (node (lf 11732417495893667069982) (lf 1044957173300052048) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7449927759) (lf 100067101294636)) (node (node (lf 1302559) (lf 7969687075554907602964) (lf 1302559) (lf 1302559)) (lf 127557845983430) (lf 17248821441) (lf 16845832200)) (node (node (lf 162730942431240) (lf 828759099465662500) (lf 162730942431240) (lf 162730942431240)) (lf 1728707) (lf 3309887) (lf 1130525562596212762)) (node (node (lf 12282388627) (lf 999900284157935664) (lf 12282388627) (lf 12282388627)) (lf 827491) (lf 3473789) (lf 1130517868430622782)))) (node (node (node (node (lf 1597573) (lf 1130534362313244752) (lf 1597573) (lf 1597573)) (node (lf 101717107859607) (lf 111063023042628) (lf 101717107859607) (lf 101717107859607)) (lf 61029808136231) (lf 1490998)) (node (node (lf 14161191059) (lf 127557308121096) (lf 14161191059) (lf 14161191059)) (lf 1153027620231151800) (lf 2056371) (lf 109963377180726)) (node (node (lf 10625756950164884652048) (lf 8191147084731138834454) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 129756332400842) (lf 3260685) (lf 137998105083916)) (node (node (lf 97318390292621) (lf 1044943976207532068) (lf 97318390292621) (lf 97318390292621)) (lf 16711885001) (lf 3342673) (lf 1130512369127571492))) (node (node (node (lf 11074183301) (lf 84664543035400) (lf 11074183301) (lf 11074183301)) (node (lf 16644571321) (lf 1071975470918910040) (lf 16644571321) (lf 16644571321)) (lf 9076870068535266394278) (lf 125359358771296)) (node (node (lf 12215107735) (lf 7453151215494289850380) (lf 12215107735) (lf 12215107735)) (lf 1630279) (lf 206716307161176) (lf 136351925076026)) (node (node (lf 6778298403) (lf 936849887898239002) (lf 6778298403) (lf 6778298403)) (lf 14027448523) (lf 3162395) (lf 1130525562193559572)) (node (node (lf 3288719403) (lf 909828290939273254) (lf 3288719403) (lf 3288719403)) (lf 1826911) (lf 3359083) (lf 138001058709546))) (node (node (node (lf 918820095555379332) (lf 936839987327189000) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685107373) (lf 8191291226307494019142) (lf 12685107373) (lf 12685107373)) (lf 6644391979) (lf 8265042150715703230492)) (node (node (lf 1286173) (lf 7969732107153134878732) (lf 1286173) (lf 1286173)) (lf 48933166964745) (lf 1153058409375531192) (lf 136354475212896)) (node (node (lf 10847144912193109418018) (lf 936859778536783904) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 114912858317001) (lf 3391789) (lf 1130534358420930582)) (node (node (lf 532529) (lf 1044957170481479718) (lf 532529) (lf 532529)) (lf 53332555735073) (lf 3408249) (lf 138004279984176))) (node (node (node (lf 2214731785) (lf 122058139484168) (lf 2214731785) (lf 2214731785)) (lf 106115691372703) (lf 1958094) (lf 8412580083304722071596)) (node (node (lf 6375612447) (lf 828753600833699860) (lf 6375612447) (lf 6375612447)) (lf 5167996995) (lf 3195139) (lf 138002265882632)) (node (node (lf 3959808043) (lf 7969786163542802956324) (lf 3959808043) (lf 3959808043)) (lf 14497235092) (lf 3473729) (lf 138000118136864)) (node (node (lf 20669939748) (lf 891809487940780080) (lf 20669939748) (lf 20669939748)) (lf 15369789635) (lf 100066027552796) (lf 138001997414468)))) (node (node (node (node (lf 106663500726404) (lf 666609712007053320) (lf 106663500726404) (lf 106663500726404)) (node (lf 100617327796375) (lf 15570763844) (lf 100617327796375) (lf 100617327796375)) (lf 128108608643271) (lf 112163071557696)) (node (node (lf 12013756563) (lf 1071978764487606280) (lf 12013756563) (lf 12013756563)) (lf 1597507) (lf 1126035161941164210) (lf 125356540198966)) (node (node (lf 2885984291) (lf 127555698081814) (lf 2885984291) (lf 2885984291)) (lf 129756332400780) (lf 3211535) (lf 1130525561656688652)) (node (node (lf 97318390243469) (lf 8191327236412815376420) (lf 97318390243469) (lf 97318390243469)) (lf 6376103963) (lf 3473755) (lf 1130534359360454692))) (node (node (node (lf 1155085) (lf 12348293128) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 972886377069330500) (lf 34638576050203) (lf 34638576050203)) (lf 9076870067985174806694) (lf 1867876)) (node (node (lf 3959660571) (lf 1044916486805815308) (lf 3959660571) (lf 3959660571)) (lf 127007486189767) (lf 141303956300009) (lf 125357211287616)) (node (node (lf 6778363941) (lf 8781650062872800903194) (lf 6778363941) (lf 6778363941)) (lf 13893198023) (lf 3211553) (lf 1130493676490096662)) (node (node (lf 3154468903) (lf 127555698212902) (lf 3154468903) (lf 3154468903)) (lf 123160269275294) (lf 3285391) (lf 1130514568553513002))) (node (node (node (lf 385041) (lf 101166881308680) (lf 385041) (lf 385041)) (node (lf 12684992669) (lf 1044957172628963398) (lf 12684992669) (lf 12684992669)) (lf 15906676941) (lf 8412724189696705167388)) (node (node (lf 18143888187405) (lf 7969759128750899150860) (lf 18143888187405) (lf 18143888187405)) (lf 48933703852041) (lf 2056429) (lf 137998104625160)) (node (node (lf 126456052375714) (lf 127558247759904) (lf 126456052375714) (lf 126456052375714)) (lf 114912724066449) (lf 3391797) (lf 1130496975293464602)) (node (node (lf 11879678096) (lf 127555698245674) (lf 11879678096) (lf 11879678096)) (lf 141302345490649) (lf 3506553) (lf 138002266783818))) (node (node (node (lf 5436088337) (lf 114354578554888) (lf 5436088337) (lf 5436088337)) (lf 105565935550622) (lf 24696963152) (lf 8265060173910305767468)) (node (node (lf 4228112407) (lf 936830091722784788) (lf 4228112407) (lf 4228112407)) (lf 113263389532354) (lf 3350935) (lf 16846225416)) (node (node (lf 12483657899) (lf 891813892295540772) (lf 12483657899) (lf 12483657899)) (lf 6376071239) (lf 3195205) (lf 16844881952)) (node (node (lf 1499191) (lf 7969885249331675054128) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 126454307012636) (lf 1130514570432561222))))) (node (node (node (node (node (lf 286725) (lf 1130517869235929162) (lf 286725) (lf 286725)) (node (lf 65425170161687) (lf 8191327243009885143088) (lf 65425170161687) (lf 65425170161687)) (lf 130307766132901) (lf 125355869110316)) (node (node (lf 1204243) (lf 972886377069330440) (lf 1204243) (lf 1204243)) (lf 175926222913568) (lf 203417570787378) (lf 126455380754476)) (node (node (lf 14966579355) (lf 101165136347158) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 3211529) (lf 137998104789004)) (node (node (lf 26941055131661) (lf 127555698196516) (lf 26941055131661) (lf 26941055131661)) (lf 1777753) (lf 3227975) (lf 138004682096672))) (node (node (node (lf 4630585349) (lf 81366008102920) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 936859785516154954) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 128108608413863) (lf 123158724870216)) (node (node (lf 10537312389) (lf 6124985642184786214924) (lf 10537312389) (lf 10537312389)) (lf 13624729795) (lf 7986798647) (lf 105565599039546)) (node (node (lf 15235063971) (lf 891797393312579610) (lf 15235063971) (lf 15235063971)) (lf 7449747535) (lf 3178773) (lf 1130494775867523092)) (node (node (lf 130303739076749) (lf 7305703377987562766374) (lf 130303739076749) (lf 130303739076749)) (lf 190221686226970) (lf 3375461) (lf 137999849914406))) (node (node (node (lf 9887797121271134814221) (lf 936838887815544840) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 102816351084699) (lf 999913472794427460) (lf 102816351084699) (lf 102816351084699)) (lf 136355080093924) (lf 7527091322972686172188)) (node (node (lf 102814874558611) (lf 7305604284502109274124) (lf 102814874558611) (lf 102814874558611)) (lf 126457663250626) (lf 141303956185273) (lf 136352864600136)) (node (node (lf 125355399856260) (lf 12348588064) (lf 125355399856260) (lf 125355399856260)) (lf 16040845519) (lf 3457321) (lf 1130507970141470742)) (node (node (lf 7449600047) (lf 999890383050145830) (lf 7449600047) (lf 7449600047)) (lf 1843297) (lf 3539313) (lf 138001058758704))) (node (node (node (lf 1695903) (lf 127555160375304) (lf 1695903) (lf 1695903)) (node (lf 35738356211743) (lf 8781650089261079969866) (lf 35738356211743) (lf 35738356211743)) (lf 909391) (lf 7379517379178834346028)) (node (node (lf 103364630364308) (lf 8191246158425383026700) (lf 103364630364308) (lf 103364630364308)) (lf 1044953874766045382) (lf 140754267504828) (lf 137999849668616)) (node (node (lf 3288653833) (lf 1044926384021225508) (lf 3288653833) (lf 3288653833)) (lf 1008921229322190992) (lf 3162431) (lf 1130512368456482842)) (node (node (lf 417811) (lf 909828291610361904) (lf 417811) (lf 417811)) (lf 140752589668560) (lf 3391869) (lf 138001460527166)))) (node (node (node (node (lf 1161964990027153412) (lf 1130534361910591562) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 101717107957911) (lf 972881985465417790) (lf 101717107957911) (lf 101717107957911)) (lf 129757741858980) (lf 123157516910646)) (node (node (lf 10134659219) (lf 127556905418760) (lf 10134659219) (lf 10134659219)) (lf 106115557171377) (lf 2023603) (lf 105565330604086)) (node (node (lf 999903581552459926) (lf 6494001593950499291158) (lf 999903581552459926) (lf 999903581552459926)) (lf 44535388872717) (lf 3178765) (lf 1130500272888872972)) (node (node (lf 1351104630041640972) (lf 7674737337554715590692) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526963769417) (lf 3211601) (lf 138001058660388))) (node (node (node (lf 4630683653) (lf 747680004065902600) (lf 4630683653) (lf 4630683653)) (node (lf 12886417590) (lf 127557308973136) (lf 12886417590) (lf 12886417590)) (lf 131407143297191) (lf 125358016593996)) (node (node (lf 1252030385236402194) (lf 7010429357724455305228) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 15235375299) (lf 16577781943) (lf 123157785346106)) (node (node (lf 12013887651) (lf 828753601236353050) (lf 12013887651) (lf 12013887651)) (lf 6375989319) (lf 3227927) (lf 1130512368053829652)) (node (node (lf 8707709976289488486540) (lf 855785095410728998) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510321741) (lf 3539301) (lf 1130525563401519142))) (node (node (node (lf 112711552835717) (lf 101166210138120) (lf 112711552835717) (lf 112711552835717)) (node (lf 9224218816401005428890) (lf 7674755370644922777670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7449894987) (lf 102265050841116)) (node (node (lf 102265185861787) (lf 891789696731185164) (lf 102265185861787) (lf 102265185861787)) (lf 40136939708425) (lf 1153058410315186360) (lf 126457528238156)) (node (node (lf 3691372583) (lf 15569813536) (lf 3691372583) (lf 3691372583)) (lf 6510223437) (lf 3244331) (lf 1130517865746268182)) (node (node (lf 4362477613) (lf 8191291208715307974694) (lf 4362477613) (lf 4362477613)) (lf 53332689952801) (lf 3473779) (lf 1130514568956166192))) (node (node (node (lf 2214731789) (lf 111063023042568) (lf 2214731789) (lf 2214731789)) (node (lf 11732412989545260630046) (lf 1071984269562069086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 16040902862) (lf 7084387488397454164012)) (node (node (lf 2214846491) (lf 81368424120340) (lf 2214846491) (lf 2214846491)) (lf 127557846040777) (lf 141303889002688) (lf 138001460477960)) (node (node (lf 1400875) (lf 7305703376888051138596) (lf 1400875) (lf 1400875)) (lf 1728659) (lf 3350935) (lf 1130534358689366042)) (node (node (lf 12550824099) (lf 127555698294832) (lf 12550824099) (lf 12550824099)) (lf 843875) (lf 3506557) (lf 1130522266477199422)))) (node (node (node (node (lf 1335443) (lf 138004280361054) (lf 1335443) (lf 1335443)) (node (lf 135802102669479) (lf 114361557975108) (lf 135802102669479) (lf 135802102669479)) (lf 13208400242012121219142) (lf 112162668904506)) (node (node (lf 10403111059) (lf 999917870841004040) (lf 10403111059) (lf 10403111059)) (lf 1153027620231151792) (lf 1859795) (lf 8265060179407863906358)) (node (node (lf 87046201075363972919820304) (lf 936849887629803542) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 114362968260748) (lf 3293453) (lf 1130512367516958732)) (node (node (lf 130304007577771) (lf 7969930278730879074340) (lf 130304007577771) (lf 130304007577771)) (lf 136904298930377) (lf 3359067) (lf 1130514568150859812))) (node (node (node (lf 90169886736517) (lf 101165404733448) (lf 90169886736517) (lf 90169886736517)) (node (lf 1531963) (lf 127558248497246) (lf 1531963) (lf 1531963)) (lf 8781695141208057757862) (lf 126458870415456)) (node (node (lf 100066162565266) (lf 7674512144379207122956) (lf 100066162565266) (lf 100066162565266)) (lf 6912811079) (lf 25233924214) (lf 109964048269376)) (node (node (lf 6778298403) (lf 127553684144154) (lf 6778298403) (lf 6778298403)) (lf 14027448519) (lf 3195163) (lf 1130534358286712852)) (node (node (lf 3288719399) (lf 936849888703545382) (lf 3288719399) (lf 3288719399)) (lf 794719) (lf 3391851) (lf 1130507971483648042))) (node (node (node (lf 918828891648401540) (lf 972868784883023880) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12685107357) (lf 1044949476047454278) (lf 12685107357) (lf 12685107357)) (lf 199018987405386) (lf 109961632350236)) (node (node (lf 18143888236565) (lf 828753600296828940) (lf 18143888236565) (lf 18143888236565)) (lf 48933703852101) (lf 2056379) (lf 126459138850916)) (node (node (lf 127005875298467) (lf 972888576092618784) (lf 127005875298467) (lf 127005875298467)) (lf 123709085573325) (lf 3440941) (lf 137999044313114)) (node (node (lf 106114751766673) (lf 8781650069469870669862) (lf 106114751766673) (lf 106114751766673)) (lf 53332287299617) (lf 3424633) (lf 1130534360165761072))) (node (node (node (lf 3288473609) (lf 15570763784) (lf 3288473609) (lf 3288473609)) (lf 105015911309471) (lf 16040902862) (lf 9150449846254446313516)) (node (node (lf 2080595991) (lf 101165002424340) (lf 2080595991) (lf 2080595991)) (lf 630859) (lf 3219847) (lf 138002668584968)) (node (node (lf 10994520702001000833058) (lf 8191147092427720228900) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14497235092) (lf 3522881) (lf 138000520839200)) (node (node (lf 20669939732) (lf 936845484885573680) (lf 20669939732) (lf 20669939732)) (lf 15369789603) (lf 105563585773596) (lf 138002668585028)))) (node (node (node (node (lf 1089541) (lf 693631310173929480) (lf 1089541) (lf 1089541)) (node (lf 105015642742935) (lf 936857586492899398) (lf 105015642742935) (lf 105015642742935)) (lf 128108608643239) (lf 125357211287616)) (node (node (lf 14161240211) (lf 5534689831825006821388) (lf 14161240211) (lf 14161240211)) (lf 4765294659) (lf 8121147495) (lf 9150620988537844842550)) (node (node (lf 2886000675) (lf 999881586957123606) (lf 2886000675) (lf 2886000675)) (lf 1695823) (lf 3244303) (lf 1130534357749841932)) (node (node (lf 130304007577765) (lf 1044957170347261988) (lf 130304007577765) (lf 130304007577765)) (lf 6241738779) (lf 3318163) (lf 1130496976098770982))) (node (node (node (lf 42334217805837) (lf 118753161641992) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439015923739) (lf 999907975236206660) (lf 32439015923739) (lf 32439015923739)) (lf 136904835916005) (lf 1884262)) (node (node (lf 3959676955) (lf 8781316788803793485836) (lf 3959676955) (lf 3959676955)) (lf 113263121064130) (lf 136905775456473) (lf 126456722931776)) (node (node (lf 125905692565667) (lf 999889283538255904) (lf 125905692565667) (lf 125905692565667)) (lf 14966972619) (lf 3244321) (lf 1130494776001740822)) (node (node (lf 4228243499) (lf 1071957877524906022) (lf 4228243499) (lf 4228243499)) (lf 15034212510) (lf 3408241) (lf 1130517867088445482))) (node (node (node (lf 647215) (lf 96761587040264) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 8191291228506517274698) (lf 1564735) (lf 1564735)) (lf 15906676909) (lf 9150593952646429409308)) (node (node (lf 51129505521685) (lf 7969786150348663422988) (lf 51129505521685) (lf 51129505521685)) (lf 119311039013063) (lf 2056381) (lf 137998775795720)) (node (node (lf 15436529831) (lf 828753601907441700) (lf 15436529831) (lf 15436529831)) (lf 123709085556881) (lf 3424565) (lf 1130500273828397082)) (node (node (lf 12886352016) (lf 1044957170749915178) (lf 12886352016) (lf 12886352016)) (lf 141302345441489) (lf 3539321) (lf 138002669437008))) (node (node (node (lf 11879456909) (lf 118753161936904) (lf 11879456909) (lf 11879456909)) (lf 105015844192414) (lf 24696963120) (lf 112161729380396)) (node (node (lf 6375596055) (lf 7674755343157132083220) (lf 6375596055) (lf 6375596055)) (lf 113263389532354) (lf 3449251) (lf 138004682096648)) (node (node (lf 102266125508770) (lf 909828290805055524) (lf 102266125508770) (lf 102266125508770)) (lf 6376071191) (lf 3227973) (lf 138001997414432)) (node (node (lf 34638307680295) (lf 8191246178216592326704) (lf 34638307680295) (lf 34638307680295)) (lf 55531981545509) (lf 1277980) (lf 1130517868967493702))))) (node (node (node (node (node (lf 286739) (lf 1130522267282505802) (lf 286739) (lf 286739)) (node (lf 11437512784544503578662) (lf 1044957171152568368) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 129757943210210) (lf 1409068)) (node (node (lf 1543675923) (lf 999907975236206600) (lf 1543675923) (lf 1543675923)) (lf 106115691421881) (lf 2056439) (lf 136350985551916)) (node (node (lf 12819095703) (lf 6125057705276382412822) (lf 12819095703) (lf 12819095703)) (lf 44535388921925) (lf 3227913) (lf 1130493675819008012)) (node (node (lf 24741897609229) (lf 1071957877390688292) (lf 24741897609229) (lf 24741897609229)) (lf 6510288969) (lf 3260743) (lf 1130494776941264932))) (node (node (node (lf 1409392645) (lf 101165002031112) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 127556906319946) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407143526599) (lf 125357748158536)) (node (node (lf 85771907383428) (lf 6272559594774731063308) (lf 85771907383428) (lf 85771907383428)) (lf 14161600707) (lf 974903) (lf 109963645616186)) (node (node (lf 11476983971) (lf 936833390257373210) (lf 11476983971) (lf 11476983971)) (lf 5302214727) (lf 3227925) (lf 1130496974890811412)) (node (node (lf 6936768500368374268044) (lf 7674638259462424887334) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 794717) (lf 3391845) (lf 1130512369261789222))) (node (node (node (lf 112711552868493) (lf 972867685371379720) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224227824150620029098) (lf 127557308121156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 128108541542600) (lf 8264961085922410414108)) (node (node (lf 102815008776339) (lf 7969687071156861091852) (lf 102815008776339) (lf 102815008776339)) (lf 1646665) (lf 141303956054201) (lf 8486511192379956658252)) (node (node (lf 125355869642884) (lf 108863999754272) (lf 125355869642884) (lf 125355869642884)) (lf 8781650092566125297862) (lf 3522857) (lf 137998776172566)) (node (node (lf 1450033) (lf 7969885243834116915238) (lf 1450033) (lf 1450033)) (lf 53332690051153) (lf 3359091) (lf 1130507971886301232))) (node (node (node (lf 13825720464) (lf 104465953177608) (lf 13825720464) (lf 13825720464)) (node (lf 96111964126363120197550110) (lf 8191327260602071187536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7449927759) (lf 8264961094718503436332)) (node (node (lf 103364630364300) (lf 693635711039127572) (lf 103364630364300) (lf 103364630364300)) (lf 118761216090310) (lf 17249018081) (lf 138000118136840)) (node (node (lf 3288637449) (lf 828755800930730020) (lf 3288637449) (lf 3288637449)) (lf 1008921229322158224) (lf 3244351) (lf 1130514567479771162)) (node (node (lf 12550856883) (lf 936849889374634032) (lf 12550856883) (lf 12550856883)) (lf 140752589619408) (lf 3416479) (lf 1130512370872401982)))) (node (node (node (node (lf 1204357) (lf 1130525566220091472) (lf 1204357) (lf 1204357)) (node (lf 105015777091751) (lf 999903583229689918) (lf 105015777091751) (lf 105015777091751)) (lf 129757943210148) (lf 125356540198966)) (node (node (lf 10403094675) (lf 972891874627551240) (lf 10403094675) (lf 10403094675)) (lf 141300197695665) (lf 2056419) (lf 7527172402059630149686)) (node (node (lf 53330676293661) (lf 828753600967917590) (lf 53330676293661) (lf 53330676293661)) (lf 114912724082829) (lf 3195149) (lf 138001058463756)) (node (node (lf 1351106279510409228) (lf 7969885242734605287460) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 15101272265) (lf 3244369) (lf 1130507971080994852))) (node (node (node (lf 10000375941) (lf 792716001010696200) (lf 10000375941) (lf 10000375941)) (node (lf 16644513974) (lf 999917876880851032) (lf 16644513974) (lf 16644513974)) (lf 135805189808295) (lf 126457528238156)) (node (node (lf 10604437650) (lf 666609715228344332) (lf 10604437650) (lf 10604437650)) (lf 11953832472922519257092) (lf 136356019617974) (lf 125356808634426)) (node (node (lf 8338730055520019054755) (lf 7674638252865355120666) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449731143) (lf 3277079) (lf 1130514567077117972)) (node (node (lf 8707709974640019669132) (lf 101166210383910) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321693) (lf 3359079) (lf 1130534359494672422))) (node (node (node (lf 112711552966797) (lf 91264028819464) (lf 112711552966797) (lf 112711552966797)) (node (lf 9224227823600260169882) (lf 8191264204709729747014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449894955) (lf 7527136358968959959068)) (node (node (lf 102265051635858) (lf 972854491231813644) (lf 102265051635858) (lf 102265051635858)) (lf 48933703852103) (lf 1153058410315055288) (lf 125359358771296)) (node (node (lf 6912598055) (lf 972886377069330464) (lf 6912598055) (lf 6912598055)) (lf 6510223433) (lf 3309867) (lf 1130525562327777302)) (node (node (lf 401453) (lf 1044949473899970598) (lf 401453) (lf 401453)) (lf 53332555800657) (lf 3252619) (lf 1130517867491098672))) (node (node (node (lf 3288473613) (lf 114361557975048) (lf 3288473613) (lf 3288473613)) (lf 106115691405495) (lf 1958118) (lf 102266124582956)) (node (node (lf 2214846487) (lf 891794094777696276) (lf 2214846487) (lf 2214846487)) (lf 1663051) (lf 3162371) (lf 16844881928)) (node (node (lf 3154485291) (lf 7453277329477995986980) (lf 3154485291) (lf 3154485291)) (lf 14564352149) (lf 3408193) (lf 137999715434528)) (node (node (lf 12550824083) (lf 1071957878195994672) (lf 12550824083) (lf 12550824083)) (lf 6913024035) (lf 3539325) (lf 1130525565012131902)))) (node (node (node (node (lf 1597587) (lf 1130534363252768862) (lf 1597587) (lf 1597587)) (node (lf 105015642841255) (lf 118759604551748) (lf 105015642841255) (lf 105015642841255)) (lf 13208400242012121219110) (lf 123157785346106)) (node (node (lf 12013723795) (lf 127557845057544) (lf 12013723795) (lf 12013723795)) (lf 1153027620231119024) (lf 1859763) (lf 112162400469046)) (node (node (lf 10625756967207516225552) (lf 972878684648833046) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1062963875027697804) (lf 3326221) (lf 1130514566540247052)) (node (node (lf 95119232770189) (lf 8191291207615796346916) (lf 95119232770189) (lf 95119232770189)) (lf 136354476007624) (lf 3391835) (lf 1130517866685792292))) (node (node (node (lf 4899020805) (lf 936833390257324040) (lf 4899020805) (lf 4899020805)) (node (lf 34638576115755) (lf 130857454469230) (lf 34638576115755) (lf 34638576115755)) (lf 9076843046387410583718) (lf 1835104)) (node (node (lf 1269787) (lf 7969660049559096819724) (lf 1269787) (lf 1269787)) (lf 12027736546106405347394) (lf 206716307161176) (lf 112163071557696)) (node (node (lf 368677) (lf 8781559990880253329434) (lf 368677) (lf 368677)) (lf 14966989007) (lf 3244315) (lf 1130488178931875862)) (node (node (lf 4228259887) (lf 972878685722574886) (lf 4228259887) (lf 4228259887)) (lf 778271) (lf 3441003) (lf 138000118349866))) (node (node (node (lf 918828892453732493) (lf 127554489204744) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953559213) (lf 8191327255104513048646) (lf 12953559213) (lf 12953559213)) (lf 199018987405354) (lf 8486421093999130017820)) (node (node (lf 18143888236557) (lf 7674593209172499939340) (lf 18143888236557) (lf 18143888236557)) (lf 44535120437257) (lf 3113052) (lf 136354743648356)) (node (node (lf 12215181474) (lf 999910174259494944) (lf 12215181474) (lf 12215181474)) (lf 123709085573321) (lf 3457325) (lf 1130493676758532122)) (node (node (lf 105564995944592) (lf 7674638261661448142890) (lf 105564995944592) (lf 105564995944592)) (lf 12986944728738600517712) (lf 3449251) (lf 138001461477438))) (node (node (node (lf 5435957257) (lf 130854232637448) (lf 5435957257) (lf 5435957257)) (lf 105565935583414) (lf 16040902862) (lf 105564659515436)) (node (node (lf 4228112411) (lf 891813891221798932) (lf 4228112411) (lf 4228112411)) (lf 647243) (lf 3227907) (lf 138003205521416)) (node (node (lf 102815948431523) (lf 1044931881579446308) (lf 102815948431523) (lf 102815948431523)) (lf 1720468) (lf 3547567) (lf 16845832224)) (node (node (lf 169328146415636) (lf 972874282441408560) (lf 169328146415636) (lf 169328146415636)) (lf 15504007363) (lf 123155772080156) (lf 138003608223812)))) (node (node (node (node (lf 872488965) (lf 76967961526280) (lf 872488965) (lf 872488965)) (node (lf 7010591510958326464662) (lf 972886383511928902) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407277777095) (lf 126456722931776)) (node (node (lf 1220629) (lf 5682263784414951669772) (lf 1220629) (lf 1220629)) (lf 5033730115) (lf 991351) (lf 126456051843126)) (node (node (lf 11208532131) (lf 1044957169407737878) (lf 11208532131) (lf 11208532131)) (lf 5436465227) (lf 3260687) (lf 1130485979774369812)) (node (node (lf 103915728511117) (lf 828755801064947750) (lf 103915728511117) (lf 103915728511117)) (lf 6375956507) (lf 3440993) (lf 1130500274633703462))) (node (node (node (lf 9887652997286160605188) (lf 15569518600) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015911276715) (lf 127556636950596) (lf 105015911276715) (lf 105015911276715)) (lf 128108608659657) (lf 2031736)) (node (node (lf 3959644179) (lf 8191029985643268849676) (lf 3959644179) (lf 3959644179)) (lf 1035941177416278210) (lf 136905775456441) (lf 136352327729216)) (node (node (lf 125905692565637) (lf 101166210138144) (lf 125905692565637) (lf 125905692565637)) (lf 16040714443) (lf 3277089) (lf 1130496975025029142)) (node (node (lf 7449468971) (lf 891803990382641190) (lf 7449468971) (lf 7449468971)) (lf 123160269275294) (lf 3441009) (lf 1130525563669954602))) (node (node (node (lf 1216014783430770704) (lf 891809487940616200) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 35738356244535) (lf 1044949476315889738) (lf 35738356244535) (lf 35738356244535)) (lf 15906480301) (lf 123155772080156)) (node (node (lf 51129505521677) (lf 8191147079233580695564) (lf 51129505521677) (lf 51129505521677)) (lf 128107132035271) (lf 2105581) (lf 137999044263944)) (node (node (lf 126456052375714) (lf 7305658340891777351716) (lf 126456052375714) (lf 126456052375714)) (lf 123709085524113) (lf 3473717) (lf 138001058578458)) (node (node (lf 1466419) (lf 855785096081817648) (lf 1466419) (lf 1466419)) (lf 1153045214564909264) (lf 3187075) (lf 138003206307928))) (node (node (node (lf 14026940557) (lf 122052099473416) (lf 14026940557) (lf 14026940557)) (lf 1581121) (lf 24696717360) (lf 123156845821996)) (node (node (lf 6375858207) (lf 7969930269934786052116) (lf 6375858207) (lf 6375858207)) (lf 13826097355) (lf 3482023) (lf 1130484879725854732)) (node (node (lf 12483649698) (lf 936849888569327652) (lf 12483649698) (lf 12483649698)) (lf 5973270551) (lf 3342661) (lf 138002265882656)) (node (node (lf 34638307680279) (lf 1044943977012838448) (lf 34638307680279) (lf 34638307680279)) (lf 195719848542276) (lf 102266124582956) (lf 1130525565549002822))))) (node (node (node (node (node (lf 548883) (lf 1130525565817438282) (lf 548883) (lf 548883)) (node (lf 105015777091763) (lf 8781650074967428808752) (lf 105015777091763) (lf 105015777091763)) (lf 1062977070778040484) (lf 109963377180726)) (node (node (lf 1812111379) (lf 127556636950536) (lf 1812111379) (lf 1812111379)) (lf 106115691389105) (lf 2023651) (lf 102266795671606)) (node (node (lf 14966579351) (lf 6493992586751244533782) (lf 14966579351) (lf 14966579351)) (lf 44535388921869) (lf 3260681) (lf 1130494775330652172)) (node (node (lf 26941055082509) (lf 999889283538518052) (lf 26941055082509) (lf 26941055082509)) (lf 8120967257) (lf 3342663) (lf 1130496975964553252))) (node (node (node (lf 2483134469) (lf 936830091722391560) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 972891881070067792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 127008828350631) (lf 1638472)) (node (node (lf 1237015) (lf 6493920523659648335884) (lf 1237015) (lf 1237015)) (lf 15235342531) (lf 16712130791) (lf 8265060181606887161914)) (node (node (lf 12013854883) (lf 972862187813208090) (lf 12013854883) (lf 12013854883)) (lf 6375989323) (lf 3162391) (lf 1130500273425743892)) (node (node (lf 8707709976289488486564) (lf 7969786164642314584102) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 761933) (lf 3424613) (lf 1130514568285077542))) (node (node (node (lf 95118293049477) (lf 999889283538255880) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150620029082) (lf 127557845057604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 136355080093896) (lf 100066027552796)) (node (node (lf 837756402579759250) (lf 101164465258508) (lf 837756402579759250) (lf 837756402579759250)) (lf 44535120453701) (lf 136904835801273) (lf 123158993305676)) (node (node (lf 1368103) (lf 122058139484192) (lf 1368103) (lf 1368103)) (lf 1712209) (lf 3162411) (lf 1130512368188047382)) (node (node (lf 3288719405) (lf 7674755353052736733222) (lf 3288719405) (lf 3288719405)) (lf 53332690018385) (lf 3391859) (lf 138000521003056))) (node (node (node (lf 1187857) (lf 12348588040) (lf 1187857) (lf 1187857)) (node (lf 11732417495893935505438) (lf 1044953874765119568) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 7449927727) (lf 8412535047308448284716)) (node (node (lf 103364630315148) (lf 7305604288900155785236) (lf 103364630315148) (lf 103364630315148)) (lf 127557309112518) (lf 17249018049) (lf 138000520839176)) (node (node (lf 162730942447652) (lf 7969759141945038684196) (lf 162730942447652) (lf 162730942447652)) (lf 1008921229187940496) (lf 3277119) (lf 1130517866014703642)) (node (node (lf 12282388643) (lf 972878686393663536) (lf 12282388643) (lf 12282388643)) (lf 6913040483) (lf 3441021) (lf 1130514569895690302)))) (node (node (node (node (lf 1335429) (lf 138004280246352) (lf 1335429) (lf 1335429)) (node (lf 105015777091735) (lf 108863999754308) (lf 105015777091735) (lf 105015777091735)) (lf 1892455) (lf 126456051843126)) (node (node (lf 12013707411) (lf 999913472794427400) (lf 12013707411) (lf 12013707411)) (lf 869299194305118384) (lf 2056403) (lf 8265042165009354391606)) (node (node (lf 10625612834976808796176) (lf 7305703369191469744150) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 130306155323533) (lf 3244301) (lf 1130507969470382092)) (node (node (lf 97318390292645) (lf 8191246171619522560036) (lf 97318390292645) (lf 97318390292645)) (lf 16711950553) (lf 3260753) (lf 137999715696676))) (node (node (node (lf 11074117765) (lf 936831191234035720) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261814) (lf 127557845844056) (lf 136352328261814) (lf 136352328261814)) (lf 9076870068535266394310) (lf 1671244)) (node (node (lf 12215050386) (lf 7305577262904345001996) (lf 12215050386) (lf 12215050386)) (lf 97926681079912863791333380) (lf 2039929) (lf 126456320278586)) (node (node (lf 1351717) (lf 101165405077530) (lf 1351717) (lf 1351717)) (lf 7449862223) (lf 3293463) (lf 1130517865612050452)) (node (node (lf 8707709976289488437388) (lf 891813892429758502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241755165) (lf 3457383) (lf 1130500274902138922))) (node (node (node (lf 774704907479523460) (lf 891803990382395400) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953559227) (lf 7969930297422576746566) (lf 12953559227) (lf 12953559227)) (lf 7449698347) (lf 7527172387765978988572)) (node (node (lf 102265185853586) (lf 7674584201973245181964) (lf 102265185853586) (lf 102265185853586)) (lf 44535120453641) (lf 1121531562716496056) (lf 126458870415456)) (node (node (lf 6912663591) (lf 127556636950560) (lf 6912663591) (lf 6912663591)) (lf 101553310987325458780586000) (lf 3375405) (lf 138004279771158)) (node (node (lf 4362477613) (lf 8191327237512327004198) (lf 4362477613) (lf 4362477613)) (lf 53332555800609) (lf 3375481) (lf 1130525564072607792))) (node (node (node (lf 5435957261) (lf 118759604551688) (lf 5435957261) (lf 5435957261)) (lf 106115691405471) (lf 16040902862) (lf 7379562415175108132908)) (node (node (lf 4228128799) (lf 972858889278324756) (lf 4228128799) (lf 4228128799)) (lf 5167996995) (lf 3187075) (lf 138001997414408)) (node (node (lf 3959791659) (lf 7674638258362913259556) (lf 3959791659) (lf 3959791659)) (lf 1769682) (lf 3440961) (lf 137999849668640)) (node (node (lf 837769598262853778) (lf 7674701315354766327856) (lf 837769598262853778) (lf 837769598262853778)) (lf 15504023779) (lf 3383707) (lf 1130534361105285182)))) (node (node (node (node (lf 1597603) (lf 138004683096174) (lf 1597603) (lf 1597603)) (node (lf 105015642841239) (lf 122058139484228) (lf 105015642841239) (lf 105015642841239)) (lf 131407277777123) (lf 1523770)) (node (node (lf 14161207443) (lf 127558247759880) (lf 14161207443) (lf 14161207443)) (lf 1153027620096901296) (lf 1728691) (lf 123157516910646)) (node (node (lf 1335331) (lf 999900282413105174) (lf 1335331) (lf 1335331)) (lf 129756131049612) (lf 3162383) (lf 1130517865075179532)) (node (node (lf 130303739125901) (lf 1044949473765752868) (lf 130303739125901) (lf 130303739125901)) (lf 6376104011) (lf 3440987) (lf 1130525563267301412))) (node (node (node (lf 1188989885118226436) (lf 127553683800072) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 34638576115739) (lf 936857579513495620) (lf 34638576115739) (lf 34638576115739)) (lf 9076870068535266164902) (lf 126459138850916)) (node (node (lf 1946378259) (lf 8191020978444014092300) (lf 1946378259) (lf 1946378259)) (lf 127007083520195) (lf 25233924184) (lf 123158187999296)) (node (node (lf 827429) (lf 1044949473094664218) (lf 827429) (lf 827429)) (lf 16040730831) (lf 3178785) (lf 137998775877654)) (node (node (lf 7449485359) (lf 999900283486847014) (lf 7449485359) (lf 7449485359)) (lf 15034212558) (lf 3457387) (lf 1130512369530224682))) (node (node (node (lf 918828892453707908) (lf 999892582073188360) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953559197) (lf 1044953874094030918) (lf 12953559197) (lf 12953559197)) (lf 199018181902378) (lf 112160655638556)) (node (node (lf 15944730714125) (lf 8191102043237306908684) (lf 15944730714125) (lf 15944730714125)) (lf 48933166948361) (lf 2105595) (lf 136354877866086)) (node (node (lf 15436406946) (lf 999913472794427424) (lf 15436406946) (lf 15436406946)) (lf 123709085556937) (lf 3375413) (lf 1130494776270176282)) (node (node (lf 12886352044) (lf 7969786166841337839658) (lf 12886352044) (lf 12886352044)) (lf 123710025179345) (lf 3473785) (lf 138001998348358))) (node (node (node (lf 3288604689) (lf 108856349327368) (lf 3288604689) (lf 3288604689)) (lf 105565935583390) (lf 7449747505) (lf 109962706092076)) (node (node (lf 6375596059) (lf 936849887495585812) (lf 6375596059) (lf 6375596059)) (lf 614467) (lf 3252619) (lf 138003608223752)) (node (node (lf 11544125602) (lf 101166076166180) (lf 11544125602) (lf 11544125602)) (lf 1769620) (lf 3178821) (lf 138001460477984)) (node (node (lf 20669825044) (lf 999895880608284720) (lf 20669825044) (lf 20669825044)) (lf 15504007331) (lf 125354795368476) (lf 138004682096708)))) (node (node (node (node (lf 1409359877) (lf 999876089398525960) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 999907981276201030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407277777063) (lf 1572928)) (node (node (lf 1243008891726479364) (lf 666609712812425228) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 5033746499) (lf 8121147447) (lf 136351656640566)) (node (node (lf 11476967587) (lf 101165404782618) (lf 11476967587) (lf 11476967587)) (lf 5436465223) (lf 3293455) (lf 137998641659924)) (node (node (lf 130304007577741) (lf 7674611237864660615206) (lf 130304007577741) (lf 130304007577741)) (lf 190221820592202) (lf 3490145) (lf 138001058676774))) (node (node (node (lf 9887797112474236461060) (lf 101166075904008) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015911276699) (lf 127556905418820) (lf 105015911276699) (lf 105015911276699)) (lf 136904835915977) (lf 7527046286976412385308)) (node (node (lf 10404224882845128286226) (lf 828747003226963980) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 126457260597442) (lf 136905775325369) (lf 8265060189303468556360)) (node (node (lf 94569074278532) (lf 936839987327189024) (lf 94569074278532) (lf 94569074278532)) (lf 14966972615) (lf 3227943) (lf 1130500273559961622)) (node (node (lf 4228243495) (lf 936839987327434790) (lf 4228243495) (lf 4228243495)) (lf 123160269275294) (lf 3457393) (lf 138004279935018))) (node (node (node (lf 1302673) (lf 936845484885409800) (lf 1302673) (lf 1302673)) (node (lf 35738356244527) (lf 8191327257303536304202) (lf 35738356244527) (lf 35738356244527)) (lf 130307430383788) (lf 125354795368476)) (node (node (lf 86322065875085) (lf 936849886958714892) (lf 86322065875085) (lf 86322065875085)) (lf 128107668906183) (lf 2105533) (lf 16844587016)) (node (node (lf 3288653861) (lf 7674593222366639472676) (lf 3288653861) (lf 3288653861)) (lf 1008921229322191048) (lf 3522869) (lf 1130507970409906202)) (node (node (lf 450611) (lf 101166881472560) (lf 450611) (lf 450611)) (lf 123709958062288) (lf 3219847) (lf 138003608961118))) (node (node (node (lf 14027202705) (lf 15569813512) (lf 14027202705) (lf 14027202705)) (lf 35738356162593) (lf 974899) (lf 8486529189186280128556)) (node (node (lf 10671579287) (lf 1044949472692011028) (lf 10671579287) (lf 10671579287)) (lf 13691871426) (lf 3383707) (lf 1130485979237498892)) (node (node (lf 1417261) (lf 972878685588357156) (lf 1417261) (lf 1417261)) (lf 7986733127) (lf 3162439) (lf 138002668584992)) (node (node (lf 34638307581975) (lf 7969930285327948841008) (lf 34638307581975) (lf 34638307581975)) (lf 195719848542244) (lf 105564659515436) (lf 138004280164422))))))
set_option maxRecDepth 524288 in
private def p23642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13be27f873b09e62d8c0db805d0a2e146c27784f70a6e14ac5b3876e96d311dc3d44b6796b6134c05581f904ea09f408a83c3076e0ecc3d54b65889e1e9a5b1c329065a2d863d38aad0f492d7e03986e296b7020c0448b5a96bb0e041e087aa96b72be43ab4b5980c609ea5abcaad05fa1c4c18687fa96ab01dc03986de96a707c45a8cac309652d3e07680f30ea52d363d384110ff12d2e2ef850c96931d5c3b28411155a1d8a540c48309aa2a042e24b47805e013a5a2c0eb01aa017401f8b438a2e17742854af389a61aba2c3c33115e51486194832d0ff113e62c3805d09f214825a0c51b00b92cfe2e68582967b136c26b84d309221214111829704e92cee20882b4966b004c0be4b2b86520cb4593c7cb155a1f2258dcaad0ff91f0e29580aa89ff13cc27f8b1b09b6135c26987c3052e09d413b81f9043603a4084810116551f0e27984ff16361f0a592c33100c92c6e58b8af509a6083413d815500c604240808017023a0c045938b1b089e2c943c94acb873a1ef227fcacb023a2ca427984db09ae134c27f80e902120414080829704ea07e459a4b3996660172598cb3100b92cde2e6852a966b2cac3e14b338a56173428d4b2b8e821ba40db80730eba2cac0448b318a3a2a8c05544ff89b6135c26984fe965f11dc3794b2388ee1d9a58fc0f301ee1d32565c4db09ae134c58f8aca964317742934b1f9642136c26c84fb034e13cc02f80e90212040459181bd165e05541068b1e965f1e243aa876d0f2e01dc1978b0101a2034c027802d0e412cb602e8ae995d21402595c7df065e0172594c20d02a92c8e0aa820d0f612c8627d84f30026005c57c8b2100c604241808b1b00262be45918b25164f1d6c3e7839d0f952c960b2844f0de12c8e3aa8797073a1e4a590c4d304f608343c58b1f8f8605943744b1d889e1d223c7c78f0dc20b2c3c84b1b8eb21ef4577c39d0f7113ee2698b1c89e7136c26c84d309f613cc5778b1b034e2c76092817c96372bbc57b87e0963309f40874af789a60a1c106827495df13cc3cc87ad02c21bea56fc27d03f209d2565c27b04ee083414b44f389e613ec0cc87d315962b7c3d64acb823a2b2c0aa452981e602aa279c71b0f0601ac58c87c116362bdc0848105020220543a8876b01aa02245718aef15fe01740dc87ad02aa07e4055852909e614cc0b880be95ef13ec58b84d315ed2c6e27d8b1709a62c6c57bcaf704ed2c6e0098af90ed6005c58d4b1989a605f4009801715f21dac58c82771637018c0848301102a0e744054b1989f62bdc58bc4db09b2134c0d58b15835e2c4e08f817c96230c0c556830d10021fdc40882c716162054587c33b07812c362ee857e96170c7c07b8b0980ba145c277858907660d3a583c5df0a3113ee27d87e0960b14dc0884b0389a609dc032827d0636043c02e8afd95d214da57dc4d3019513ee26984fb0fa60a1c13b8add80be075227dcaf50f8213ec0c0879903061c6c01787830df62bf4068804f15f62b7257ec07715de06c457e8109102a2b8c580c05d15ff145c27785370766044257ec4d304f62bee10681630f592be60808ace89f72bec3f082870fa62be427d84d302821e640af87ad041a09ea57dcaf909a609da57cc109020a040440a87510ed60e744058aad0702200257bc2870fc12bd6269817895e70c3417e45b38bca16ca578c07b03b105162698aea82830504007814495df03a426980eb01da1dac575875095db0f0440a4aeb8126033a574c5dd0a2d2b9e06880d301aa1ccc38d8ae5805a013a571c32b064e2b864008aad10152b7e0b186fa95bb134c56dc05f04f52b6608e815489f7205c27d8ad3098e1f822dfc11d02ad13ee40b84fb0d0913f627e85be89f7127427d44ff852e09da27dcad3070612c42e984fb0b7a173c27f8ad90cee11ec23c8adb0d061bec16781631002108c3d64adb8b5a19dc1f582b308252b661c1843d0df61a0c24d83eb0962173c2e984ff09f616b42de841502c611ea56bc01115ab005c09f45e18bc21352569c48f06dd18061c4860095a30d1c1884acf89a6033a566c33f07812b2e10687e09593018c13b4129824e04a424c4ac787222b1621f84c8958717442acc5e50ab12b062e984fb157f15bc1404a9d8952139c11484cc8ac317bc2b04a8d874a0744546455b83e6135454e855a8b93172424145938bde164a55ec4830b2e17542e44abb89a6091c12481eb02ed2ae62ea855a956f11641884ab5871e1394264436789620f542e985d50b390d7e1af806106cd2ace090811f154d2ac65538aaf823e05da17cc2a305f12ab619c8aab85460c02268c4e509a12aa605280130285092e269825104952a9e269824a8773017c03083b88ac717742b14aa584aa138a551c5b90a592a8615e8a9f8832108424c4a9d8baa179a091c1210246126254dc33905752a6637b8a9786760c0254ac4c9094e0b0a549c34300c92a4625384ce85f30ce417c43bb8de20e7437b43b78776018c1db4a8f866a0ef2546c4d50502178c2f2856c951711742478a8984b2138a543c25709c52a161d382f3073e2a0e26a8593150317bc2f04a7f89660ffc2e885a58bca169253ec48f14f711742714a79892e122407f8101044129de1aa835d00c929d604d80c8896b127c25a4a7386d20dac00c4a71839e11f2537c3a507660e7a536c1cf0311) (q (ReplayFast.packedGroup 6 0xc9419487fd102a204e21584748fff1ffc08181f905e21eac27d87bd00c6055440980170a3e0c0440a8c37889e201a3ffc2f1020203a426987ff17ea1e843b78b61186a30cc3cd8af502fa05fc009811f019a1e140688c370bbe143401e8707180205943ce4c378a3214e402e8261021d30ce178806318661e9c2278bfc986b007400f870717221c8a619c2f102ba2ab41c087a49863070c3e04bcd889e2f32615c793155a0e043c84b8389f62b643c347ff8ffe07e40ae806302aa056c00b83011012108c1c087f88fff13ec0fc815d0ffe113c0ad87bf08462e0a3ffc1f902ba056c1c0874f1002108c40b474f8856147c3ff415d85e2040c080814501d21cec39b87430e9a13ec0388c1f0e7a06ec02e851b0b9a160c61581f902ba1d24227874f0ea105760318aad06021d1c00b829902ba1d142078c2f85960ad2616c40f02ad1d3e28f874e98570514081874d183e04043a182f10e7613ec39e81bb0e6e01c4074805d0a3a16e42b38c2b0e7e09fc1344c2b828a040c3a68c1f02021d0c178873b09f61cf40dd873700e203a402e851d0b72159c074805f184709a458cc27d03b5147e0318469883e11d2178c103020205140748491090a134c0a38227184611a439b87430e9a01c40df8c1f0a3e2c6402e86ff0a2e146400e85dd0bbe142c27881610e722fb439e811b05e20334068803d02de1a1a28fc14508d2058c39f44698a3e11a460ac07116aa1dca234c51f1846040c074806302c605843e787730f1230542344c27865e2b8a60ac5b91775304e3be8aad0ef52eee29e852d01d2134c05580830766033406881108a3f017c0ed81611776308c08180e900c6134c13e8c27037e304c60a87870f2e05f408b851e982b040c5f687bd17da03a403184710f820cbc60a4c298ee22fb43b64bbb80be01c4034876d17761c0a609c1bf1846040c0748063182611a260ec0e909a63072613cc2302060404074806309a61ddc3c6807117da1ecc23485b90a5a14f460ec0ab021e020c60e4c23820604040318c2303fe1fb40b181610f8a1e345f687b308e21fbc22787e7155a30961c087e495fb017457e8114984704040a28c2302c62eb2611c14516321bfc00e81030e9a307c0808743037e1cdc03880e900ba14642ef84f10a2e177429b850b00be134c0a482f1019a0344087803d184309f40bf81d485e3051439b8063002a020c046830100161c743a482f101b200fa58cc14502061d3460f81010e8606fc39b807101d2017428b85dd0a6e2e440b0873916322d1a60fc32706561d245568746983b03440664bad8f8a07fc39f4b1981a2051407487390e6e2c645d64c1b81d2017c26d84d9035a1db458c81d488d306e408d851d0a8201740a8840f08d211d457188149833134c5c940f3811203cc11c81ff017e2f8c59b8534960f002c02e8b0709e115362cd854c8f13134c3c48b130f5d305e0458c0c8a3f09a42b285690b9a166c29f851f02a20174207832f08e62b8a60ac05d0a3a304e2dc856704d1302e605876a97db047c5f64c11865e11c45714c0f86021e4a606c1070159302e11c87c098130c043e5457b8b9a15ea603c11f0355301603d8c010f3606ec3d08c03850e076a600c4d3032205e25ffc31b16c62ff623887ac97f72d0c02e4bf9805e065408f813e97ef146402e4bf580e21dba5f9c087010a1d5c0a2873a97e31ebc11c87c497df034406a8b470e192fb6269818f02f52fae1068292965304745944be9847202fa5f3c06917cd1c8600e801f0e421bf45a3872697cf00f401b8be596be143a5f1c08901552f8611c817297bf0e941d983a097bb0ecc3664bdb89a62f225ecc4710fa52f5e567808d01cd2f560e5828297a7136c269800d006200bc07380cc97a3069c0d68bcf80f6076a5e6c4710f05148e29385dd0a46027a5e5c07101da043c0558b370a752f260808276978f017c0ed4bc58b2215ac28a45138a9a166c2894bc38eaa2f0603d819903a92d1e03d8199168d2efe2e9856e977b0f0c1db4bbb833207625dcc4b3176f13542e885e50bc5150e2e08542976b0b3c574c05d15d200da5d9c08b015d2ec62388750975b136c02f8bad03a92ebe269828704e92eb60cc80e6975713bc3ce45958bca16525d4c2dd06c12e9e0e882808ba717542e94ba58a3e01725d1c75f028a1d0a5d0c1450eb92e7e0f081f2973b0c043f34b9b82fa1eca5ccc2870eb911ae207846a972f07840f84b958fce0ca43f74b93820209ea0a2c0ff02892e462698b908e53134c00e801f0e1e1ca45c8c08d01be03325c7c33708e12e363ac844f0ec90eee1dd86dc97170d2c179880297130d0c23847418fbe0e043a04b87836206cc3cd4b858f7a2e0e1c087b697032de413d4b6186560c9c5b0420f89a6083a5bfc1650f092df60468af896f7017c5724b7980c611c25bbc31b08e12dd63be80ed0e912d3e5a7873501d61cda5b9c0e90ee203ac0768759028a1cf258bc1c5162d151e2ee854696d704241e04b1789e613bc0b184ff16d61b9458b81cd091a121422786f109ee2ab420884390d052c5e58b844f0de2161c5974b6b89a605e458b819516d52dc63dc8aad0f6d2dbe17e8b570606007401f4b6d81561cf25b5c15f02c61b825b3c53b16bf173428244f78de22ab437744ef89a613bc107c105041e09ea277c4ff16be1cec27780ed0edd) (ReplayFast.packedGroup 6 0x3cc0a7868681e7029c083873b02c61cfc5bc815d0e6a04243a181610e722fb439e823909a61abc24684850ea210e42278aad0e91029e2488485014e03cc0a4852704b6089c2e3470d86520cb460945c782ba1d4c0b0816303fe134c3b98c2904721a1a293c0f30eee03cc0a4805f02c61dd460187728a2304243bb44ef8bca171c241425f82fe05ca0a5c5cd0a562f8a0a4c76f01e703cc29381490296097c0fc8baf0f3d097e0a580f30a4e052408487ab16c22d6c0ae875700e203a40318be3179614b406a85b90e0e1474600805d0f3606f45fe414b8a4e03cc0a480a700c61e7459e847109dd0526084807102ba03a4031825f0a221c3429d853d0b9a16e427a851d0e46058c0a581490eb61f3c044805d00160c9c14c8c088e4701c40748063003a058c0a587cf00ba0e04190832716ae1f2a386c0e900e20454288810902c60ecc3e746a3806202922a0c17f16f5144612f81f902122ebc3ef851102c21e2a288c15d0eba01c4074806317da2fbc3d8810f15fe06e429e805d0b720c84193832b0a222dbc3ec425f82ba058c12f875b0eba0a1c3f8425f81d2058c038808917c62f2c29680d101aa16e43f8851d0a82058412f82870e1a2d1c3c5452781e601c40ae80e90d461c8c0b18b910ebe1f140448be31796149c06880d50bba1fac3878501006e2d1c010878c97231c8c351816102c6029c2488485044e03cc0ae8063091a2e443ad875517da1d64238876b171a113c5568b4908721a725c8c0e9037e02245f18bcb0a5617342b280b904c91c8e35180a702ba042c07980e90eae1e840448be317362f2c295870701a2034c2e687230aca2dec5dd879b03761e1611c82648d47029c0ae810b01e601c45c887570f422e6c3838bc101a2034c3918b7b17761e140ae87570f421e6c11c84db09ae134c14986a2977730040ca8bba97832e6c383815d0eae01c407484d30e3e08e43cd817d1802047c5ddcb7f0f392e6e0ae875701e601c407484d301aa043c38f853d047216e43cd851102f205fc5b1c01d00791e16074806318022d1c3cd8785037608e408c871f01a61c8c5bd817f02e611c42a487ad0bbe2d8c5fb471f81122b5405f40f389a609f407981f904ea1c7c5c8c1ff0fd62e440ae875f011201c40318bbb006e14042ee84ed00160a641808b9b0fcd2eee01187e2973701c401b85010bba13b4005829d0fc52e46269811702362e6a3f5c0a702ba042c1db8b910fd20f5c3f582d70fc52e4616a87e295ab14cc2ef85390fff2ef4088471f84fa134c07981f904ea1e840eac25d0c2d03ce13e807102ba03a402f80f30fe21d5c5f185270a5a17742dc850b0a3a2ffc02e87ff0f0a00840b2879d0f3e0754602817f0e3e1c1a3ffc15d0eae09f4038805f03921e745a381d50e0e05fc3f9c01d0e3d1fc60ae805f02c61fc40ed875a8fe303a40b1807117c614b42dc851d0a822f1c0b0825e8e3f035401e45358f822fb43cc425f81d2018c3c4811b037201740a88b2b081e11d43e940f384fa097c26d815d01ca03a43f88be302c2058c29585cd0a6a0224068871f017e0e7407987890f9e05ac0848bf081e730045e087970f0e0424079878c8fe305740b181610fe11c7e068807102ba03a438f85b90a5a14f45f181110eca0f0c55683b70f1f1d8c1c087688e3f01c4283878f0e3d1fc65e1875a8f1f147426d815d01ca01c4074806309a6008c3c78aad05fa161c02687f10fe605e418f87b5037201723c7c0210f26058c3c7471f89b6057407280e3006e058c0b0871f0f261e3e5e087ca8e3f00b40318aad05fa0c043c7804d15a9097e26d815d01ca034403880e90eae02245f185270a5a14ac2ee85b90b9a140428e8535017e097c3d38aad0b0e1e943d487a3059e0bc6011803684bf03a41ce87ab02121e8412f82f500b9057607484d30202040c178815d0ffe1c7c5fa87a10f561dbc61a8c330f362bd40be817f002603340688b9104fe1e745dd8c010b721c1c288803c972330d45fa810f179614f45f985b90e4614445c8803d0e0d1c7e0318c3b182213ec3ff815d020203a45e987b30ee201c45f3805d0a361c7c2e680010f852f9e27d8063038611c43e0471f82ba13ec3b8807102021ecc61d87ff01d2017c26985170a3617742e6850b0a6e14ac0558c1d010609f413f80cd0f5e03440ea871f02fe00f25e9cbe70ffe057408080e917a600043948b39815606ec59c4bd397ce30ec3ff815d020203a42698bd3019a004c04180ab0a5a16e428e805d037606f40ab87ef085630925f3c06918352f4e5e98c1502022f4c61e80d118761ffc074805d0a3a1c7c2dc8be70ace060c0b7826b0f8930f60dd81b10f892f4e61d810101d2018c5e98c1b0e3e01740dd81bd08e21fba38fc7ff02ba03a428d851d0b9a16e429580ab010a2eec3818b910e3d306e031807100ea1dfc3818587179b2f343be4bd381a213ec074803900d22f9c0bf816d030a017428b85dd0a6e306c08e8bd3027d2f9e0348c3b02ba04040748063007a2f9c28682c50bbe146402e8381037606f43f287ef08560b0261dc4fb0ffe0574081810101d2017c26987ed0f021ef403881bb1876017428b851b0bba173428585370a563074055827d04fe020c00080850f9e033439881d501a22e440bf803d0e3130ee08180631872201c55687fd065a11c440a4c3980c6))) (q (ReplayFast.packedGroup 6 0x14642ef85490296071405c87eb0e5e1c4400180210e421e1c382854102e51c46098800109f61f440748b790fea017428b85dd0a02135c38883e3020e2d6c3bc877f16c30b3c01b47798752034c3bc871c96b704c426b871107c6041c00084fb16f21fd43e880e900ba14642ef85490172052c28e85b90ace1fac39783a901a21de43984b3b86060d3a3bcc131000213ec3e880e916f21fd402e851b0b9a14ac28b85dd0a022f8c01b82cf10221eec22681fc8e230edc38847318e7a1bfc39c8b7b04bf046412f472f81aa1dc43b68119030a05ca388c15d026202e4068825b02161de406980d50e22134c397873115c70f2c35547118116029400084fb16f21fd43e8814b01d2017c016870916761c423bcc00109f62de43fa87d1029603a402f877116761de23f5c00109f61fd4074805f023a2d82098c00109f61f440748b790fea017428d85cd0a56145c2ee85370fd62bbc5ad87b90ee22b8c09887f715952a061bf8a8082630a7c28c85df09e2145c2ee85770296000427d805f01a2034c5a387250f0e00b401080510f6a0c0c16582af016e04c40054b5b96f21fac577800109f61f4407487f500ba14642ef854904722dbc0b9817f16b52dbe5bc87eb15de08e400084fb0fa203a43fa805d0a3a16e42b3814b00be045c27d87f516c305540fc8b1904c92d6e0a58b3d80be076259dc05d0a3a16e42b3851b0b9a160c28c85df0a920b2c14d82b5081e055c0ad811703f205cc610826496570e7458dc3810e912bbe00084fb02ba2b9e5c6876a8fef057400084fb0eb203a43fb4ae3800213ec3b8815d0eb203a438480d5073a1ef43fbc1070e7a2f8c38f825d021d1fd60dd8c308fd71f445bc800109f603a403182fd0602161c18187eb0f821ed40e187e100b91fae3e8815d000203a40dd805d0fc21d84388801d168a1de23f0c51b0b9a160c14c8017059630b415a47d583f205523e8cb790562000427d815d01d20cb4195831f0a421dac3e084f3102a20442c387ef020e1c6c11c87830ea2035438f478b95ee1f7a393cb5f0b19052e000814b0e4e1f1427f851f0fa11c9e0a580630e4e2cac5ec4727800213ec0a587af037603a402e851d0b72159c28d85cd0a5605740a5875b000213ec3d7823901d2018c26d84d90ee61e2c3e781070e7e0224055871f03f2034406980d50e4e1c2c56c81a716f51e2e27d87af037608e4135839d03f21f2c1808203802e05520a5c06308e2052c3c1815d0002052c27f84fb014e1ddc3b8870d0ea608e40a5800101d2017428e85b90ace09ac0fc84fb09b613642698ad90eda069c0c0866c83fb080c0fe8a808acb2ab44034201800213ec3d98063004204640058299089e2e720a5c1d10002018c23884ff09ae136c14981cd09f6029c0ae84d909a608043c5876b0f8215fc0d3811d000213ec0ae8c0b0ed603a40aa87e103f208441328751029615923e1c5cd0f851e2e000806302ca1e2c0aa8b83002e04742278c0e8f1703a4231805d0a3a16e42b381f904d108060ae800101d21d7c3f7846300ba059428d878d0402173456c87430a5607e45f145218a422004192880a8f13145c02e466b8b0e1f9a2bfc27f047219aa100c78d0faa084456c40a7987a06d43d9400180c611c40538105000203ce07981c103861e82079c7ad037e1fba000c57f014e041407984d304021eb43c187ef102a00043e0817d023e05843cc400182ba1dac0748ae300ba14642ef85490a66018c02f8239023605cc0bf8ae7017e00041ce880b155a0bf44008303168a1fdc38d82cb0b0e2c2c40842018afe03cc10087ab0f120ca41968b1b100d1e263c487bd01d2018c02e851b0b9a160c2278807155a0c043fe8299082230bc3fa478989a605f4391c11f02c21e5a100c57f01d20cbc3c5820115de017428d85cd0b061c8c3f5816302c21e22577c15d0fe508063c5815d04021fce3ab81630eb51e2e197857f02ba03a4031878b0eae1fcc3ac8b8d00ba113c55683010a362d243b182990b9a1d842c18c2e8fe705743f8cbed02c21d523c5c2010f161dbc0b08c288f170cbc2bf80e900ba146c2e6858304021c8c3c587eb873a1e9a3c5c32f01d2017428b85dd0a16134c577817918022fb40bf81610fe61c12391c06309a60bb41808017053205f43da879b0f162dc2100c32f0afe03a402e851d0b72159c28d85cd0b06145c2ee850b014e0414031848d090a080455682fd060210e418182990e460d1c2c387eb15fe1fc438980d516dd2bfe3d187070046035401f47f188220ad401a82cb168a1c423f5c76f0ef61de43c5c411185d1c8e03180a7020a0cbc074805d0a3a16e42b3820106020a64556851b0b9a160c391876f0efe1dec1678b3a8e4703cc05384d707c6018c082832f01d2017428e85b90ace080417e8303155a145c2ee85890a16134c391823904ce1abc355810d07962dbc20887a88e471fa43f283cb059e0d3a100c0e90402171e1ce87e6840308e4135839d073211343d381fb840207ec540457f80e201cc03480750f061dcc381877f1802161c3b88149889e1df2053c0a700c62ec4053873b01e61d3460f815d0e6a0524293c39d0e9105260318aad05fa0c043a38303053210443a2802305960ad42bf85dd0aee0ab2079c0a702ba124424284d30212041c11387430e6a1cec0b181610e7e1ce45f6873d0472) (q (ReplayFast.packedGroup 6 0xa1c3ef458583f2201c18e80750b0616142e685b90a3614b402e81b90f5604c610d8be302611c3e05e83410ffa0b3c14f831d00ea03d437f87bd0376017428d85cd0b061c3615a870b881e11b237fc4d30e4519ae03980690e15152e2c182b505961e8c0b187c68a670bf418186fe817b11c405e839d06820cf43fc870d165502f65c7871d0a9606ec387839d01ee02f40988803011201d4190805d0a32146c2ef85cd0a6615242c180bf08e2200c190806106821fe416780090cd605ca387cb8f0e1d15fe3e587b904b6136c26b84d909a601f43be82930e2a06ac0c1857e8e1f02f42a581bb0e3a11c41ce880300ea03dc190805d0a3617342c185190bbe1524299800100c20d043fc82cf001205cc33580bf010602b2004c1170012046c15a8c2d0f4d19ae06884d902fe19ac18880548cd7136426983150e2a00ec354454b873a171c387866b16e102f605c80bd0e3e152c3a6800109a61cbc3f6827b04ee07e413e8bcb0f01152e38e854a8e870604302474187021cf22a5c54b073a1c7c05e80b90002134c09887e704f609dc0fc827d17961df238fc71f0e5e1fb4398c20f0fbd1cbe26982390f7a1c8e27d817d0e461eaa38fc54b073a1c3438ec33d08e11c363f3820f0fb1152e1ce84d304721c3400284fb02fa047c2a5870f89a605f400b833d0601152e2a587a68e1b08e4335cb8f073a000426c84d30b8e0cf417e83010606005c18c80390cd61bfc0be80028dff01d41678b0a8cd7134c0da806502fa01ec3d745c789a61ee42b2c4fb02fa1e9c08f854b82c21e4a293c81507021d42282c7190b0e203227ac71b0b0e2042100cb2b100d05763f687e90e1e0e7433540038f7a1c243dd839d0b0e1ee2000c00300e201a438180750efe161c3be800109f61dc45bc810b889e1e0a001c00102ba018c001810b0ec62ab44098aee82972bdc3d841318a4e1d32085c003000203a4031810b0212041c098854b0a0a08040a58aad10262e5411c85650e3e13d22b2c75106521d220a5c1070212000c00084fb01d21dec56a814a840313ec3db88130401152e2a581bb037a1f9440987ee8a9713ec3d987b710261fd2282c1310216041c0848003000213ec074806300ba14642ef853302962ab440985050a9602fc0448b1d0ea1152e08581310a0a145c2ee853701d208e43ba45058a36173429585170bba14dc084800109f61ecc3fb877082971d1c3db87e501122fa2098c13116f2052c27ac70d0f05052e00084fb0006080402d80b7017203440a5806301a603542b2832306522d5c39687150ff22d1c5bd879302fe008408c81730a96173427a8505001600dc14c82c50575159617a8ae084032dc419487c08263042c084800109f604c4100825f8fea1e5a100c10b020e04c405c8003029603a402e85190a36177c2e685490a56080412f8aad0aca05260a487828acb0ea405c80d1020e0424001814b000213ec07480d301aa15945f185c7089a113c0fe87e68b8f1fbc570845103f9159638e86ff168e1cc212fc0d10ef6034c06a872b0e262d1c5bd825f0f21080600084fb01d2017428d85cd0a56000c3db873d17c607e40ad84230f7d04c6001800100c61d3c23a410b8006057400084fb01d2134c00285650402042c39784f3037a017428b851b0bba173429b852b0262171c3a687770f01171e098800109f6000c002815d0402042c39784f3037a1594074839d0b8e2ab4580877c8b8f000c0748b010ef504c60ae800109f6000c002820102161cbc27981310b8e1ff2098c0b901a2057400084fb0296000c2b280e9000a0804085872f09e606f402e85190bbe15241ce8741155a1df43a480d301aa1cb438a8b4716f605fc0984741873a02e403184d709a61dec3fc80d516ae0ecc1a383e30d551cbe0a5800102ba042c57b800300c6204c3eb456580c611c461387fd18721592100c00109f6000c00281050401171e5568c3684030804288c23909a6185a100c7e50fda2ab42e3400595962dc2001c15d000213ec0748b790fa2000c3b58759000a06f402e40038ef21d0400180e904021cbc08485110e3e1d0a397c7410fa22de4074872f0f1a0172397c745040302dc10081090e5d1de605c874100061f445bc800109f603a43bc805d0f1a04243cbc7b3037a1fba3c6c00109f6057408584f3037a1cf43c3c3810f791de600180e90a2e177429b87450eeb1ffc28847458a36173429585170bba14dc3a0814b0002057407484d302162bdc3ba87450eef043c56f8be28e8b1d043e8800100c61d341ce874906021f843a2474180062de400084fb020a1ecc3f78741089e1f9a3a0c00109f61f44074800316f21fbc3d981bd00ba018c18087e10fc51cbe10081050296000457b87408403034400187d116f2052c00084fb01d21ecc3f78777037a035402e870f0a322d1c2ef878d09e20802001c7d116f2000427d80e90fea017400180048e4307e4135413182e604643cc8797089e30aa002c7d116f200040ae806315de0c043f08760800704c4001800109f61f440748b790fea017428c85df0a9214cc0a5805f047202fc002817302fe0762098c0030262000427d87d101d22de43fa805d0a36173429585170bba162429b80630f761dc416787f70f7a0e741e587b90e230d3c2a0c30305f9000e068800109f61f440748b790fea017428e85b90ace) (ReplayFast.packedGroup 6 0xa8615087ba8a9700041e041fb89f6070c03083350f761c3420781fa8a2308040e180f500061444002854b0cc119ae56687f88cc3000c3308001159a1e92330c001159a19822a5c1c301ea14d42a0c7a702c61f2a29ac5350f3a134c0be811f16fd14d602e851b0b9a160c00084110e1a0f0419a80b782c61f32002c05d000600042698bed180205e40be817f022e001456687f90a32177c27885170bba142c3c88713004202da002c05d0a32177c27885170bba142c29a802102c21e9c383829f000914d628c85df09e2145c2ee850b0f261c1414f801d000b001401e4511838603d402e851b0b9a160c00087b90f3613d4282cacd0f6d13d600084110e1a1eec177c3350781080600181130401099e566852084031f0427d87ad0402058c3e942018f8213ec3d681610a6905760ae87f9063a2e3c3fd415d864a0c7c5c78802826306d40df879c8227000405ec3430781000e05e8003026213d410087ed05de0574089420184ce03d411c820084cf01a403a8504840320540de8aad0ffa0cb402e85170bba142c13387cf08ee20342c3833104021c62133caad102a1ff419681bd00ba146c2e685830a7e144428e85b90ace0004107880d04ce1614207872102b5099e14c830100c2099a288c815037a1ff400087ab023610440a881f903fe02c43a644f580061bfc3de4131817a000c40a88070dfe04c2177c7ab0f1613fa0aec00109a61c5413b4131889e1ef2089c1630f9d02de226803d05de001605b800a800702f4000813100060014288811300e201a403a815d09ea13fa089c003017a04c400285110a6606f461380f700ba145c2ee850b022613fc3e284770fd2152c0ae420183061502089c0bd184e03dc0018131000a144429981bd00ba146c2e685830a2e17742c48001041e044c1008001041e2ab426b84d30cd608ee230857e8227000410780f7037a0e6405c823b022608063f48af70fb5044e02e85170bba14dc55680010226118402e851b0b9a160c100457f859e161414c83b316760bfa2a5c183066215062a0844c800b04c40008005046f01c40398075046e13d6107877e800b000c05e80050a6606f42428131155a123421c8c2701ee017428b851b0bba1734285853f0afe1c3c39784f50b0e0cc417e830106060a642a5841115fe1dba397cc2701ee14cc0de805d0a3617342c1839909a61cbc20886af04760802397c7a117561e7a387c7a50cc3058c3e4457f817a309c07b8003000a14cc0de805d0a36173429f848502622ab424684390002134c107870f0afe1982335c77b07c62b8a2bfc0f7037a01741cc80b9047619ac2bf471b8fca09dc14387d68e1f13d43fd466b8a2e177429b80010cd6044e08983cb0ef515fe00084d30f4215fc13b466b8a3617342c18411040113d60de800109a61ea43f4811b082209ec0fc81508227134c3f2827704fa044c3bd4005817a12140988aad091a10e400180f709a608e4330800484d701ec18c4005800a01a403a84f4800b1eb40dd8485155a123421c8c2700ba14742dc85670009083e198804380fe0192002c4d30d5e053c13540038002134c001804309f600143d9827b04361d02021c20f017a000c2998043026115fe143879e8087134c0be801705fe0c041988179090a2ab42468439008514ce27987ee841f000c0988aad0f662e1439e820f0f6108de33585870f99010e26c84d306320134387857e800704c405e8c2701ee000c02184fb000a1fd402e823706621ed43f08300846f13ec3fa83990f7608dc0308532846f13ec3dd8c2701ee1fd402e851d0b72159c3e082370542099e27d87f51632099a11bc4fb0f76309c07b87f500ba14742dc85670a3617342c187c1046e080420781fb054311dc3d741fb82b607e461140038002019c039806900ea000c03283310f9a300438b4043817a096c079848502622ab42468439184e03dc269805d0a2e177428581fb054205e40be8017023e0bfc021870f8172198623086ae889b00740204043860605fc02e85170bba142c242848d0872010c226804d0aff1184330444d8e0e058438242a1817a309c07b825b01e6017428d85cd0b06145c2ee850b090a04c4556848d08720e6426980050f36104435780b9046e08043dd8003066200742a0803e840316141508a8083f7000426987c102f205f40bf8017023e0bfc3cc830316220084020871a8263113405e839d10160e6461380f70002134c38787b9037a08042bf87e704f607e438f805d0a3614742e685b90a56159c09881fa8aff019403f857e840302f41ce880b0e1e1ee40de8c2701ee080402e871f80e21df2100c0bd073a1c3c3dc844d01ee0004269851b0b9a14ac10087e704f609dc0fc871f02621e9a100c51d0b72159c19987f9101606f407b823904d608040fc80b08acb01840ed444d873a200c03a80bd10160e6461380f70002134c2b287b9037a017428d851d0b9a16e4295856703f611343f3827b03f204c2226c23908991c8e23b87ca889b200c26b84d307c62b8c3be41fb8002134c3d381fb0fce1c7c13b41fb8f4e06f407b823904d611340fd471f82c61f6414387ca8e1f0e742b2c4d30ac902f638e8b8f017a11c2386c31d053e161616782b4817b02f4403880d06821ff438787ed0dfe1ef42c28731163d1616269800104f60b3c05e8807053e0c742c2870c8e2b)))) (q (q (ReplayFast.packedGroup 6 0x1d8a100c0030002134c19a820106761d9c40180cf089e004c0be87ba829308ec00180010292083c3b38715101905260018703017603cc0008491090a134c1a28145019e089c009808302fa1cac0388149090a123415884390e321c5a1a2c0030ed61d5c3f88b8c84770c6c05d80030002134c03a823b0a921c0c38784fb0fea15fc0a280cf0026020c0ab8345155a1d1c3a2c05d0e83055428d81f90f850d1627d8347068a108c3df8817089e2022387c0030476152438180bb01e61d022a4c0010a922b3419d870f089e1fe23a0c07506360004269857f028a033c009808302fa1cac55687a50e8e1cc60ff8b308e570c6c395805d0a361734295872f089e1e9c39087488e5f1d4439087ac8e570c6c3cd873d03fe01745998b6c8aff01d418d800309a61d8c3b58aad171a1d945f68c0102f21d54380817f00ba00841838b43008108ee05d800109a608ec0a280cf002602340be87f50b16055c207857f06761c8c38dc2cf00ea0c6c27c872d003e2ba22bfc0bb0476162c2698001019e004c0ab815503f2103c1a382b1068a000c38184d3000208ec067801302fa1fd4041814500ea0c6c02e85170a3617742e685890b0614ac2bf80ab0e99162e2698001019e004c0be8083028a124424282270e360cec2c5872381f21d443a48709889e1cf22c5c7f500ea0c6c384871900ba146c2e6852b0b1610443a8872183fe02aa384c2b1090a123421c8075063613e43d387090e911c6e0a28491090a089c15884d30002033c009817d002a0d1c18d80030e060d1417f83030e360ac4242848d087220543d5874d08221c2238dc7f5059e01d458447198f8210443cd47178f361cf4384c1ff0d3908ee03a831b00061dac0e1870909f62e3419d87030ed2017428b851b0bba17342c4858304751c26001876b0eae1c5c5c6833b0e111c5e00187f08e13000c3b5875708220ac40e18075068e0c6c38183450ed2017428b851b0bba17342c485830afd171e17b866a8177000c00084db09a602ec3af8afb019e023438c800317460d0c1a08c250fd9146657d80cf011a1c6205dcb8f05ee02ec23842f780e201d43bf40bb80060d0c3818341067a0c6c2e381bb171e017428d85cd0a560bdc384851901751c26001800109a61d8c0a280cf0e8e004c04187d501551466001870885ef171c0dd800306861c0c18d805d0a32177c2788341067a2e3c17b871b0e2e200a17bc0030002134c3b187a50ff2033c08d82f701060234005801f0e551c6e00183430e060cf418d87098cd61d9440381451635171e5c780030002136c26985c709f61d6457d80cf011a1c2438cc06500f6039a384c0030eb2051439e834306821ef41c0870e8e0b2c3428046ff80060004269875f0e0a1eca2e3c4710dfe000c19e834306821c2438785c70e0606fc38b46ff80d201d437f47178636000c33580bb8ece02ec38ac1450e270e043a5470f8006000426987630e0a1eda384c0030002134c3ab879b0e0b2cd4067470381f203f43a681450ed119ae38584f989f21c322e1c5c30aea15cc141458b96ca1eb229ac34108e114363e783810e7d14165c381b90f390a8615088110666200227ac7bb06661eda150c33706821fea05dc343066e2032002c0f501ee1fb2001c00100060014033807100ea1dfc004c33500c90016001800107820024001833f068614cc002866b017611dc3e440bb8002134c0048003067e1c6c002c00900060d0c19a80050fd202ec3e684ff02c61ea205dc00109a600240018335000a1fa413b82870fb500160048003068614cc05d800509fe11dc3e2400580060d0c05d80090a66001419d844f0a8107ee0b187a682971df45e587488177002400180050676000426980bb0fce09dc14387d88177000c1a18009089e14ca002c0030686002400280bb09f613fc3d940bb80060d0c19a8005001214cc19d833f0636123424284390542052c05d8af3082211dc3ce414b829614d4391414b836e07043ce40058012001427d814b0f6500160048003068614cc19d833f066a0c6c2468485087207ec282850d000a30043cd81c109ea2dcc27c4005800a03ac381450d89b200e4183831509a61aa20fdc00900060c6c00084d3017602e428681fb000a30043d98277050e1ec2002c00900060d0c299833b06361c2400287068a1b002400183430a660cec18d87b90f4e00160e0800483f70074183803f0a1a177c2c581fa8cd70cd419f87fa80130024038806900ea1c0c03987730e0a19ac5e685870efd19ae001833b0cd51c163b88c010e051bfe38b8c010f7519ae004807500d201cc00183350402200c3e687171802113c3dd40098006000458780088cc30b541a7426b84d60192004c0030002002418d83c082272d9c08a40098226000c00080090cc2113c33546618012000c00083c10a930cfc1a188008013000c00080090781099e16882cf100a0f5c4014009822606ec07a805d0a32177c2a48267089e146c2e685830472000c19a8803059e00240b9817f0e46144603081d88a0b2d3457942678006099c5c4880a84cf044c0dd80f500ba145c2ee85890006099c17981fa84cf00041e08201866a0d0c40841fb859e2ef41a741138006044c0008b0e8227000c000811304ce08040e180f50006000402e851b0a3a17342dc85830ace144427d87b90a0a13ec2a5833503f6) (q (ReplayFast.packedGroup 6 0x51405d8149179603ec3c041498e6e03c43a640bb808605240a580bb02da05c638e84fe82db010c0a4814b01760004269827b043607e413b827d09f6080457d80cf04ce08ec0688083067a15fc0de84f28297000411b41498086000426981fb09f609dc13d827d03f2086c0a582f70e3e052457d80cf01a2020c5c7857f089e13ca0a5c04303f60004269827b0436083413b84fb09b6135c150829709a6000c00080cf01062bec068804316fa09ec0fc827704fa136c26b823b0afe039c0de817102da13cc2fe8b8f068601341f1861317161852001c003029611c439a834306821e3a150c04303f60004269827b041a09dc26d84d704020a5c133c4d30002033c041801315f60344021827b043608ec030831b160601743a087368403010c0fd800109a609ec10680030eb907ee0218491090a02ec0a48145182a2f6c60c82870445052603880030ea502ee02180010922121426980bb04ee09ec13e81f90292051457d80cf044603440098083050e05f4282857e8293134c021800104ee000c3ab81b317321d6a05dc0bb0086052423184f282932ddc05dc0b709a60004067808315f603440a2804304ee09ec13e81f900ba145c28d85dd0b9a14dc295810f01561cda05bc3450086000c0008491090a134c13b827b050e2e841114043800600042698043016e1d7c3e28145019e005405d87e7155a0c043f2833d06620cec15085328177000c05b8ba30ebe134c00080cf0106004c0218c1501761e8427d87b3014e113c29981490e8a03ec5c487ec82930c6c19288130fc902ee02180b702c61f1205bc0430006000405b80bb09f6029c38e8149155a0bb4001800109a607ec5708b270ec6033c00a8301066211dc3fd41fb8002134c10081fb019e305400a808d06020c6c198833b0a1a099c150c4770e25099e3998811003e2ed20fdc00300021cd40fd838107821da2100c001028a07ec1808015015907ee001876b0eb60cc45914149961e1c0a05dc043016e2ab417680bb164e058c3d240bb808602dc05d800109a60d140a280cf002a0c042c5833106761c4a05dc00300020cf41808015159e1fca05bc0b7029213ec0a581450e4602dc0a484fb0296134c00080cf0106004c0218c15028a1fd405d87490e82017418d8c270782201a05dc0b7029213ec0a584d30002033c0468083002a004c0218c15028a1fd405d81fb00ba0c6c193832915d907ee27d851b0b9a14ac0fd844f0faa2db20fdc5170bba14043998801003e00dc162881708460afa0a4c0bb0086000c0008345028a052407c8703159a1d1a0a4c043017605240fd8b26829302dc0798043068a051460a84d30002033c00980830a32052417a8af502fe134c00080cf01062bec0688c15028a017428b851b0bba1734285852b0402058c61a803d0e0e06545bf42018e7e1c843ce414989ea152c15040bb816e010c05d84fb0296051460a826b0e46052c2698001019e02343fa82b10a42149c0a4872d003e017428b85dd0a0200dc167826704020ef20a4c00107821fd402e85170bba14dc28084d30002033c0468afb01a20cd40a4844f0f0609fc08745278296051429685410f0e113c29345418e121d42296c7490702201a135c7cb0f5e113c3e940bb816e010c001834501761c0c135858b040102ee02180b701e60d142698001019e020c0098145182a14641e080b701e6010c1a28145182a134c00080cf0026020c28c80bb00860d140a281630a191466269817d0e550d1600187f284d7000c00083c10e0502ee5ae873a816f11c402180030002134c18d833706860d0417b8703017605140678013010605f405380b70f921d1c02e851b0b9a14ac0b180ab0faa1e9205bc04309a6000405d80cf002605f4053808d00060d0c3818337016e055c207841f04d5029e61e80a70f5d09ae38d880e82930bdc39287bb003e2d8205bc043066e02dc0a48540816f02dc3d441498636010c098800306861c0c19b85c68177000c1a18703066e0bdc1a0831b0eb61d943b38763036a19aa021c0030002134c05d80430ebe2e8c29980cf0e5200540a481bd089e1f9c55683010fca0c6c198833b05ee1fa43f682cf01f62ba20a4c6ff008702ec00084d90292010c27d823b0a92052c1a3826b05f9010e0a480030002134c0218345155a0c043b18015019d0d1605d8149000208ec1a244f589a600040678083028a0ca4227879b0e7a07fc055852d0b72147402e80710ee10a86001870309a600040678083028a20543978c270a5a16e428e84f500b9010e0a48001078202ec079814900060004381804305da0c0400a8299159e1d843b58b4905960cb415a85830b9a146c02e806905ee161c380404382920004150823b008513d603887828087000c00080430ecd0a8605d80030e0603cc0a48001047601d4158852100061dac3ab8765082213e211dc4db09a614620a5c00315cd0526000823b029213ec0a582a109ea113c38787f90666200a0a5c0bb09f615240a284d30002033c009808315f60344100815503f2052c10787138e2620320a5c06103b609f42bf8715089e052a38ac75117961e0a2bfc73d17961dc22a4c00300021d9c3b5820f17190526001823b04021c0c05d800109a603cc0a482a10a9205140678013010605f427a844f0afe1c3e556820f0ff515fe39582f706661fe22a4c7670666) (ReplayFast.packedGroup 6 0x13f42eb471b89ca1c6611584cc8a27060c01e851302e50226042808911391c5e04c80ce8e2b0fd4389c4ab0931015e205845908b6015a387c0ff012602ca37bc3390ded1c2e120817a8e1301ec029470784da07941224705809a039a2e4c2970b920f92381c3e707fd1c0629f85a28dff139c27146fb811a031a37cc49308091bde15182bc8deb149c27e847c8de701f402946f189d20f72377c0a306e91bb61f983f100311bae12884e28dd30e341b746e7849e138a372c5d30b691b8e5db84b08dc30fa422b46df84822e4a36ec00d027d120e20a854b09051b6e01881428db3036401e4265836a09fc1324695836a09fc5d280bb04c91a1e0368309005205b2335c02305960ad438280368cc30cdc237461581fe024c063461388ba0c5a2fec06108e1171601e85c5022117be08280ac844b0b8411245ed80fe0762214c42906420cac525442994b60c7c5264425802a023c04882c3084a10a424c45eb854e0a9424c45e9850e17922f3c3330579179603f81da8bc70c842b545798af2177e00980a48bbb0a2c27145d5803a0b5418580370b9b2f9401f4523810a148a2e5c3a50a41172608480088b8f042454945c5969614e22e0c34308e516e619f82c28b6f0cfc16045b18e4e0d3a2d7c33f057516b6185803e8b530ccc15d45a7883a0b0a0d1c1a30342138a144c28909c516862b58b048b17162c088459f89e2155a2cdc29b056906a619982c2834b06a427081a48b17162c29d45918a1e162e292809e8b0b022c0564225898e111a10ec21d0916089227cc32509f1160e03a86608aff00c455440bd81da02f22bec31f0b0915e6018813e8aeb17542e445738baa169a294c5e50a5115462f285508a4b1734292456b8bba1e22276c5dd09d915a62ba85728abf15d42af45458aea15122b3c5a10b3d15562e085b68a9717042d745498b8216a2278c5ef09e115062f785b08a7f17bc2d6453d8ad61642299c56b0af914c62dc853c8017177c005452d8bbe15e226ac5ed09a914ae2f584d48a53178c26a45278bd21352290c5e709a9120e2e5848289e31714241400b89e2002a276c4ed001503d611c80f50376099228ec0890a5102fe07580be8a37129c563424789a6091a126c4d3049909262698248848b134c12244f7800213da28cc2a31535145e00086f68a1b000437a450b80021bca282c0010ddd13fe00086ec89f7000437044f580021b7a279c0010db5112e00086d88777116427140bf810e034c05f43458aba0c1e2e0855485eb13a4150c25514f50a5622e8310851f03d40ff8be2846f00b405240bb8b3615a2053c29509be0a3a02ec5dd0a610016002823a804f01b40c380270079001600086eb00021bc405d823709f6029c002814500021b9c5aa86db0dbe03e413f82a102061bdc193805d0a2e177429b83b302290a860008afb01a2043c29e85b90a3a017418d832707821bda11bc005028a1244242822709ae136c05d8293045502f604280aa817702ec00086f1017a08dc37d426b8206002211bc00109f608da134c27d04d102f605e81fc84cf134c0be423b80021ba205dc15d017600120a8c13714fd02ee0a280010dc61bc436f86db037e03bc0ff80bb0df60ca422786e515ea2fb4600817f0dc21b64035802705e605b205dc00109a62e3c37980bb063a017428d85cd0a7e1c2c0a88117023605f437240bd883e11b2021c05f00c20f02002c2f70086001427d80bc83fb000437c41318682204a002c171000a0572085c20100022cba002c2f70476135c26d80050526010c26980030762041c085817904ce0654098876f0ee6057c3b6413189221214113839b026209fc135844b05421cec0fe868a8543057c34581ff0e7109ae15087ac82631244242822709a61e745d68a850d0e02e4323804d0d29042e2488485044e135c26d8293026209ac17a810b0ee10bd607a827f00ee0bd42a0805d0a3a16e42b38307089e1e6c0ff868a860f03d43d687c103fe1e1211dc23b05ef0004378423b800a010c11d82010006099c17b83c10f5a0cd45b442f785ee0f04269833502f2065423b815f0f290bde2698179032a0a860af879884cf136c26c84d3162a05e211dc043017908de22786e48403000437340f38a3a0172002c0010dba0004378800501e608045f68c0100021bec36f86e10db20ca4013806b05e62d12100c005017b000405e86e483f7000437d417180021b720aec0010dd5052e03f833300c9002603f8008800b11c41a080010dd600145c7814b09a605e40bf8c0117da057400086f100021b8c37986e10db206fc013830700de05b65fd8040800b00143af8b890e0500165c48004817b000405e414b816e010c0a4c0010de202f622786fa8087010c23840bb80021b7c03c86f2816f000437240438686000e1dd800189a6000402180bb016e09dc13d827d03f2086c00180bd169e052419d823a817b000c05b81710085000e02180b70002134c13d820d04ee136c26b82970006010c05b800109a609ec10d81f904ee09f427d823b029605241a184f28007010c05b800109a609ec10d84fb000502de021800109a602f405b80cf002a0c0419d827704f609f40fc8148817b000426980b7019e004c0be80b7028a010c05e84f3029702ec5b9844f16e902f6021800109a609dc13d827d03f202f40a4c4d30002033c0418afb01a2))) (q (ReplayFast.packedGroup 6 0x174c3688697103b127c25942ab860e094c26982ab160a1bfa155c3070b6a094c3688aed0d2e127c22c82ab03be102c409c12f16a516d638385b5158e0bfa155c493055516d622c845790261c1a183c67d0d6e2b8422b84d50abe297c34b8527060e29b40b585e10b26094c17681e5154e02d41d1445784a6134c58486b715c2115a2a7c4a903ca094c57b445788ae153c04e881d05da16d43b28aed0d9e11643e7454f96162ae452f869688af094c0f284570a9e09140b58a6d0eb720742a9454f84b620740e78abe88af079412982ed013a2c2c581824502d629b42a7854108ae12043ad4b0384a6096c5814b118eca1b3a581c09d039e039c01c8b0303192c2e0e782530aa6063401c80e6961313ac2718b0588b22bb2581c3070ae20a02580c13514bd2bfe24f86e295ef091c12280c101862bda57dc45908152bce27386e690071c1c136880285570dd422c849507e60aac5778301011a018c1988af301911eb653f85d109021eb257bc7d90ee12bd625583f70931196e1d283a90cb52b9e249848915cd2bce18c80df06e92bbe0bb8aa695db0e941d386c695d326cc0b1886c95cf054c21c4ae3813a1d1a570c1350cf91d2e3a581f695bf2b7c36383af0cb92b7e1d583ad0cad2b560188374959f134c0f284a90931204e409817695832b04259481387e6204a565c55f15951ee60ef87b8959711fc0f84ac7802e05da561c8af070222da554c1e50e0e09b425482290fb2087a54dc2b307122a6c2584aa58a7e173a54dc5d70a96104a54cc1df094613c2549c74903ed2a060f287af8956088a25ac7af09691dee269877a90071f644014a5f83be07c23bcc2a90ef11f2e3e584d494b7093c0f2826d048d295e03e8050949b0cc417d4a4b89a6079438a47af83be1eba520c2a901360062512c33106de0da41804625871218924ecc5d10b2a29ba4d1c33106c92576253843892ab0434318495389820b841ca492781420062491c30106620c62482c2550dfd23363db840c90ab018c42a41f3813a07ca0fac1df03e9232e1ac8064918b139427148c38182039243cc2ab060121560be801706011b9624d86e50ec920e607f809301911f3e21d87ce9063131c41c443388761d74219482387d22002219c15508652086253842e903b2ae40fb481b8aae07c23efc7df0505205e21b85d0902b00440a14813823e102a3ddc7bb0969204609e840a8fb72edc25b45c580d617123e2c0770fb5144e0368512884b0d0421244f980ea13e23e1c7c30f8916b603785ac8db3009436c45d580de1752407c1bb17c11fe609387f8877b040c1de480d820603223eac0250fa91e1e04987869017000454c480982061fc2403c10314e920161a583d49007079410f4801826e0ffa3ffc4dd0ffb0dbc24484cc8ff7004c00681428ff308240ac47f7823a0562372c6e509611fd624a84348e3f11f438f84b688eb0cf423a47e3944a28d422789d88e6f1f8c39b89268d83118436047f389560fbc21747f18136033a3f7c3f700311e0e20e87828fb304940bb479d8f3a058c3ec43bd86760ef23f6c12902ad1f6e06c87da8fd7177411847e9958212da3f3c3650fcb0f6c271473382e6153439947e381b2034c46247e18912125c11347df977e12da3edc18700791f660b0896a8fab03643ea47d78236002a3eac06b007d1646012806b0b211f4e20287d189260dd23e7c3ef08091f362eb84b68bbb0a342ee47cb8abe07da3e4c4b3158607ca3e3c4e907c11f1651e82d714ad1f0e16582d1148d1f061678a408f7f0b3416488788f7b0a2c2f247438e8602da3ddc5d10ab21d1a3dcc4b109e2173a3cac79510a91ede224844707de102a21bc55903ed10ce21b848708651ed61658a128b2303642c847b38f66248c06b88ca8f67036406988c28f63117402683188f5f17443d6c55903e11d3e3a784b68f571eac411881901aa20823d5c7ab103a035c41847ab81b2034c40d45918b2200fa3d4c2c710cd1e9e43487a5859e0b54507475d895208a43ae47a383a20a0a3d0c37d120919ae14d866a8f3b25740b289a28f37057c0b088608f331d240f8479785360ab2375c4d30dd51e560af88628e0b0964382459d957216723c9c24f05251e460b1816112d11e3e0b189e084cb03bc132478d8926125c096478b83ca1e2612882468f0f03fc05647858022005c53983728f070d0415e478180c211ca3bfc1b700da2d023bec12902a91dee12984e28a2706c42894779855612623bbc03108151dd6072877381ce023406745998aaa16623b8c0ad044d1c1e12787068dcf134c37342e989d22a920d4c2e903520baa3b7c4a9088a13223b6c39106dd0ff61f483fc8ed711fc259476989ba0a4a3b3c5bb08f91d5e1f787568ecb11841f584528ec7096422e804d03551d8642589ad059626ba3afc4a70ebb139c265475b957207c23acc38f09991d5e21e84048eab095c07247538ba212ca3a8c35707c91d3e2e88559173d1d3622d84e28e970ffc3a4c5490ab91d1e0ef81f28e8b17442ac8b968e83127c5dc473f85e6114a39ec3e907fd1cee29384fd08f11ce60f0855a889b007401b8be508991cde06b88cc8e6b04940ab473383622e92397c05f06c51cb6193856a8e5300b4394472b8e56297c1e589528e570f1c1e989548e5301ec0c880528e4b0d041604723823e05ea390c47b0e3f) (q (ReplayFast.packedGroup 6 0x145259ac45b08092cce27283e4965f04940aa4b2b86720a8c16147ad8c3e18d408685fa88e71594239467d8cfa1eb425947cf89ba1f3a593ca7306dd2aee2088a2082b3094c3bd845d157504a6094815884271fe41618b11002e084c0ac480d81262032591c05100220bea505c9b503fe282a571c45b0ead0dce5718372963f01c40878b67006d2c760f084f09637212c20888689633116c587c7d108151f1601287c4961701343094af989d20f8a554c45d10211b6603586d8880f116c20349d389a6274a34ac0ef0d290bc616a82f0952f074c0324a7f874e14824ebc38d07c1259e0be81ac8f871f0c44a48db8dee179c18848d987e21012468c25701cd1af608482768d3f12ac21a40c381860062203c3f30276101a0c4c69f0d7905be0b781888d4f0da41ba4187874a0e9c3534185830e275c46d818512e1061e4688181030e2362468c8d10306259a3a1c2010e8613ea503c4e317ae03922d6c0290b59281608080ce8dbb004c36e49d985fe0fc4205474382f21d0a4e9c0170026033c57c806311330c0400242a985520bea2f7c2230bde087a3b2c86f13ce058c4da46b1940e274c0b188988d3f1ac412e869e8187028406187648f2312ac3e684988d0b1a1441f879112b5274609a8b96930b088c4bdc09709311f360f3897a8d0b1f34342497b83d20062496c897140a058c4e84801936e21c40b189e88fdf26d44bf816110dd1f360b2815f10951ee643989eb0e67058c4dc471b94e6006405083708e33013418a468593421e4442c4601811e024424c4239847224b221bc4370b75167e09c83830e3204e41c180390ae6167c15586008b3f167c31e813907061f3233ec47f0f311786538834707c9167e09c83830072167c2b986010272167c01c83830ae60e2458586068b3f1ccc09c838312f600e41c1871a827300e412984d3027213a4271845f0072094c09c84e90bc219f41f487b90b3d19f6269803904a604e427484e308be00e427482530cfa178652d826d018217840c587ef01cd19f601c8719071e1a141c7867c8e33134c01c825309d2138c1f088010e3107ce0ee81f3155115ce1ab836f06d20f9426e8311152e0f7a09cc13907d204dc2b9497b89120dba09cc1390c7923161b7874986d214aa38cc4dd0e91153e4f38a2708ee28c213cc36906dd04e609c803909ca09e424581e50e3109e601c825309a6231422f84e50272153c13c47cd8072094c26988c508be13942a7c54f04e61d263e683e084f300e4272825309a6231409c845f04f20f8406087cc827300e41c78139013a04dc3a481f68fdf037c1f18b0f062509e601c825309a609e44ec8a7e82731a1409c87ee92cb25944c2844f12f52aa624b8374951b0cf403247ef8d0a1fbc35e4a83895610c253fc0e509c60c3c1f1480184a603044ec47ef95061cf23a8c4a70ea11f361e0835307c91d46272839315890d6e27283930ea1062e1ad835300c900e601c818a8f7304e42b94039807205461f4849d02a10aae1f4813905550fd61fa87ee8eb702741bb45738ae60ffa399c6850cfb2c2c34f4039807218f22cfc3a10cd115d65e2834e8ae715243e6455b83621cca1d0c49f0f710aae24e8a7e85030e842ab4039850200e415586cc85030a0455483e90072156c33e4281807215cc2a7825b0d6e19f40e783e9050215b42d288008ae719f41f4855b8d2e04e40ef84a50b3e297a251c5730e0500e6155863900722aa41d283e90a4218440ef84a50ae900e601c80b5074a128a01cc0390eca02740ee83a50ab500e601c818b855618e201cc765013a094c123825b154e05ac0728039031511561f484548317062c5468674831704e43ad818a962b04dc52f87498e921cf2585c1df02721e663cc873c8b87170c23e4a838ae62c2a251ca8317bd10561f584a308c2053c20a48cb867a1de4180459986a2232a229c59908a52c462f582c29273127449c4b0983a21c7a582c097015d19be0e8866e95a30bb45684b0386760bf257bc1cd08f5164e19882fc8743164c1d04af18fb22b86106824484f309e41234ac7839e11ea55fc4610d9d2ac61f784088e270fbc3894a9b89aa157c0f8847f0dc529be22c8011009214aa531c1cd031108160ef849f040924e61f58461153524d624f849b0d39248e1f5846108a920161ca836e8df30dbc26e86f88ecb094c07145e195e20a4a0f6c24703d607b400c455587562012295c923062d10ce18b839780fa0d92155c3b7072e0aac57685e10b2629bc179862e85570aac1d2852b0ace0ecc2194457874a249a219c25308b22adc18b834707aa0e0c1b783770926125c06f8ab108150e5e155825308ae1b441cb8aed0d8e149c26a85e105e615542af859307461d9405a86cf07de10ec204812f156207740f8439788b210cc55b83170f9e2afc1a3846d0d9e037c230839688af0aac22b8aed124f14842e98813893a12ca22bc4af08b210cc18b84eb0092115c39d86970816077c24f88128ee309b40f287708e77124c1f983f1124e0dd21ccc13503e10e5e39d839714c60e6449a4397872e0e6c49c4abf86ee0dd426086f894db10d42188341057527660848aba8b6b11643ab443388b21dea183c9d909650aae15582ed074a17842c98a6e85570c1c2da8aad04a6134c17682ab0a4e155453686ff08b20bf417f833d002e10cc5884a6d8a42) (ReplayFast.packedGroup 6 0x3d613f850101ea158c119826484d30b141658269115e22dc21185b681eb10b401085010a0e158c29880f516f62e4c44e428f9152001e0fc8211041a226c00388aa8107206404188a711720cdc234828e88eb0b2c456408391720cdc37e807f0cc2020c1b088a900fe17942ee845d03b1020e20f88a310320b1445680231152227c03880bb01060584450411b885a046a004c0210012229c40c816311460c6c01083bf07ae22d42e0842b06fa22ba04dc09901360f22178c8ad05e22062216c36b06e90f26213842d093109363c487d9049907fe18182f88387005c5958b77116222ec0ff88a3024a070a0ffc81902c2228408f81c3889e22920e0c2dd0b5105ce0f38ae715e902ae191832d1166052c457400781f201d40c7850116be2c3459080ab000e05cc45d8131115e0c7c2be8b8d081e21ea0c7c0750a3d05ce19181c31681046e01080ac8107140c2f482dd115622bc45681bf0536063c452811b0fae020c0c788a50bd222ac28385310a02151c01085e50bda09f40bf889f02e6203c0778233113a2e4c08740e9883a2caa05dc071006d008640c8021017622cc16a88ac804302ec45980750042228c0748321116e041c0848103113622ac44e81ff1032147455185070a3d03a640c88b9113e02ec4598075079222bc01088a3038222ec20e88ad01d206fc455810908ea22dc17888fb079616c2074c8ad017622cc03a80e916822d7c17841c1817622cc03a8021114603a40e0852f96822d7c28fc2f1115901d603a88188793008445183c91136041445581bf01d202ec459889f00f22064167831f16822cfc28f84111176018c23543c9817622cc18f8021114603a444f8079070222dc0848103115602240df873084d30cac13488ae8177206401088a3017622ac45485e902c6229a134c32f064e22ec38688b0817722e401088a301d2018c02f81bf0176226c08388b7113e01c41e488a70a5e1e0c29b82688f0703a4396856b11620cbc19588bb115e0b74386c2a30f0514be13e85e487930084147c163114509a608a83c307920d9417088b481770084451806300be1bf405d828f113a040c0b188b702c2229c1bd8381115222842f687bd116a22bc0cd82db0fcd02ee01088a303fe06fc074852f0176058c45382690bc9063e0c785ec8b8f0b6c464458180e62062054c42302ad008640c80210b7e056c4508b8b113622a410680a8804322e440c840f083e108c45d88af065a227c0388020815302a444f451f97060ad2109c2a506e906f616d8518815322e440c8071037a07e40ad840f0846107c05488ae837b22e440c80711156018c37e88a90a3e22ec0de88af0846084a0dec0e903860cb41c088b70206022459840a991760cb4010c66b1159002e08e889b037a0e0445b8109081e010c450889b070222dc08b8065066a0cec45988b110320a7c010870d09f21604054800a837b0494452811d1142005c0de88bb173a171c45b8381115e10ac5bb4b9d837a22ec0d888a7173a2e82059c10501652ec60da81c3114e22ec03f833700c92ebe13f856b0a6e2e9405d81f90422099407a889b046622745988b7b01062e4a5d6c0ed01de2eae44d8ba3843622aa4bdc09512f52e8603f88b3174220640b088a3175622bc5d181569757227c40c80ed00fe22cc03382cf07022d5c45b85010ad606f42e088ba9747005c03082c297430c7418f88b1165622ba5c3c381170d2e7620f88b897370b7445c4b99831e075a5cac233172703440634b9181de06d42b54b8d83762d025c5c1611152084445147c1804622b207bc0fb01ee1f0444d424b88ee229a093c12504a2049c125801301ce03225c3c0b311352e1623b88ba97070a6c4564b7f859e20625bec20d115121ee39a88a48f831c3c44e46b98d721f0443d46b9858e0b2c44646af8d761abc12e869c8d5b1a6435c825d0d5919b633a866904ba19b20eac61103aa187a5bdc071021d2dce1288b7291f72dec47d830911652dee185830511611136034844c96ef0d041614b75930626e40b0887296e7092c080824491cf026406347378e6e239a5b8c38d06ed2dbe257823088a70e341b842f385e6114c1cf4b6d88ba2a225b4c48b092a10ba463c45b05d11ece3d988c68feb122c3fa4b6781aa04425b2c24f04912d861c883768bcf1bdc2f3831483df005c00a81ee8fa31f4457d4b5d875e14a23a4c7490ed9204622d881092a70fcc09d8afa91b3116c375804d0f622c2c51283db0a56254c46c4b51893e2d4452f4481890207c25a4c30d00fa2d225adc07505e126a608483e093170ecc31a49858956089a29fc53f0aad25d610f8223020a2614056484390860b444c5496387de248622c8404923f0d2423e48ef85aa27d23cac8ef0f2a2122477c8ef02c605844ba48ef92c605944d440f380e606c407948ed89c20392475c11d0db523a624e83b306cd162e04280ed0b1522fe474891f117d103622c840c91d3036445f48c986660b02460c8c101ae034c46448c19182036449048c7918e22ba473c8b511d2035447748e591ca035447548c791da035447348bf918e034c45f491f81ae247a333c137026a199a5abc021006d2d5630080a496a7048c36d4b4f982e0f825a6c0ed163d2d26198836095fb06d457e4b4596a22e7a5a1c01d006d2cee02f806306c114ce08180c68163041c05845158a66))))) (q (q (q (ReplayFast.packedGroup 6 0x1912499c02f0062039a0a5c0a10146052a48ac4e9150d23ee204849306dd1a0e49087bd06ff121c24a848d09260dfc04580ad020a23ea144c49b0d050a161428288921717f423448fb87e6055c010410d8bf2043431948e987661b3a3f6c0fb0fd9046e0f2826d0072296c38388390235239e15b88bb94e61e4245cc27300c90936025852a818f0794063824c8e63069c39881aa916f0e1c31a48b5866609aa459c10900c91afe53b83e48d4b023406640b9875202e2350c787044d1a7e0a9869e8d1302843c1464f84e2019206ec0dd0319168e1d4864e8a83096428ac04d01c9002e274800a84cb14543e3425d84ba1a2412e82650d410976352825d0d2111562d1854108a9193e1d3864e8ca319441d783ad0d7d194632883ab0c9d105e20f841712e922c623b8874915f033c3aa48ad8e8e027438248ab874a23a2454c78701c5229e38780e283df07bc13545e98926125c2f448a58fe2038a451c01d163d015603d80548b3711e42cd43e396760f8a450c45d1209206e09b83e703be2a6440d489f84aa0a5a44eca49147e0e74499489b805a0dd243dc153150521de4bd80ac8f9302743e44819943a26d42088a30901f13a412b82968fd3058448547e788c22b1a3ebc45b15111f4e24d846109a11f0612c804d08ba06ba3dfca0b12291dc60b188928c2b059442940938c2a024c38780ff0ee11ef622c87d28df311041c886f909911e9e244876c85530cec154478984a209123c1ca7306e91d2e1be837b13f51d16518847713cd1d0e22e80fc85e70e9c1f5846105e51cc601781428e5f040411f88e68e43017c03183648e331d14258470d946a2aec4dc46fd84ea2822373c1d713c91b5e03f83648d73122c24a84308d2b013422e852a8bd309ac21c45e386d602922e4c36f09262bea2d8c34b08f9169e1f7808285030b7420240b981720a045cf406b80d605b2020c06b0081167e24a837e837f078409b87988377012c05240b3837e06ec4ce4095812a02ca2a6c0eb0a99166e1fc859e82730fe409c4573871a15ca2c0c069168514d607f8aea886b1214246846d0a6a10d22b1c4d30e85156e0f38af48a9b01ac5b3418383062d8a07bc0f70d720b443df40f781ee153416b82d31101153651b82d910ed03de07b8a388a8f1e9c50d452f871e13941ee4527814602841fa451f8072147622e877a86e3054c0964097815a022c04b83708a2b13a412b85c901f1134639084b28907146414a4481874e2ee223cc45d0dd503de07b8a4e88eb118436b4469866e0d92228c1ef0bd50efe549870286ff1fb41114343871e1342195c13705690bd601482ad0a2a00fa15ac52709aa15242af82b485e316942ac82b589020ffa14fc2e106bd0a3e076811084d717ac15d426989d21b9a132c25d0d65092e031872e846b039401680e2843f10141f8852a8423023406441cf805a295a0e1c02d00a106e62f582be836704dc3a5418f839e06320c0c48505e9052e3768408824f0d2c23c412583a21fa208dc7d91309046600a8011014903f61ab831881f7122424b822081f313a412b829081ef1ae416a8882818f1e1c11040ab88ba0d82040c33f0101022623084788107116c205408182120efa03ac07d009d016e22e871880431254243821e8017095c149400980f2178a003c0071032002445181b3037e06e40b088a71156229445088a9050e2e62004c00700b62064010800b115606d45d888a711660a3c0634007810602ac0038081001222c404480748013046c44d8329064e0022055c083011222bc0038061004201fc05588b311760c7445882a30b4e22e2044c11b11360c7c196832b1166002645d8009116d020e04180891146002e5be811b02aa056c45c8423001622ba044c11b1136001c033881902c6229c03f88b3113e03b42b58501000e019c17840838236226c0038067103222ac07c80890105031e40c80070236226c03f88b301f2019c59788a5171a2d7c0c74089811220640b28163018e228408e88a2818f20640b18155114502264558089114607e408d889b01f2001c033856b168214dc59b80c70236226c07c800700ce20642168021116601fc44f88a70a3a09fc34a889d172a2dea063c28f1031022608d889b115603e400380671032058c041c8a700fe14bc4594075915e2e6c28c4007800e01d44518163103101d600385811032008403a88b3164a22c404488af064a0a7c0b28083114222a445d85bf16522b6410881b7081e22ac44d80f916822cfc23a82b4811301d406388b280eb22e40038075083e2e1203ac089115e001c0e280210496055c03a80648113108c0444007800e229a063c333018d03d61b082f506c9001e00380c780420192003c1d906362064216802102fe03d427081db0326066c45288a10232058445188a9050e227c07388ab00e203bc00381bb174a05542a68127101e031a07ac1db0dfa177445440c7818e2272054c31f058e166a03ac8bb067a22c41a188b716fe0a7c08b8075063610b40108147023a049445088a5036206040548b410ab62cfc15a8451170e0dfc1c08483113608d45d140a981ee03ec07e8baa811322e40e180a8800f22a407a88a7175a01c40fc80210422001c44d88b304ca2ce4044826b02962b0a132c07f00420c6c03240f583762eb403881f9004222a445c8baf01ea1f0401b82691159) (q (ReplayFast.packedGroup 6 0x203c005820704da09c4106817907fa1364290c12d0e261fc411a409382960fbc0418092896b138414b40938076052c04987db0c0e182424e81350e310ff6274856309c50dc60f38370812712ac0f2826d0e0e296c3ec80931309052e1b984af088e1c24249814b06e90dce24e8648830b12740c28372875f127432b8bb887432764002428985121b8a132c45b1199098646888ae825313a412b8658807700ec24e83a080ab0e9402a403b84c204a401d82650757020c5278b1884cb127c25885d3096a01541d28bb8825300ec10284af09d208b41328383047612d43eb860480ab29fc33c403b8a9600ec02a838b12f624d45dc4055893e01541c184b30ba21564094849f096617442ac8b0106e718245dc41298106124c1b9405580760e2c2a584af0756020c249848d090e04a402a81c5075e25ec3ed43af896e175c27e860b0a4216c4316438b887a2ac202ac22d0d0900ee01d845b095e233201dc54b07560ebc0e2803b0716194402a88510de901561c586510e8100ee2a5835f07560ebc02a83fd0cca1a4c322868f026a0d2401d88ce87fb127c25985d10ab22c041fe43ab8a960eaa1d7c54b07560ebc1fec3fd071619443a0866287fb190433283fd0cf10ebe25781cd026a08b44b443ab896e17442ac8691075e0eac3ed43af8c82199433c83af15fd0eae4bd849f075523ee1c187da8d2304d4580897b15351a364bf886f02ca279a2a5c54b07061a345b888fb013a10f449a84b30ba215644b08bb88d1b152c348868c8a9708142a5893988b60ba424680828a971f6c304854b096b04d425a468d8d5e1d041c4868c8d230e9c3a083890d211abe1c485a28c9312c42e986e30b4629fc49c864884bb097415986ae9347040c03249618e8e152a427c7c705c22be23f3c67b0d6a1f9c365481d8e6a2b82384c4470811104e07180e7005e104a096c499025a29ca319c1930015182e31985210c151a6e3ce884f02be217231fc1d10c7d115622a873c8ce700bc384463f839a19ca290c81d154a10521d6c4a509421a6a1d5c3ad0dc60eac31f44d1839a1342231c3a508c5128e25185208f7728843dd8a1891cb003c02748c1981a0f8a43cc6bd07c609da003c8c111ca001a0e7c1cf07c918864b086208dcb14ac0168075009e0c4403088788113022456886e487f70fec1884245848a0404553470193460c5a209c0e700a6017c06743ff88c223a21f3c3e708261c041ff49a789ca133230ec3850c150436086861c91df0edc477495388c21b4a477ca2d0da30ecc36842fd89b20bf4002485f889207f2429c5110dad2146428868c8f371e6c429417182e2217c16b82d913e5217e42f82d310b505c64778860828b03ac0768171028a13ca445c39d1115225616b87aa8bf3053c2fc47c38f86225416b82d31121225643f82d914890dfe1f7837e8f87291c53382d51129188e52387c312a62252310c6210696188a4c9c3b712c2262c5324961869a0d24314485186961a3a426c3ef0e2613642024845909e0b24426479b8f36214416b89be8f370b64169884c8c2b18543cd884502c625c230ac9a70c2a25824c6c84513260b3c4c648ef91de27fa429c85313820b544e448ad915a214a4e2c9e113be0b2c42c427b84f6029a17ec31905f9254e16a85a914cd1086210826a915b270416589c484f71c8413d483b80e20452418c33507c11ede53589db089e29823dac50b09fe0b1c282475b945621cc16a8a188a8f151c3ad87b510d91ea61af80f68f4b03d40ec475b8f4a1ea232cc29705222cf413d4655907a20c441d46438c861f42326c04307bd19261d486548c871164353852b005e1e0c4a9804f00c201f41808ab68c130e9c1d4863e8c0f0e9c1d486488ac30e9c1d4864c81bb2f540e5813501b9152e1d483a70c8513be3e88953027a1e0a240c4e1161d118e1d4865887fb0ebc3a043fb96560b920f5c25103d50e1e1f484f083d707ac0ba8aa716e60842141c7b70819081614182050712181c1c3860b093a15cc1d0c4810c11098e24f81df04c50a0e130820484c712cc2e883e909dd098624f84b30ba215641c1875b0e8d081630883fd0742127c25885d107f6127c25885db0ad2173c2b085d709fa17442ac85d3040a14840e8828301b61d1a102c49f0f46081437181d116120f4403c826304c2118c23d43fb8be62d741fd43fd8742127c25885d10ab2187c1fe8b010c090ff624f84b10bae152c2e88559082a2c2431d8ae30c4e0d24456862e840b127c52f8ac102be08121d0c639093e12c42e885a507420ff2231c4630b4117de2fb83ad0c6129de1e887a294af1f4457d8a4f8146028437649dd82c627721d6c3ad0fb5195e1d483a70cad1eee16588728c3329cc0ba878c87f712d43dd812f013a1f4430c43a1896a0fec1d049558bee255430d4a3f857e28e6152836e830701a40c148ab870e22aa43dc4e907c90fc61fb887a842f0fc44904095842e025210fc459043d01de03b8b90801303c400445e9891217a251bc011049928d602480328cbf0ea432f464b8752192a505c3a507521972344c68900312346468808d0ea928261c38630834f137426f81a68e13066438441bb88ba0dbc1bb836906d606ec29546b9892e122c3be86b893f700c41bb41ed814a1e0a062c251002a00340f680c500c925ee4bd83ad075e1a4a4bdc6430756) (ReplayFast.packedGroup 6 0x2f1c46c80ce810703d426b870504b2145404680830d422c2c3bc824310aa1c5a041c70504b214540468a6f0dda020a07ac487010603d438282590a2a023458580f910aa033a07cc70504b2145404686a1042e12e403580c10d6213aa07ac06b0ec617943d8406b8756101c3d88b0b066204ec09e804d04b2116c3828515011a2904350836f11b20f8c0678535140a017c0818b8f0b3e03d40c080f90922080c28b806b044d101e10b8259080e1c140468514889713ac5b64267846212da12fc5990f6108a609a8a62828b01c42d0406b8762083427482570452002c57c85ed089205fc3a684f5000a309c0a2826704be164c5a4830309fe112c014806a8817102c26c8498831306241b886ac82bf057c30a462f8c5e0d2c31a4681866a22ca2efc39306ae0baa007c00f0bbd17f63768920889f24cc09f42f7814629ca112c137026a1a02101c23b09a617f410181fb0d82134c00b8225089e0bda112c48d090a0bb455684f708721ed427f82c903fa089428646c1802e055426986c10bfb2e045bc85fd151a0012360c48d090a134c00b81fb0d8210e415884f7089f05f422780b68d7f05d401c46b183161ec226ac4d515962ee2322c4a70c8913460f2881d039d00ee268803b15ed0d160e6816f826a05bc1a289d08ce3074433846af931a210c16c82cd108119c60e686708d4304f409d80188d3708ac25482308d230c945a0468f89ba0c6233cc52706e919d64358871073a20ca29fc9cf0ee2280a0f7c1ef0575105620a853f0e8d19a620e87248ccb018c02f85e505c21e92331cafb0025196618e83050b0517fe011803716b601c449f43dd87ba280a2fcc1cd03a217fa1eec74b12220de4487415f87ba17e432c815f0d360df4415465990820df441445f98f3a05940b187a087bb19641be89070fd220b212ec2e507ba0cfc588415d89a609d400282ed02ba097427b45f18bf217c232cc69b12d5194625489a68c97028c51a44b7891212da324c36d05c9191e22181fc8c8b10ec26546418bca1d8a1f9c3f30c161ba2319c17504c918b61c88a9c88eb0edc23a86d10d61101e2038019027a10321f9c45b07e604ec205460b89262044539460582321e122f7cb2b11920c422d8c4a90b61178e22c8a068bc329e43f845b189ca1d622d3c5bf0bdd167e380835e8b3712a43f6821c8ac70464109454b8b0a22a2294c1190d4d12d626e84b4896f124c24b897481871bbc0614075805e01d224dc519062d031645c80c488ff040c1e040fb84ee03ea22bc36f0bc60dda1b8c2050253049425783f906e204a422e84570ae6105a22bc12506e204a425788130ba21ec4585833105da01343aa85b308ae030454b876302d61b8222bc7b10e0a2c2c512836d009a1d54387827d01a2201416283e303fa2db422b828d0ec62c4c3e04457929221cc48c88e101da228a20bc85f1229102615d85a9067e2be2094c4af081213a409283710b3608b4094440988ae18d21f1c2e10f610ebe00b88148717040c1f1437385c20dba092c12504090aae1ab838d07c9049609282639416249a092c37109d2098c23c89270c96049424f83a90c8d098e13182ab0cd10dc6029812f0cf90a260a88638824b12cc1f4812484e30e34274810907ca0d541e0426587ee0dc212dc7a70df107ce26b83b707ca0d5c2c9800506aa2daa0c3c02d164d049658e85ce818f1b7c476409389d21dec13686330e0d015656d829280a705440098638807711fc2dd85590731004e04985a701260e2c0298093007612bc009823107de12dc2e885d30ab2031c02a840b09b213740f984ab0e260dac43c8221118202b2063c03b012612ac257801304620fbc26981e512ea031c12d871306d20bfc3ec8ab1082e049409a8964824b049433a40558fb6061c4e88054848f30341f0409381260eac009849d0966175c27e85d314fe1f9a0e7c1e50d42091a0c2c83107c9024e13280930706004c24e84b30bae13f40e786e90926020c2058bb90c1213740c241cf812612743578bb8812712dc2e881cf002612dc2eb84fd06e60e343748493093a020c20584dd0dc6024c0c2c5e10ac1024e30482888027024c1d580130076061413883af116e004c01d8271075e2bb43ed43af89d20e3435f41858026024c0c28511167a0e5420483af116e004c0c2851101262cf41ca8409075e1f6c01c8b3d04ae126c04e88a506e9126e3a78186875f0f0442741858126095c0c283958926293c1ba4265893a073c3a94207892612342cf409380260e2c04985d10966126c31d40938126073e56f8528830b1da42054093802600ec27481850706081c27480130dd2124c04181cf00262dc404e8093093a2ee45a2864a830b13a4009803b071a0614103c2710d7d061600986e90926020c2748185039f144459e83c113ad061600986e90926020c1b584e9071a2dc40e78093014a003c0bd8184812713a43c940138026014e1c48626802712bc13284af075e081c049801300f6014c007854a80272cf401c8755019e004c0068015072a1c6a103c093040e116c17489d907fb0014143823a840f024c0a5c5ed15f2010c0ec409382960fbc041809304ae12bc10388cd09ba0a5a103c0930076052c1fe8039095e233426c84dd02f2081a2a5c3950a430ddc0518b26840f095c25583ef0526081c138820d0a410ff612b84ab07de))) (q (ReplayFast.packedGroup 6 0x4560c681490a31042e0a4818d1096019c18e811481ab0654469884b02fe03544d9819d058a042c226419d833a26c428c818c833b03544d9884b063a06aa06ac17f004e043c01f884b032a234c00e818d07860f5c1ed833305b624f44db80ab01e2171437580d50d4a24aa0cac027021e00fc425879f15ca070c22e819512b606844d987e5033a05944d041a1821e009c01f81c315ca06341a3838d090506560878027007e070c572845d10961e7c0d081950fca26dc4d983210357019c4d6419587b2068a0c6c9ad109605244d7818b8596189a0a4c38d021d019e01f810f078605245ad87270b0500fe08783c301a200fc46980df127a24ac07589ad00ce26cc03c8111030714ec5af8b5b1095019e4d6803f11a624f406f892b01d6038408780d10786009c3cf884b004601c4088853b16be00dc16282d70ec226d41998361061e1f9201fc9ad007e01a4425403f821e019c486802901a20f0c013884b0baa26cc49e828f0a7614e45af8b4b0b0200fc3b089b906060ccc5d44067821e03441e1808b181a26dc425893d01e2044429d8b5f00ce16020c0c58100d217320bdc84b0b021ee45ba8b4711a5002607880790b1a163c0048b5f0a6216045ab883b11a607244ad8b471341052601383030616070c469412b86f616bc4db41158a3226c2087c3b7021d044e368837117b9043e4c589b681e70294048836e81330b844dc407f88ce26ea03bc30b05e9019e16287610a321e1c4d88045873a24aa013c07f11a6212c03d89a100ee26dc49e80271366019c04c899d008a0654342409981e20f2c19080f30a62074408a404580fe234c03d89a100ee26dc49e80f1004e26cc1e58321008a019c095817b047a26ac13f8afc812b0c2c2ba85ac80ef011403b802700ce24f404a89ad109617fc2838531021e0524469893d013224ac06988f1005a0114047811301490266089804500be02620a4c113127a011402f80d51256026604c80c8822703444d68045127a025403b802700ce212c2ff85070a62043e08883c30771025607780ed1356025448640e987a6044c05d4045935a03a44da884b00fe234c49e802713660f4c03d89a1008a01dc08785ff0a1214f423b8659137626c415185190b721074175407f927a26b4425801d00ee02ec2818b4b004e26cc02f830b0b5a1f5403f40e9829203a44d788d31096009c4d98077135a1604281852d003a0c2c3cb414981d226b4087c07b1342212c01389b3135e0c7c03380610cd6103c23b846f137503a602280610f3e26e416f84210b6d011602289b7004e26cc1e5893c808b26dc02288d31096009c4d9832100ee019c074858d021d03a603b8b5f0b01011607489af136e009c4d9807b134201140a48477137505264db89b1127a03c403d89a11096009c4d98181133a06c40a484f8830301ec5fc8684808b009c4d9832100ee019c03080450e2105262078780808b24f401389b30b1a2cfc004807b1342212c01389b300c206dc4dd804505f60a64235857c808b01ec4d081b1008a2672074c9b7029206044d8818311a601ec07489a0808b01145578684830726dc0a4884b030226c401389b3064201dc03381830a1214f40ff834e830701dc2c04181804e26cc1908077030216345af857b0306268403d818b11a5060e0db81b1109601dc01389b3135a008c182829d055e059422a418180ee009c4d98067069e0c144d64149804e26cc4db814911a601ec42589a1030203a44d886591359060649e802713660026004858881d3009c4d98477137603a44dc4149927a009c4d989b70642002403b80271366019c2c4810f869e042e18589ac80ff06044784077935a009c4d982d51095009e033807d11a6212c00e8027006e1d8403b89bb00fe2684425807d11a6009c399801d00ce00dc1628668804f24f40a485070a62140c5a5850100ba212c49e807d11a601fc4d08067004e23c406c87c50db2043c0c1895b02fe09fc4ce8723023e26ac119870b017e24aa013c5031696212c03e88d3003a24f403f89a100ce017c0c0803d004e042a0c0c0d101aa0844495410b830606044ad407780ee26d4085893d01e201f4469832f00fe26840db8077136a26b43bf8b5f13720b840c587610d0a070428c89b10d0e05fc56b418b8b02212a03bc9ad00fe26840db884b00fa234c00e893d00ce0b5c05d850100ee26dc19780f10ad501de033807f00fa234c49e89ad1096007416b80bb0d0a140c5a589a100ee24ac06a8183007a06064ce817f155d01de2818b4b0a0201fc4d081b7109601f4469893d00ce060403b856b135603b4486880d0a6a03440c182411339060602f832d065226bc4d882f903160ee20a4c0eb01da04f649587871219042e4db83d7077102de0e581350ba202dc2ed40f981f20f441e687de81f31c7c1e785c281eb131c4fc40b78aa215642b4818d073207dc5ea81e30b21020e25384c880af134c02b8083027605f2041c491091a1214247840a80af123455484db00d6116c04180570359020e26d845b010602dc0d58613041e0c6205bc06b08b602dc18880f50e3a07ea07acb47021502de2c380b68107116c0318083002a0c0418880b7971e052405b40838276123455481ed00d70964026806b0e0a145404680830a3a2db42f18a0513a6018c17e817d0c81020e38282590a2a023403580830ec6) (q (ReplayFast.packedGroup 6 0xb5c169888e833b290c16c887c832b22b442282d705a226f20c8c4e70ff90636450835e82e726040b088708257158c15d41258d362ad2087c927021e0e0c1f48377013a06ca087c383031a04940b985730c4a12bc0878a6f02560dbc593811d09ae13a4133820482e70e0c0b9810f06ee04bc04e81f70abe176c4094173874e1b22092c191024a0fe40c68383095e12741c484b30ba2173c2d283a9070e1cf40ee812f00a6194c1b7848f09120ddc1ab80b3052a1d0c55688cb030e0b8c0b9844283230e0c24e819100a604bc1bb809d102e12ca0c8c0870cbd063650583a507060e9c24e84b30c52174413c83770ab21a5404e803903072e7c355418183a2186a0bdc1cd0cdd05de0a7869282972e5c355414988ba0134462413d842e0eba099c4a71589021e32180870b9104ae13c845906de0ddc295848f01c20eea08ac099164d044655c85d30ed607c2087c5c90025042e22085de820316745cb40f3890e081a05dc2d7017503c61fb869e81d724d41d640df92c61a0a06cc48f0bd10356104881c812709b4049814b0015034e02b82a0819b0fac39f40bf95e2073a059c357071a0aac347864d15c902ae47b84c711f902a642c84c710c502960378094813f253c4a582cb1079026604c83910c7902661c68635074a23ea046c5a51045020e21d8082810f00c407940858912125c1b585a680ff09bc3c9407993ba219200fc137003d01965d98b0506e901765d988a680b30e54490402581ca08d403e802480a312744558307068e0bb455b4045805a023406f80a48083118434e402b90ea058c4f64027963621d200ec01d004e19f409b80278ce205040eb823112d2007e09a8602803b075c0a0863f044a08c44b4401183b212d2006c93d001326b400489b1003e00444d983cb0019004600f80f1001226c400e88f1135a00ac020805900220b1416d884b135e01c401b8b5f0d21009618780ab0de5004600f800913620114012805d002224341e18041001226c400f832701e2212c0a280d11071004602c805d07b60f0c00e88f1135a00ac00489b1003e009c042858b00ca03444698381135e16a400a8011019a014423c804e80bb010400489b1135a0a7400e88f10056007c19380f1004e0d7c1b28303066600945a0857b0ec20ab202cc9b5001226c44d6801f064e03c4020805d10950106425801f00b201044d78379013226d202cc01d135a007c02c89af042616a202cc059001226c4193866b081e198403f40678a3e0d7a032c3090b21007e00f80d480bb0b5c0388b2d0175007e00f89b6804b01c4425401f876e26b400489b107860f5c4d9800d807e212a004c01d11e2035449e800911a6036401281bd0012234c49e801d11e2036401289ad0056035400f830310961d840c04009927a01744db80f1001a0c344d9805d00ca0344006830d136624f402e89b707960c8403c830302160d3c004884a80bb017404f89ae80cb24f403c89b7021e0f2c088405d927a003418689b30606007447889ad017e24ac04380eb01a602a4080805d00ce009c0328109135602cc0da89a1032223940bb4101803a23c449e80bf1256034c075808700ba019c006830d13660c0c4d680270f62038c12980a900ca04244d58179016502a6163831f053601e4015856b16822c1c2d08577167e0f4415780a90266128a05fc06708fe0176006830d136624f403c801d00ba23c2033c00d061a26cc49e8079003a23c419d805d936e043c07883cb02220344069892b070220e4486400d927a00744788027020226cc03c805d00c60cec4db810f01e20f2c08880d101a60144495800d0191017602e82f9135d0176425810113660c7c4d6829b022a0ec449e8079003a23c401582ed16b619ac280805d0942019c1e183d1077a24ac04380bf09da0e7c0f083ed1579019e08089b3135a2d6c2838531022a24f403c80670781045649e8101136601e401389b701e20f2c087811101a22c8a087c1831359042e4d682c5058e14644d74101927a007c06ac01d06ed027e19f8aaa804b26cc00e88f1004a26b42d6850f0a4a027c00e88f1010a021c09e401f90960cc400e88f1004e01c400f85070a62035406880d91646234a06ac331004e0d8c1e183d7022203c44db401f80e20074478801f0662009c01b82c506c1019e00e88f1020e040c486893d1256034c147403f96b61c9c32c401d821e007406a89af007e243403383df020e2b32033c0d5135e0ccc03382bb01aa26bc00e8a3880cf03544d7804185ba26e201fc0d5135e00744da803f021e0f0c013879f020200540478091011a24ac02080671366042c0bd85070a6204ac1ab81c3127a1534469410b86660b7455040679096040406a89af135a1e7c0338323084a26ea020c091011e005406a89af135a00744da879f058a0b4c0204101935a00744da810105ae212a080c1011256212c49e89ad007e043c1e180bb0a0e14c42a6823711a5040608089b7003a0dec4da4101803a00fc403836e8177008c05d40d5803a26d406a837d1219035600e836f012226d41bc8c0d136d01064d989b906662a8200ec9ad01aa043c425819511a606341e1810b13660f5c199893d136e03c408a89b1073a24ac00e883b04fa00fc1088101135609fc56e89a0803b01a400e830901e2009c3cf85390a6e2d2c3968041038e26e403286651341) (ReplayFast.packedGroup 6 0x13a412a845d08f22db40268541146e274c0a18966825304a431c41af8952132a0d4c3930ca1023604681d10ecd065609b81948343094c461419d8692189a059c0b316e1065e1698626832b0744178832b0ada16ec53b847c831f111c02c416f82de13a43eb800b0ce606520bdc1d712d104ee3108ae913c9033636780cd0d8d0496092834281e31cd45e840dd874e135205fc1df093e2d4409780130f921f42052cb7910ed00ee25580f1027605fc05f80dd07de12bc052803b1241029606e80f107de12ac331812f027605fc05f8813014a175c27e84d50b4615840e6891f016d04ee07884d307de12ac0f2849902f604ec305417b81e20fbc2558663025e02fc0bd818f014b0fbc33184af04a608c40528153089d063e30484d482f7037407883ef0956248405f84af007708c4257803b014902fe05f8802827704ec319416f80ae231a078c8130ba215641f78663025e03b206ec3ef102617442ac85b50cc62b8c06e816f01e2125c0f386ef027d03c63ab84e1087a16d4426836b0826028c078416f8cc604bc5cb860709a9037625580dd15c62dbc05fc1e504da093c05f40f1887a04fc07880f907e1044609784d50222154c0e68229074e05ac383816f0d5104d622c831881bb10f409a80dd02f60cdc1f7819682f710f4173813581ba03e615c847081bb0fbc21e85b5095610c43f982b9056e2cd43ec82fb0fc5029625583ef03ca134c4ba403b8956200c211844903ae00ec4e284ab100617e201dc03b0956200c0ce843b0d8500ee255880303ae05ec33b86b3007604d426a811101f2154c2b785bd13be063c06e8a71064602920cec1d702f627aa0cbc4ab08e210ba0cac45b00ae0e820c8c3bb088903d607a89fc82e3220c263888682b329ec1af40a981522182099c01314de1cec33140098ebe1d740ad8949001204cc0a7861082671d7c31d40e3866a268a03fc25704de030403f80e301ca05643948b64822f13a43aa838b04c103b65cb861681d302641bb40c78fae2b5a05dc4a909a102c61c78024812b2e7c30b4071980e06ba037ca97096901b656a81428087151c313402997d60a5a012c4e700860094014813300bb0d7c1db86271326262c0ce4029805201c41b7837701462c9c54e815b0f1a010c35f802900e20dbc1bb80a304ae2c9c54e84e702b61e342478a8702f2064c0cb80c7052500a61b7802900e2139c244848f0992100c5434029825e01c427387fb02820ebc1b78377091e0bdc4758a870346047c0cd802505fe010c014835f00da0edc03782bb063601740ce81710ee21e6a037c0f700ba10a418e832514a101b6021898a8053009427382ff06de12242648043058a04cc01482b1037a0704161831b00ba23a45ee84a108c20f9a02ec07100da01bc02e8077911e272c0b18a0080bb034402e406f91ae207c0b188dc80db21f44e1816313ed0176037809500ee0a74395402989ce04cc038836f06ee0bdc08b848f04ae2a1c0bf8a9d00ba0344021829311da281411983b7016203a41ee853f0052246c1be8a3a805301b4014803d0a26143c4a0885716be02ea074c043153a23a45ee881b07661a5a058c3b7131614fc45e837d11c501c603880b104b606d2058c60500e2010c01284e70c4e06d404180ec80e302c4021802509ce2a7413e898b06ee2ecc08c807101d2020c12d862701db0afc3d440e993160642038c9091332261c49d884706fa01c4076802305ae263c31380e90266070c0d44191950a06ca081c3b30cb902c602183b6815f06f42d7404389ce0f8427383e5015e0614012804306c102be27383e107ca096c057814104aa07cc482819b0526042417740af84b602bc27383e107ca07cc0c28a9d032202c43a8819502be0a2c14385dd03422a5c0c98103049206b608586390c2e07843cc41a1967a0bba0caca9d02b5042e09b8638815f02bc15286e8815f1d4427381bd05860d54378402589ce2a740db80b1004a22840ca83570342071c10185ae804b139c0db82ab036e139c0c281b709ce0f840db810b004a02bc54e84e701620ddc00783c1167a07220cac4e707c9042e0db84e707ca00940db8353025500960db835b004a09e4204402589ce2a740db80b106b61f1c43d8257030a06840128914816302c41f040af89ce2a740a086dd0106042c22c80af0bde068448a819483431434279837d0a0906563518a9d08b22bcc08584e7010617bc3fb87c70a660f940d68627034206520e3c5170a1a0dec27941bd867e16e421f8a94836f06dc1bb800f037a2c9c01885c8837b06dc1bb857f038e139c54e8627039604dc00f860d04aa073c0de41cb89f62284313800f153a2ecc13c81870396076628c85a90625072e3578853039305540af41b786ee095c27381b7038e07240e58627039f0e1458a86308397072404e84e70a3e095c0db81bd003e077c25281f50aae185c1c383450c05072604e84e704ae06dc0e38a9d039206f433381f70aba152439e860c8393187431341c789ce2a7412d851b06ee0dbc04e848f114207240e384a503be07d42ae85570a9213c41f5873d0c6d072609a81370cce105433f41c78c1a0efc30741c385ba26520dec50d14f506de56983ba836b15fc1bb41b3826e18aa0d6c07d005e241402741ab880611120d0c6270be2001c44a8736804b11fc01240c7835e031c0d2419d833a)))) (q (q (ReplayFast.packedGroup 6 0x9426384e700be018402185190256095c543806f00f60c4c22f40fd81fa04ce03280dd0ce904c611d848f0253131c1b741278e6204740d341258a320c44091c1b706bd03de07b8872821f043c4794121892a122c21883410fe9046e49b8a69073a297206bc8df1262035c47b411791120e74447411592ae25441ce892482271f2c494839b12d904461f08185078103f607e8a2280330e344fd811d0031043e412818b11e901ee11d829709c601ec0cf80108207225c445883681fb28a41ce893081f302c409240f781c628aa01bc2c5006d03ae163862681cf0b3431340e3859e189a06fc2d10c4d037616a8626806b00d431340cd85ae189a062c34d0c4d03061648626817f0b6431340b78566189a04fc3850c4d0256311862680af124435c4053928a131c4a64049813e189a01dc7c30c4d00a6091806c8017002c31e401383a21a2a005c289017e00ec1448013026604bc0058029102617442ac814b0ba6172a014c289002604cc09780bf001600e4035810f102617642b385d709fa17442d980c10052049c1ff85548027098c005c28900160124009800b051212bc029801d0c8602fc01d80310dba111c2fe401380160a2402b809480170a24009812f016e0314102800b0cae1352062c289002604bc01d80dd0183204c2e885b30ab21b2c5cb87d312461aa40e8816b0e0e1ad205bc0bf102602dc2e98a7f0cf502de14480131026174c53f80b702221ad204ac0bf118e0252059c57906e9014e25780b300a50126257801d009102ce22c801d0505025600e8459095e189c01d85ef088e08c43dd4093813a114a044c6790931011e02380e6810f123c25b407195f61f441b784c706fd00a655f80cc8017002c22d88c700d609a4014811702de01c40cc880f0402022458b40719272002a014c3f30017021c005807104e200a2038c029010e01c4005880f15f20d741aa864f045902265c48b8f15f1021e0148071036a021c242848d0c8e02240498af9109e0b6c5c7842e81272c0c1fe408983e61f1a043c1d304ae0ba40cf80e5010e21ec07187c6810f0e34014407187260092014c0b104ae01c404384e9045a0224014885f034611243ca408980e2067c20b4087901e08ec0cf82e880e3095c0da84e901ca0e2c0388129016218f2038c25701261dd2032ca1714220e744974051868207ba027c0f705ca189a025c0d906dd012605f803b031d00762b980490722009400e83b704b60524098401d80920e44012801d009608ac3ff404b80922d841c8800f030e1d22024c01d0092012c027863d00e216d403280eb070612c42e885590c860274028818280e30074027863d06e21274025846314121b8a032c45900960dbc1bb845709261dda027c04f09ba0aaa027cb7101fa00b41c68457009715cc0748049003a0edc027811300e2012a027c3b7009e027400e8065009216d422c839515f603ac256822d024208ec24c836d07f60a0404386d111de245c1be8a1e810f02242594071803a044c1db801d00ca08b448b8a1704fa0344162887100462d344a3404b84ea012a027c0a30229012e1178189141901260248573009601242b980390342097a025c04d00710126024838d16e202cc3a181eb030d012600e804908b218f41b8810f0bed012631e801d093a0dc408784b10ba21654025846317ba0122025c099010d0126504863106ce0d1c18882ed073d0076027801d04b608c4025401d809200741ab804f076e04c2027c049003a0d5c316807101320ddc0278039013a18f440980898ba2156404a404f828218f400f83b7009e043c4cc4071803a0224038802f13f60b8410f40898b920b842064071803a0d6402583510c9e11642da862d00920d5c09f86dd15ae04742fe889905c21fac31e83b708b2204c08785d70a7e13f404488e8809716d400e80df05c20dbc04285c8809300741ab804b00e20e0c1c882e1046208ec225823101be05441db8049146501c60a481ba8097117412a804b01320dbc2478a7b018201342908071051a17843aa40c1813206ea025c45d003a0d441ac8a5b018a1c1c0ba8599018214a412681ec80931f6c368401d803a1174024809907f501262da801d08ba0c6402582950f6214a40e18048809f040c368404988ae0e44556830105ce018c19e80ad01f20db4022804f0092296c11840f986ea2b9c3c1404f85da0db4007817d009208c412a87310fd6202c27b838109e5012611d87af08361e4200ec1c9038e03e42b9801d0b6a116409a8ab70602018c05680490b7e013c1ba848f096e1f841428230809f0c04030802f009e00e4288809d08ea204c2e885d30ab2172c0c1404988b22bec3e883950dc900760e481c70ae6012455682e7088600740a0811b03be05e432582650d1101260e385730626073c0ee801d0282046c0ef804914e605e413241df82a2249c11282b50da9077604c836e839f071c22181cb81320baa0e4c09904f1071e3b683690c5a096c1c8857305d60b9421f85b9026305040eb898b003e17e44b940f981f211b420e809905c903e607c82eb05ce0db4556834102620c4c21a802d084a11bc1fa855b11cd03e635382e701f22dda0a8c65b02a2118a0e1c49711361f32056c585085a02b20e0c6270eb61eec0dec333025506de24d8333072d040e08183a909a902fe09480bf0c2104a60948204836b) (q (ReplayFast.packedGroup 6 0x5be272800a82db12fc0054163897a002a0b0c4bb00150566254800a8297129c005414380121ad209dc00904ed04c60048274825300240ed411f801217ca08dc0090c3d03f621d800a81e310fc00540db8012075a06bc4410015034e263800a815f132c00540ab899e002a03bc4cd001501ce00486ba80d3002435b40378982002a011c4c5001500060e5800b0046014c00d84c7088210fc0348037000223ac39a87f9041a01cc4b789d513de007c3c481a50c2e011411c4073801215940ab8017026100060058009003610fc25e84c7134a15940398001092e04ea039c00b0252006a034c161004610dc23e402382c6014c034800b04b6006c47586db023e267c0d8814102fe0e441d7801d00e6071400089cd097a130c21f8b53034619244df82f911aa02bc1618023138e0c2403b831b076a05b2034c05302ca265c4af80ab002e01a2055c00b087e006c26184bd07220dbc005801b0ff20e44000864904ba02bc4c5899480df00241154069801605944cb895f087e055a029c00b16c2002c47f80ab11f20334413403d84b6002a01bc0090456006e00580fd003625f451584410215006e00580fd003610fc1c88a908037006c3c3800b01fa28ac22083af122600dc06d837b144d00de00580fd145216e450d837d01a500be00480f08037002c07e806f00a605fc1288a2b088218e409b897d1566050c00d802f006221b446f80d700d200f45f2803680df03f408d806f0352002a08dc00903aa1bf207ec0db144e21b40668a1281b7002c1c7806f931601ba069c391144d014e00485f90dcd012600583830092131c02986550316250a065c0090bf205ea059c0090282007c2fc81d712e102c61c7800a814f15c42ae832b0f4604dc06d81f680e3027c31a4055801613941f04007800e1ecc0c587aa80a325e44bb818b107d00961db898b02e50046476830f06bd00260058051002200942638009072202c41db80550086146416082bf00c6005406480fc80ab002c0128051098e01540088071014e02141ba40a78016009402884c7072208ec05880550022139c05940718016009402884c7072208ec053801100aa02c42738071016711141af84810775029e0058025072202c40c64071801601440088025072206ac26380090162139c0a08075026a0eec429824f014e2b6c2cf4055801600941c880510022002408c82bf098e02c4273804300aa11141af845901a62bcc429827a80ab002c0128051098e0e44008800902320afc021800b004a0db4028801100120e4405884e7088a0d7c03880d30165014600580250722002402884bf0381014600580b1004a0e44004875d00a209541278055037a0d7c0658921081a1ef424980b3806202ca065c141003e052a03fc43306bd015608d805700c6146419f80cb020501460058009004a0e4402880570a3204ac19f806300fe040c108837480a3002c0128391001202c43ae81fd0dfe01440ac812b09ce05bc22c84790dae050423880550f2905be0058025072202c41af4159801600943ae80b1072207f4199833700aa05641af414b829621220acc00b09ce116423c851102821e52028c00b016200941c8875d03fa139c028816f16b20a4c0ac885282df002c012800900a2018c1c8807f06ea1bec02b8519067e040a03fc00b004a02c40048063072229d41db81030a32262c0b74051801600943ae839100a2046a02ac00b02b61df4249882080a3002c3ae800b004a0e4405884e706ca1b5c02a4009801600941c880b109ce05d43ae8009097e0144031807f0e42046e0fe81ef00af015c075c1831489015e0bc887f01d6221a028c00b004a0e4400484bf02ea1d74058838309ce046c02b8051030603ac06e81708307294c0c5889080a3002c08d8175016201441db817d931629a2028c00b0162139c012839102ea1d7400484bf0236014202bc87f148a038c51e805180a2147c31040518a3207f402884510b5e0afc08180570fe2022208dc00b004a0e440ba80b109ce019c0fe800b09ce2a1c012839101620d7c12b830f0ee61d52081c103113a037408d417981ba038c51e4009801600240bac00b04ae00941c880b109ce131c008823b02ea06441af4175801600941c8825709ce131c11d801100860b0414b85110fae11120b7c16f10fa223c075888482df05bc06e80e3147505be521818b14a105ae00587cf0c8905460e8861e81ef03dc510414b9322062c4c4414994421ee42f280f6827f216406689de82772c4402741358016096c1af41318586013a096ca5114ca037c44740b980160e3c272812d04a20f841d88377013a185c05c85fa825b002c272838f06de29f4080c00b09ca2ccc59d811081cb04041ea407b892e091453a8aa680df0edc514406590de28540c58a1c806726a40884011887e02c40088721151e009426380b1087e0044098829f1142214c273843b096a0a5c1278257006601f418b80610a520c02019c721024605041b28331019619d400f8065031625e2008c06f087e04c401284c70162139c25380430846106428c801104aa0a44019836d0c0201ec54f80e502321cbc2d780fc81cb0954072823f140900ce2738025098e129c21f8131016201bc02184230832004412a889f06ea1bfc03d84970336064c019812c8023010c28c8011150e0c440958511027501be21f843b0262) (ReplayFast.packedGroup 6 0x40a003c02b000e18d2013c0990025001e01380070056004c04c8013018a006c11d835f034200c401b80fd16da01b2018c8730f7227ac0b28ad91305009e0098099005600c41af801b004e056c0064031800e00ac00980310a3e056c01b8b7502921ee409e81b1057900c6003815b0476004c0188b6d009a01ac22e803716ea05241d785e68063003409880130706036c03c87b90d0a064c08b8ad711b6073405489e10316277a013c19d018a05dc3624007800e004c04c815d004e01840ad82c100ca01cc02181a10d0a1ee4018840102c22d52032c013000e009c0ad800d01320184160805f005601042f88149088a1f442778375021e010c03a8a75117d009e003802b02b6004c04c802700821a9c15f81490c861112013c0130132046403482bf008601240d08365066e009a003c02b00ca05ac0038013047602640b5814b008201dc0a0802908ba124c092818308d2010a03bc1290d09001e030807300c2004c04c86a70576017c021804906ea01f40cf8a75000e022c2fa40738026026408c857f0576010c0d0868480d3003c0aa4065802600ac04c804100ca01a42118043002600dc0d0806d08f206b2034c02b00820194597814b015e137426f80690342049c036c141003e06ec4b44069829602bc26e802b0026010404c8125008501961f780fd12410106009809906be00fe310801a805702c40094027804e0432009c03f002601b40c881b1005602ac0ac815b0c760724386402b807e01b406b8065005601cc36981950d9d00ae01f80650082004c0e2802b00ca00fc06b86cd003a02dc1a586c8805704dc38185ab0a9216942b485450b76059c0b4847d08f6053401584650656029c3d18ba7079a03bc0a24065807e035c036816f034a01dc0ad8489001a01a40a78699026e024c1df4041807e28bc06b806d0082069403280698da62c5434e4065802600fc0368041034a056c0c881b1018e206201fc0c90027004c0a5817501e201dc0b780648027004c039803f03a204fc4f3403f8166004c03980d70da602340ca834703121b3a009c0130122056c2df8159034a02ac0dd8969003e035c032402b80d20d2c00e8142802711b43b286850f7200340a7802b004e004c42c813f01ae0b741d7801b13be0b0c19f833913d2278c1e3803e8027004c0ac81a500ee137423b801b05ba01fa013c00d004e00aa05bc01b03420d7c0368661016e025c048800d017e0b7401580c1004f009c208878e81831b4c0468072817f06841af806d016e025c04887b8816f01b406b80b3815605640ad87b8812f050400f80ca81231cd40ad85bf02b2069c03b406d81e205d2032c06501220104464809680cb052c03b84dd02ea0104032841d0246006c03680bf1161019604b80418082052c0ba807701e2137405980b70e8a006c0918064816f01040ba80f1019102ce020817501e2107450e8b8f0182006a020c7dd016628b41dc85c1025228c42a783b9151e1a0408381a302b61efc02040b3816602dc06480cd0342006a066c347019a035c17540cd8d9e0f1419586d281930684048c091003502de3b285bf0d1902ce23680c9143a206451780b70166137403b815902b502ce51880b300ee05643fb8953026e25fa05bc0d7016d02ce26f80b30b7e00ba064ca2f019a056403b84dd09be032416082c3018e035c1d7802f01650336517815b018e03260d883330a9d031e16082c301ae0ebc3f7407f86661bdc03f40c181ce038c4374097812e21a40668a0e812f030406f88668123024443780dd142902460cb80bf10cd023e03180c880db006c05f885880bb017403680a9031603d2045c195023d01b606080cd10b9017642d89f101be27d2029c12d00a62214073889280a702fc0718a54802b014c00081cb01160054036801b036e05cc285804f06de06bc20e84230a32024406c806300ba03240c6811480bb006c0db8173009e108c20e836f01b2018c03780970fc204ec28f805c80db006c000806f00a6142c0db801501a60db407581cf03ca072c045855b092a023c0a88a6d024204ac03680eb0a320edc08180cf00be04a40e9406d818e01b20e9c01b0a1601bc07581510f29073e28c871504d612642d780630a4e0844081415184120f2200ac00102a2006c00080d3039e16dc15f86f7002a0a9c152806f0582061c03180cf0205073e00d80d301d5072e0588188835f013c1b7833f092e09aa0a8ca3f009d045e22c84448117000400d81710046224453380cd1489000600080530132062400e808b02a220ba045c50b00362ecc045820b0b0a1e1c60681b700c620d408b877905f5054604c81af0396072419f8150839703c444841c984f20b0a0d7c88d06fa22020a8c98b111d0026004815080270024009414980120522005c1af001503e607c800a821b002408640a98152002a05dc0bb0015071e0048ac8838700245e440f581ea002a041c083001506060048180837700242fc41b780121a6a0dac009179d06c60048564835700245e340fb801203ea0d4c5b100150576004815c834b194400541a38b36002a0d0c0090bc9067e00489548337002435e41998a5e002a0c9c0090cd906460048472831f2ad4005418d80121eb20c4cb330015061e567800a83072574005417f9042002a0bdc76f001505e628d800a82eb2a4400541738992002a0b8c4c30015))) (q (ReplayFast.packedGroup 6 0x1eda009c00f00020012008c00706dd003e00080990042006c0b9400986ea001e0108001091205cc04c818f000e00240de80048013001c0008489031e0edc010817301320dac24b800309a6003428c826b011e040a003c0010912063c1db802102e60264001851f00ce18840be400180460ddc04e8007004205e4011800306de00043bd82530146002c018802f006600240978007003a2bb43e54009800e007401e80030c32117a000c02306de0dac3518001092e0094003801d004205e4001800b001e013c00482730496055c12382268013008c0278007004205e405681a102ae057a000c09d000e007416e81cb0c5e0002003c023002a004c0018021002200240d0800706be11e40dd401580460ddc00b800309a6008c51f800b03ca009445a81cb0bd6106404e8b55002a00b40ec8620802f002c00181e509a6009445a81cb0042006428f809d0c420052009c00b0046000c010801300120dbc033802900a9004e0048013003e0064007800300160794010801714e629d4016835f0b3e11e42708aee803f008c01081108027008c0948009000e004c390401980460dda008c02300be01841e0805480070044010800b02b2000c04c8173003a05e401e81cb030a01541b983b110120aa41bb849706d60da404e8b4f078200cc0d582270032185c01c8113037e0602008c011013a000c00e861715da1ce2008c0e9000500161db898b14b229240c588968007000c0058159003e008c1b7800500160564008848f092e22d4011802b076e0cd41e081ab017206ec003402b8046000c01083e10c69001600580110046008401483e1000900a61b58021076e0cd41e08109181a04043f0852102a604742e4817a803f063c31a40118006004200bc02306dd00460e58634800b18d4001c3c3002e008c1db8003002200144ac40118786262a002c3c30319000e1d2801700460f0c00280030022164c02c85410282007c1db803a802300a40088374805302d4176802106d20e8c526802b0b2e2a2c00f8ab901d9000e002800b002e03441e183b7004607e400187870022262c44b891d12b2240401a8523017900460508028800700841e18005002e0edc001801104b21384011803706ea124c2028141003e00ee4c5899a806f00841e18005076e000c00880e1006d004600884e2806f0f0c00288ed062e0d7a014c721019d0016005801707860edc01180290076001404e836d014200540fe81030696033c022805f00c60c4c1608129007e00dc4964005807600a4005801707860edc0118213057e0aec03181c7000a040c3c380cf013607a44c2403b802e008c0064029802e008c014402b8046016417f40298a32003200bc017068e068404f83c3076e0e9430b898b1126280c0b280e4802f0f0c038800b004205640b9850d0076018403181c70056020c00b81290846106430a88770fc200a201dc02102b205cc0158017084619a4025401787860edc00b402b87860edc51f80168043008401d8279003a00ac0b78071012900ee01d816f0c5e023408d403b8c7200ac0b78021007a04d401d403f87661b1a01cc13703660bcc31b400780ba001a01bc151000d00c605d8006805f0354003402b82e2001a013c16d000d00960b180068047034c00340218046001a00dc1590015005e0cc898b00a5004e05c81ba801b0b9c004400b80de001a004c007009e034c02b4007800e06a400980990012005c07e83ef001608ec01580468013002c0038097001a1e1c0a3821b0f16185c0858b970aba150c0048166801b00fc003800d0476056401480248017005c003801b00160874540813a8017010400b800702a60084078800b01fa14a4211841b002600dc00d823b012e11e445d80fb15aa01440248137033d008600580270381006e00b80130036008404c802b80c6002c390812b01ed008607884230e42010a00dc0170356001c10e8a810336262c400400b8056001c11d8017005e009c01c801b0e4200c4023841b0016137c2a5401b800e056400d804d00c603fc083805b004210e428c813280b7001c11d8159043209ac021404d847600c4023841b084e03da023c00702b221da018c00702b200c201cc027005e00ac00b823b002600e401b80fd012e2db40204039800e0564110800b16d2137428c812300820c5402d8ab7036a01b2017c013005e0264485402f800e00ac0ac802f0042087411d80a4805f005c009841f005d00c60108876805f10ac04c80f68057004c04c8017000e004c0158721005e04ec26e80370062054c01c8493008e048c0bf4047921600aa01cc0071496030a018c017005600bc26f87210276001c0268a808057001c11d80170062002c07b84df010200e4023804d1502070c015404d820a152a023c215079100e600380310016137c07b823b002e05640098493092e00fc152815304d60db445d81c7008e00e2018c031002d00fe04380068063004c07e80370476025c5b6803e805f0d7c390851f0275005e009809900620fe4017844501ee0b0415f81b1002e055c3dc402f8026001c11d872100620fe40ac8383015a11140d180f3001604ec26e84df03ca061c11180850e6a00bc09c807a8063004c31c8635004e031400d823b0b8e0d7c39080ad151e00c40c6800702b20e5452b806b0b7e2b5c04289750dde1f32018c945128e0e04481402b8a32) (q (ReplayFast.packedGroup 2 0x14010800f02f2000c08c82bb00c60842002c00300420004007814b02f204640c780070b520012003c021001e05e400180010232003428c85af0205000e001800703ca002a003c00f0296000c00384d30111003e007800101f1003e000800309a6003c0088027002606e446485190e4a16dc08182431316) (ReplayFast.packedGroup 0 0x90006001410880010042003c0bc814b000e00340c78720800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23642 : (runProg 6 (evenMask 217) (s23642,get4 s23642 0) p23642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h87 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u20 := (R (R (R (R (R Z4767 u12 12) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z4798 u12 12) u63 63) u76 76) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z4875 u12 12) u63 63) u76 76) u107 107) u127 127)
  have u45 := (R (R (R (R (R Z4882 u12 12) u63 63) u76 76) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s23642 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1359,Z7724,Z1359,Z1359⟩,Z2590,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z6864 u68 68),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2946 57),Z5301⟩,⟨⟨(R u71 Z745 71),(R Z7170 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),Z3351,Z6040⟩,⟨⟨Z1077,(R Z7528 u28 28),Z1077,Z1077⟩,(R u43 Z2207 43),Z3644,(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6732 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,(R (R Z7752 u28 28) u52 52),Z1390,Z1390⟩,Z2647,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u106 Z473 106),Z6887,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u1 Z1675 1),(R u57 (R u43 Z3032 43) 57),Z5509⟩,⟨⟨(R u65 Z845 65),(R (R Z7299 u80 80) u98 98),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1986 7),Z3390,Z6116⟩,⟨⟨Z1119,(R Z7578 u28 28),Z1119,Z1119⟩,(R (R u45 (R Z2318 u41 41) 45) u61 61),Z3763,Z6416⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6799 u68 68),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1487,(R Z7808 u98 98),Z1487,Z1487⟩,Z2706,Z4930⟩,⟨⟨Z628,(R Z6924 u98 98),Z628,Z628⟩,(R (R Z1816 u67 67) u107 107),Z3114,(R (R Z5701 u63 63) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7431 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u71 Z2022 71),Z3503,(R Z6196 u28 28)⟩,⟨⟨(R u7 Z1148 7),(R Z7608 u98 98),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),Z3830,Z6492⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6835 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1558,(R Z7840 u52 52),Z1558,Z1558⟩,(R u56 (R u53 Z2826 53) 56),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z695,(R (R Z6999 u28 28) u52 52),Z695,Z695⟩,Z1861,(R u126 Z3208 126),(R Z5976 u68 68)⟩,⟨⟨(R u20 Z973 20),Z7497,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2079 u120 120),Z3572,(R Z6264 u98 98)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R Z7690 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z2503 u80 80) u110 110),Z3873,(R Z6568 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6668 u52 52),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1369,(R Z7736 u28 28),Z1369,Z1369⟩,(R (R Z2610 u98 98) u122 122),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),(R Z6869 u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1639,(R u121 Z2956 121),Z5431⟩,⟨⟨(R u71 Z751 71),Z7212,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1931,Z3359,Z6056⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z7544 u52 52) u98 98),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u43 Z2250 43),Z3689,Z6360⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6750 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1427,(R Z7760 u28 28),Z1427,Z1427⟩,Z2656,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u43 Z506 43),(R Z6891 u28 28),(R u43 Z506 43),(R u43 Z506 43)⟩,(R u65 Z1703 65),(R u121 Z3048 121),(R (R Z5541 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),Z7309,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1993 7),Z3424,Z6136⟩,⟨⟨Z1125,(R Z7586 u52 52),Z1125,Z1125⟩,(R u62 (R u45 Z2358 45) 62),Z3780,Z6432⟩⟩,⟨⟨⟨Z291,(R (R Z6804 u52 52) u68 68),Z291,Z291⟩,⟨Z1497,(R (R Z7815 u52 52) u98 98),Z1497,Z1497⟩,(R (R Z2718 u84 84) u120 120),Z4968⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R (R Z6938 u80 80) u98 98),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,Z1820,(R Z3118 u122 122),(R (R Z5742 u63 63) u127 127)⟩,⟨⟨(R u20 Z919 20),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u20 Z919 20),(R u20 Z919 20)⟩,(R u56 Z2042 56),Z3519,Z6212⟩,⟨⟨(R u20 Z1187 20),Z7623,(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2461,Z3837,Z6508⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6841 u28 28) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1578 u63 63),(R Z7846 u52 52),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u53 Z2837 53),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z705,Z7064,Z705,Z705⟩,(R (R Z1868 u68 68) u98 98),(R u126 Z3306 126),(R (R Z5992 u28 28) u68 68)⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z7512 u28 28),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,(R u121 (R u106 Z2117 106) 121),Z3611,Z6284⟩,⟨⟨(R u121 Z1277 121),(R Z7694 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u57 (R u53 Z2512 53) 57),Z3877,Z6584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6688,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1375,(R (R Z7742 u28 28) u98 98),Z1375,Z1375⟩,Z2632,(R (R (R (R Z4812 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z422 65),(R (R Z6876 u52 52) u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1655 u80 80),(R u121 Z2960 121),(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R Z780 u12 12),Z7245,(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1971 u98 98) u110 110),Z3376,(R Z6072 u98 98)⟩,⟨⟨Z1105,(R Z7550 u52 52),Z1105,Z1105⟩,(R u106 Z2282 106),Z3696,Z6376⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6764 u68 68) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7765 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2661,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6895,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1765,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5586 u63 63) u127 127)⟩,⟨⟨(R u20 Z868 20),(R Z7357 u28 28),(R u20 Z868 20),(R u20 Z868 20)⟩,(R u71 Z2007 71),Z3441,Z6160⟩,⟨⟨(R u7 Z1132 7),(R Z7591 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2401,Z3801,(R Z6456 u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6813 u68 68),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u126 Z1535 126),Z7824,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u53 Z2738 53),Z4995⟩,⟨⟨Z652,Z6955,Z652,Z652⟩,Z1827,(R Z3123 u122 122),(R (R Z5852 u63 63) u127 127)⟩,⟨⟨(R Z943 u3 3),(R Z7474 u80 80),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2057,Z3528,Z6232⟩,⟨⟨(R u56 (R u20 Z1200 20) 56),(R Z7630 u52 52),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,Z2469,Z3859,(R Z6528 u52 52)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6845 u28 28) u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1585,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z5241⟩,⟨⟨(R u7 Z714 7),(R Z7097 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u53 Z1877 53),Z3319,(R Z6008 u68 68)⟩,⟨⟨(R u53 Z1038 53),Z7518,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3617,(R Z6304 u80 80)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z7705 u98 98),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),(R (R Z4736 u12 12) u76 76),(R Z6604 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6713 u68 68),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1381,(R (R (R Z7746 u28 28) u52 52) u98 98),Z1381,Z1381⟩,Z2642,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z6882 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1659,(R (R u121 Z2964 121) u122 122),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z7255 u28 28) u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1976 u98 98) u110 110),Z3384,Z6092⟩,⟨⟨Z1114,Z7561,Z1114,Z1114⟩,(R u45 Z2299 45),Z3738,Z6400⟩⟩,⟨⟨⟨Z247,(R (R (R Z6783 u28 28) u68 68) u80 80),Z247,Z247⟩,⟨Z1461,(R Z7799 u98 98),Z1461,Z1461⟩,Z2665,(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u45 Z609 45),(R Z6899 u52 52),(R u45 Z609 45),(R u45 Z609 45)⟩,Z1797,Z3102,(R (R Z5642 u63 63) u127 127)⟩,⟨⟨(R u26 Z882 26),Z7396,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u71 Z2016 71),Z3470,Z6180⟩,⟨⟨(R u7 Z1141 7),(R (R Z7595 u28 28) u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2449 u107 107) u109 109),Z3823,Z6472⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z6829 u28 28) u68 68),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u126 Z1546 126),(R Z7830 u52 52),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2815 126),Z5036⟩,⟨⟨Z663,Z6978,Z663,Z663⟩,Z1836,(R u126 Z3197 126),(R Z5956 u68 68)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z7486 u52 52) u80 80),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2069,Z3564,Z6248⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z7650 u28 28) u52 52),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,Z2486,Z3863,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z6858 u68 68) u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1604 u87 87) u127 127),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z5261⟩,⟨⟨(R u7 Z722 7),(R Z7147 u98 98),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1919 u69 69) u109 109),Z3328,(R (R Z6024 u52 52) u68 68)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z7524 u28 28),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R u43 Z2194 43),Z3633,(R (R Z6320 u80 80) u98 98)⟩,⟨⟨Z1341,Z7714,Z1341,Z1341⟩,Z2560,(R (R Z4746 u12 12) u76 76),Z6632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6656,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1360,Z7727,Z1360,Z1360⟩,Z2599,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z387,(R Z6865 u68 68),Z387,Z387⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),(R (R Z5306 u63 63) u127 127)⟩,⟨⟨(R u71 Z746 71),(R (R Z7192 u28 28) u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1924,Z3352,(R Z6044 u80 80)⟩,⟨⟨Z1079,(R (R Z7529 u28 28) u52 52),Z1079,Z1079⟩,Z2242,Z3645,(R Z6348 u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6733 u68 68) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R Z7754 u28 28),Z1391,Z1391⟩,Z2649,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u106 Z484 106),Z6888,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u65 Z1698 65),(R u57 Z3033 57),(R (R Z5520 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z7300 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1987 7),Z3412,Z6120⟩,⟨⟨Z1121,Z7581,Z1121,Z1121⟩,(R (R u45 (R Z2320 u41 41) 45) u61 61),Z3775,(R Z6420 u98 98)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z6801 u68 68),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1490,(R Z7809 u98 98),Z1490,Z1490⟩,(R (R Z2714 u84 84) u120 120),Z4955⟩,⟨⟨Z631,Z6925,Z631,Z631⟩,(R (R Z1817 u67 67) u107 107),Z3115,(R (R Z5707 u63 63) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z7445 u28 28) u80 80) u98 98),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u71 Z2023 71),Z3512,Z6200⟩,⟨⟨(R u7 Z1149 7),(R Z7609 u98 98),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2454,Z3832,(R Z6496 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z6837 u52 52) u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1559,Z7841,Z1559,Z1559⟩,(R u56 (R u53 Z2828 53) 56),Z5210⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z7019,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,(R Z1865 u98 98),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5980 u68 68)⟩,⟨⟨(R u20 Z976 20),(R Z7499 u52 52),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2080 u120 120),Z3606,Z6268⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R Z7691 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R Z2504 u80 80) u110 110),Z3874,(R Z6572 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6672,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1370,(R Z7737 u28 28),Z1370,Z1370⟩,(R (R Z2611 u98 98) u122 122),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u65 Z415 65),(R (R Z6872 u52 52) u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1643,(R u121 Z2957 121),(R (R Z5442 u63 63) u127 127)⟩,⟨⟨(R Z754 u80 80),Z7216,(R Z754 u80 80),(R Z754 u80 80)⟩,Z1937,Z3372,Z6060⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7547,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2259,Z3690,(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6751 u68 68),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z7761 u28 28) u52 52),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2658,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6892,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R u65 Z1704 65),(R u121 Z3059 121),(R (R Z5571 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z7322 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1995 7),Z3425,Z6144⟩,⟨⟨Z1126,(R Z7588 u28 28),Z1126,Z1126⟩,(R u62 Z2362 62),Z3783,Z6440⟩⟩,⟨⟨⟨Z292,(R (R Z6808 u28 28) u68 68),Z292,Z292⟩,⟨Z1498,Z7818,Z1498,Z1498⟩,(R u53 Z2731 53),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z6939 u80 80),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,Z1822,(R Z3119 u122 122),(R (R Z5746 u63 63) u127 127)⟩,⟨⟨(R u20 Z922 20),(R (R (R Z7466 u52 52) u80 80) u98 98),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u56 Z2044 56),Z3521,Z6216⟩,⟨⟨(R u20 Z1193 20),Z7624,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2463,Z3839,Z6512⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6842 u28 28) u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1579 u63 63),(R Z7852 u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5222⟩,⟨⟨(R u7 Z707 7),(R (R Z7074 u80 80) u98 98),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1870 u68 68) u98 98),(R (R Z3315 u120 120) u127 127),(R Z5996 u68 68)⟩,⟨⟨Z1023,Z7515,Z1023,Z1023⟩,(R u121 (R u106 Z2119 106) 121),Z3613,Z6292⟩,⟨⟨(R u121 Z1279 121),(R (R Z7695 u28 28) u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u57 (R u53 Z2518 53) 57),Z3878,Z6588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6704 u52 52),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,(R (R Z7743 u28 28) u98 98),Z1376,Z1376⟩,(R Z2634 u52 52),(R (R Z4815 u12 12) u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z6878 u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1656 u80 80),(R u121 Z2961 121),Z5457⟩,⟨⟨Z782,(R Z7252 u28 28),Z782,Z782⟩,(R (R Z1972 u98 98) u110 110),Z3378,Z6076⟩,⟨⟨Z1106,Z7557,Z1106,Z1106⟩,Z2285,Z3733,Z6380⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z6769 u28 28) u68 68),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1447,(R (R Z7766 u28 28) u52 52),Z1447,Z1447⟩,Z2662,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6896,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R u43 Z1773 43),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5597 u63 63) u127 127)⟩,⟨⟨(R u26 Z873 26),(R (R Z7375 u52 52) u98 98),(R u26 Z873 26),(R u26 Z873 26)⟩,(R u71 Z2010 71),Z3443,Z6168⟩,⟨⟨(R u7 Z1135 7),(R Z7592 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u45 (R u43 Z2402 43) 45),Z3803,Z6460⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6814 u68 68),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u126 Z1536 126),(R Z7825 u52 52),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z653,(R Z6961 u28 28),Z653,Z653⟩,Z1829,(R u126 (R u121 Z3157 121) 126),(R (R Z5856 u63 63) u127 127)⟩,⟨⟨Z958,(R Z7475 u80 80),Z958,Z958⟩,Z2058,Z3530,(R Z6236 u80 80)⟩,⟨⟨Z1222,Z7631,Z1222,Z1222⟩,Z2472,Z3860,Z6532⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1591,(R (R (R Z2876 u87 87) u120 120) u127 127),Z5245⟩,⟨⟨(R u7 Z716 7),(R (R Z7129 u28 28) u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u53 (R u45 Z1879 45) 53),Z3320,(R Z6012 u68 68)⟩,⟨⟨(R Z1044 u5 5),Z7519,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R (R u106 (R Z2186 u98 98) 106) u122 122),Z3619,(R Z6308 u80 80)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7707 u98 98),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),(R (R Z4738 u12 12) u76 76),(R Z6612 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6715 u68 68),Z35,Z35⟩,⟨Z1384,(R Z7749 u28 28),Z1384,Z1384⟩,Z2643,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u65 Z431 65),Z6884,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1663 1),(R u57 Z3020 57),Z5501⟩,⟨⟨(R u1 Z823 1),(R Z7269 u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1977,Z3385,Z6100⟩,⟨⟨Z1115,(R Z7564 u52 52),Z1115,Z1115⟩,(R u45 Z2304 45),Z3756,Z6404⟩⟩,⟨⟨⟨Z267,(R (R Z6789 u68 68) u80 80),Z267,Z267⟩,⟨Z1464,(R Z7800 u98 98),Z1464,Z1464⟩,Z2694,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u45 Z615 45),Z6900,(R u45 Z615 45),(R u45 Z615 45)⟩,(R (R Z1813 u67 67) u107 107),Z3105,(R (R Z5646 u63 63) u127 127)⟩,⟨⟨Z897,(R Z7408 u80 80),Z897,Z897⟩,(R u71 Z2018 71),Z3471,Z6184⟩,⟨⟨(R u7 Z1143 7),(R Z7596 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2450 u107 107) u109 109) u127 127),Z3827,Z6476⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z6831 u68 68) u98 98),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,Z7834,Z1553,Z1553⟩,(R u126 Z2816 126),Z5040⟩,⟨⟨Z665,Z6988,Z665,Z665⟩,Z1849,(R u126 Z3199 126),(R Z5964 u68 68)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z7491 u28 28),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2071,Z3566,Z6252⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z7685 u52 52),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,Z2497,Z3864,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z6859 u68 68) u98 98),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1605 u87 87) u127 127),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z7158,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1920 u69 69) u117 117),Z3333,(R Z6028 u68 68)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z7525 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u43 Z2196 43),Z3635,(R Z6324 u80 80)⟩,⟨⟨Z1352,Z7715,Z1352,Z1352⟩,Z2570,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127),Z6636⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6660,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1363 u28 28),(R Z7730 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2607 u98 98) u122 122),(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z6866 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1633,(R u121 Z2954 121),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),Z7202,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1925,Z3353,Z6048⟩,⟨⟨Z1082,(R Z7530 u28 28),Z1082,Z1082⟩,(R u43 Z2247 43),Z3647,Z6352⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6738 u28 28) u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,(R (R Z7757 u28 28) u52 52),Z1392,Z1392⟩,Z2651,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6889,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1700 65),(R u57 (R u43 Z3034 43) 57),(R (R Z5531 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z7302 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1990 7),Z3415,Z6124⟩,⟨⟨Z1123,Z7583,Z1123,Z1123⟩,(R u62 (R u45 Z2351 45) 62),Z3776,Z6424⟩⟩,⟨⟨⟨Z289,(R Z6802 u68 68),Z289,Z289⟩,⟨Z1495,(R (R Z7810 u52 52) u98 98),Z1495,Z1495⟩,(R (R Z2715 u84 84) u120 120),Z4959⟩,⟨⟨Z637,Z6928,Z637,Z637⟩,Z1818,Z3116,Z5733⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7446 u28 28) u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2024,Z3515,(R Z6204 u98 98)⟩,⟨⟨Z1182,Z7614,Z1182,Z1182⟩,Z2456,Z3833,Z6500⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z6839 u28 28) u68 68),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1574,Z7843,Z1574,Z1574⟩,(R u56 Z2831 56),Z5215⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z7060 u98 98),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,(R (R Z1866 u68 68) u98 98),(R u126 Z3302 126),(R Z5984 u68 68)⟩,⟨⟨(R u20 Z982 20),(R Z7502 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z2081 u120 120),Z3609,Z6272⟩,⟨⟨(R u121 Z1274 121),(R Z7692 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2506 u80 80) u110 110),Z3875,Z6576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6680,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1372,(R Z7738 u28 28),Z1372,Z1372⟩,(R (R Z2612 u98 98) u122 122),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z6874 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1650,(R u121 Z2958 121),Z5443⟩,⟨⟨Z774,(R Z7217 u28 28),Z774,Z774⟩,Z1954,Z3373,(R Z6064 u28 28)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7548,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u106 Z2279 106),Z3691,Z6368⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6753 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7763 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2659,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6893 u98 98),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R Z1734 u42 42),(R (R Z3069 u107 107) u127 127),(R (R Z5576 u63 63) u127 127)⟩,⟨⟨Z859,Z7348,Z859,Z859⟩,(R u7 Z1996 7),Z3427,Z6148⟩,⟨⟨Z1127,(R (R Z7589 u28 28) u98 98),Z1127,Z1127⟩,(R u62 Z2364 62),Z3784,Z6448⟩⟩,⟨⟨⟨Z293,(R (R Z6810 u68 68) u98 98),Z293,Z293⟩,⟨Z1499,Z7820,Z1499,Z1499⟩,(R u53 Z2732 53),Z4980⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z6942 u80 80),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1823,(R Z3120 u122 122),(R (R Z5842 u63 63) u127 127)⟩,⟨⟨(R u20 Z924 20),(R Z7470 u80 80),(R u20 Z924 20),(R u20 Z924 20)⟩,(R u56 Z2047 56),Z3524,Z6224⟩,⟨⟨(R u56 (R u20 Z1195 20) 56),(R Z7625 u52 52),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2465,Z3854,Z6516⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z6843 u28 28) u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1580,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z7075 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1871,Z3317,(R (R Z6000 u68 68) u98 98)⟩,⟨⟨(R u53 Z1027 53),Z7516,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u106 Z2166 106),Z3615,(R Z6296 u80 80)⟩,⟨⟨(R u121 Z1280 121),(R Z7696 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2522 57),Z3879,Z6592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1378,(R (R Z7744 u28 28) u98 98),Z1378,Z1378⟩,(R Z2635 u52 52),(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u65 Z427 65),(R (R Z6879 u52 52) u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1657 u80 80),(R u121 Z2962 121),(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R Z783 u12 12),(R Z7253 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1974 u110 110),Z3380,Z6080⟩,⟨⟨Z1108,Z7558,Z1108,Z1108⟩,(R (R Z2293 u76 76) u107 107),Z3735,Z6384⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z6774 u68 68),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1458,(R (R Z7768 u28 28) u52 52),Z1458,Z1458⟩,Z2663,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z599,Z6897,Z599,Z599⟩,(R Z1788 u3 3),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5607 u63 63) u127 127)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z7387,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u71 Z2012 71),Z3445,Z6172⟩,⟨⟨(R u7 Z1137 7),(R Z7593 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u45 (R u43 Z2414 43) 45),Z3805,(R Z6464 u98 98)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z6816 u52 52) u68 68),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u126 Z1541 126),Z7827,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R u53 Z2741 53) u54 54) u61 61),Z5007⟩,⟨⟨Z654,Z6966,Z654,Z654⟩,Z1831,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5862 u63 63) u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z7476 u80 80),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2061,Z3531,Z6240⟩,⟨⟨(R (R Z1229 u84 84) u87 87),Z7638,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R Z2475 u64 64),Z3861,(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z6847 u28 28) u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1601 u87 87) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z7130 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u53 (R u45 Z1885 45) 53),Z3321,(R Z6016 u68 68)⟩,⟨⟨Z1054,(R Z7520 u52 52),Z1054,Z1054⟩,(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),Z3620,(R (R Z6312 u28 28) u80 80)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z7708 u98 98),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u121 Z2547 121),(R (R Z4744 u12 12) u76 76),(R Z6620 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6716 u68 68) u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,(R Z7750 u28 28),Z1388,Z1388⟩,Z2645,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z440,Z6885,Z440,Z440⟩,(R u1 Z1666 1),(R u57 (R u43 Z3021 43) 57),(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7290 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1981 7),Z3386,Z6104⟩,⟨⟨Z1116,(R Z7568 u28 28),Z1116,Z1116⟩,(R u45 Z2310 45),Z3760,Z6408⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R Z6791 u52 52) u68 68) u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1484,(R (R Z7801 u52 52) u98 98),Z1484,Z1484⟩,Z2695,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u45 Z618 45),Z6914,(R u45 Z618 45),(R u45 Z618 45)⟩,(R Z1814 u67 67),Z3106,(R (R Z5652 u63 63) u127 127)⟩,⟨⟨Z909,(R (R Z7413 u28 28) u80 80),Z909,Z909⟩,(R u71 Z2019 71),Z3472,Z6188⟩,⟨⟨(R u7 Z1145 7),(R Z7605 u98 98),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2451 u109 109) u127 127),Z3828,Z6484⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6832 u68 68),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1554,(R Z7835 u52 52),Z1554,Z1554⟩,(R u126 Z2818 126),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z667,Z6989,Z667,Z667⟩,Z1850,(R u126 Z3201 126),(R Z5968 u68 68)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z7494,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2074,Z3568,(R Z6256 u28 28)⟩,⟨⟨Z1235,(R Z7688 u28 28),Z1235,Z1235⟩,(R Z2501 u110 110),Z3866,(R Z6556 u28 28)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z6860 u68 68) u98 98),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1606,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u7 Z725 7),Z7163,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),Z3335,Z6032⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z7526 u28 28),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R u43 Z2198 43),Z3641,(R Z6328 u80 80)⟩,⟨⟨Z1353,(R Z7716 u52 52),Z1353,Z1353⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4770 u12 12) u76 76),Z6644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6664,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1368,Z7731,Z1368,Z1368⟩,(R Z2608 u122 122),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u1 Z392 1),(R (R Z6867 u52 52) u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1637,(R u121 Z2955 121),(R (R Z5430 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z7204,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1928,Z3355,Z6052⟩,⟨⟨Z1088,(R Z7543 u98 98),Z1088,Z1088⟩,(R u43 Z2248 43),Z3651,Z6356⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6743 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,(R Z7759 u28 28),Z1393,Z1393⟩,Z2655,(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z493,Z6890,Z493,Z493⟩,(R u65 Z1701 65),(R u121 Z3046 121),Z5535⟩,⟨⟨(R u65 Z851 65),(R Z7303 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1992 7),Z3422,Z6128⟩,⟨⟨Z1124,Z7584,Z1124,Z1124⟩,(R u62 (R u45 Z2356 45) 62),Z3778,Z6428⟩⟩,⟨⟨⟨Z290,(R Z6803 u68 68),Z290,Z290⟩,⟨Z1496,(R (R Z7813 u52 52) u98 98),Z1496,Z1496⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z646 u69 69),(R (R Z6936 u28 28) u80 80),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1819,Z3117,(R (R Z5737 u63 63) u127 127)⟩,⟨⟨Z917,(R (R Z7450 u28 28) u80 80),Z917,Z917⟩,Z2030,Z3517,Z6208⟩,⟨⟨(R u20 Z1183 20),Z7618,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2459,Z3835,(R Z6504 u98 98)⟩⟩,⟨⟨⟨Z334,(R (R (R Z6840 u28 28) u68 68) u98 98),Z334,Z334⟩,⟨(R Z1577 u63 63),(R Z7844 u52 52),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R u56 Z2832 56),Z5216⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z7061,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,(R (R Z1867 u68 68) u98 98),(R u126 Z3303 126),(R Z5988 u68 68)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z7508,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,(R Z2082 u120 120),Z3610,Z6276⟩,⟨⟨(R u121 Z1276 121),(R Z7693 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u57 Z2509 57),Z3876,Z6580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6684 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1373,(R (R Z7741 u28 28) u98 98),Z1373,Z1373⟩,Z2613,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u65 Z421 65),(R Z6875 u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1653 u80 80),(R u121 Z2959 121),Z5447⟩,⟨⟨(R Z779 u12 12),Z7241,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1966,Z3375,Z6068⟩,⟨⟨Z1103,Z7549,Z1103,Z1103⟩,(R u106 Z2280 106),Z3692,(R Z6372 u98 98)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6759 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z7764 u28 28) u52 52),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2660,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6894,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1735,Z3071,(R (R Z5580 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z7354 u28 28) u98 98),Z864,Z864⟩,(R u7 Z1997 7),Z3428,Z6152⟩,⟨⟨Z1128,(R Z7590 u28 28),Z1128,Z1128⟩,(R u62 Z2368 62),Z3789,Z6452⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6811 u68 68),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1530 126),Z7823,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u53 Z2735 53),Z4991⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z6954,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,Z1825,(R Z3121 u122 122),(R (R Z5846 u63 63) u127 127)⟩,⟨⟨(R u20 Z926 20),(R (R Z7472 u52 52) u80 80),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2052,Z3527,(R Z6228 u52 52)⟩,⟨⟨(R u56 Z1197 56),Z7627,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2467,Z3858,Z6524⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6844 u28 28) u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1582,(R (R (R Z2874 u87 87) u117 117) u120 120),Z5235⟩,⟨⟨(R u7 Z713 7),(R Z7078 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u45 Z1876 45),Z3318,(R Z6004 u68 68)⟩,⟨⟨(R u53 Z1032 53),Z7517,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),Z3616,(R Z6300 u80 80)⟩,⟨⟨(R Z1282 u90 90),Z7700,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u121 Z2535 121),Z3881,Z6600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6712 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1379,(R (R Z7745 u28 28) u98 98),Z1379,Z1379⟩,Z2640,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z428 65),(R (R Z6881 u52 52) u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1658 u80 80),(R u121 Z2963 121),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨Z811,(R Z7254 u28 28),Z811,Z811⟩,(R (R Z1975 u98 98) u110 110),Z3382,Z6084⟩,⟨⟨Z1112,(R Z7559 u52 52),Z1112,Z1112⟩,(R u45 Z2297 45),Z3737,Z6392⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z6777 u52 52) u68 68),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1459,(R Z7798 u98 98),Z1459,Z1459⟩,Z2664,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨(R u45 Z606 45),Z6898,(R u45 Z606 45),(R u45 Z606 45)⟩,Z1794,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5637 u63 63) u127 127)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7390 u52 52),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u71 Z2013 71),Z3469,(R Z6176 u80 80)⟩,⟨⟨(R u7 Z1139 7),(R Z7594 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2448 u107 107) u109 109) u127 127),Z3806,Z6468⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6826 u68 68),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u126 Z1542 126),(R Z7828 u52 52),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z657,Z6968,Z657,Z657⟩,Z1833,(R u126 Z3195 126),(R (R Z5868 u63 63) u127 127)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z7480 u80 80),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2067,Z3563,Z6244⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z7639,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2485,Z3862,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z6856 u68 68) u98 98),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1603 u87 87) u127 127),(R u56 Z2888 56),(R (R Z5257 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7132 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u53 (R u45 Z1888 45) 53),Z3322,(R Z6020 u68 68)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z7523 u28 28) u98 98),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z3632,(R Z6316 u80 80)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z7709 u98 98),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2548 121),(R (R Z4745 u12 12) u76 76),(R Z6628 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6728 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,(R Z7751 u28 28),Z1389,Z1389⟩,Z2646,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z6886 u80 80),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u1 Z1672 1),(R u57 Z3022 57),(R (R Z5508 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z7297 u28 28) u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1984 7),Z3388,(R Z6112 u80 80)⟩,⟨⟨Z1118,Z7573,Z1118,Z1118⟩,(R (R u45 (R Z2316 u41 41) 45) u61 61),Z3762,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z6796 u28 28) u68 68),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1485,(R (R Z7806 u52 52) u98 98),Z1485,Z1485⟩,Z2700,Z4926⟩,⟨⟨(R Z620 u5 5),(R Z6922 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1815 u67 67) u107 107),Z3107,Z5656⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7418 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2021 71),Z3501,Z6192⟩,⟨⟨(R u7 Z1146 7),(R Z7607 u98 98),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2452 u107 107) u127 127),Z3829,(R Z6488 u52 52)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6834 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1555,Z7837,Z1555,Z1555⟩,(R (R Z2821 u117 117) u120 120),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z683,(R Z6996 u28 28),Z683,Z683⟩,Z1852,(R u126 Z3203 126),(R (R Z5972 u68 68) u80 80)⟩,⟨⟨(R u20 Z971 20),Z7496,(R u20 Z971 20),(R u20 Z971 20)⟩,(R Z2077 u120 120),Z3570,Z6260⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R (R Z7689 u28 28) u98 98),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z2502 u80 80) u110 110),Z3868,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u71 Z370 71),(R (R (R Z6861 u52 52) u68 68) u98 98),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1614,(R u57 Z2941 57),Z5298⟩,⟨⟨(R u71 Z742 71),(R Z7165 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),Z3341,Z6036⟩,⟨⟨Z1076,(R Z7527 u28 28),Z1076,Z1076⟩,(R u43 Z2206 43),Z3642,(R Z6332 u80 80)⟩,⟨⟨Z1358,Z7723,Z1358,Z1358⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4771 u12 12) u76 76),(R Z6648 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23642 ok23642)
