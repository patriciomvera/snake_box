import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s39898 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7453367388276404027404) (lf 155653)) (node (lf 1062946280693907596) (lf 112155286781992) (lf 8560262138778398425162) (lf 1062946280693907596)) (node (lf 6375989319) (lf 125351439925306) (lf 6375989319) (lf 6375989319)) (node (lf 61030211084331) (lf 1130485979774369812) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 112710479093893) (lf 131950455947304) (lf 909811792090529818) (lf 112710479093893)) (node (lf 16711622839) (lf 868392) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 8265060189303468556360) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007715) (lf 138004682096676) (lf 1007715) (lf 1007715))) (node (node (lf 10537312389) (lf 109961632350248) (lf 122058139484196) (lf 10537312389)) (node (lf 46734143692867) (lf 123156845821996) (lf 46734143692867) (lf 46734143692867)) (node (lf 6241869901) (lf 9150666036628746534988) (lf 6241869901) (lf 6241869901)) (node (lf 17248821441) (lf 1130531063375659082) (lf 17248821441) (lf 17248821441))) (node (node (lf 2617548835) (lf 954875281658249292) (lf 909828291610361904) (lf 2617548835)) (node (lf 48933166964745) (lf 8855446061760190873654) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 131956428636256) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260711) (lf 8191102041038283653128) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597603) (lf 3391851) (lf 909808493555646484) (lf 1597603)) (node (lf 106114751766673) (lf 954873077803057192) (lf 106114751766673) (lf 106114751766673)) (node (lf 7583932489) (lf 9150485886046581620800) (lf 7583932489) (lf 7583932489)) (node (lf 7584194637) (lf 1130494776001740822) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695879) (lf 123154631229498) (lf 111055640756256) (lf 1695879)) (node (lf 4362575931) (lf 94564040261676) (lf 4362575931) (lf 4362575931)) (node (lf 9076798002144061571270) (lf 1026930672914874440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 1130507971483648042) (lf 958565) (lf 958565))) (node (node (lf 12416376969) (lf 963864888726962220) (lf 828755801064947750) (lf 12416376969)) (node (lf 117111747322053) (lf 1008906378532044854) (lf 117111747322053) (lf 117111747322053)) (node (lf 1576312652513886286) (lf 123159530176596) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3547567) (lf 6124985639985762959368) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 14228357204) (lf 1044939579503476798) (lf 56628540153895)) (node (lf 128107668906181) (lf 963875879145439290) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805324288199) (lf 16643981418) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309873) (lf 891813890416492552) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 8781623037976501747732) (lf 10000375941)) (node (lf 12282388643) (lf 1026937269984591912) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 8486457142587358347328) (lf 6107586627) (lf 6107586627)) (node (lf 61030076833871) (lf 1130500273828397082) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 11879456905) (lf 1117002667811340360) (lf 909831583300042784) (lf 11879456905)) (node (lf 35738356260897) (lf 864785693569187884) (lf 35738356260897) (lf 35738356260897)) (node (lf 66526963769417) (lf 131954818023496) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583272) (lf 1130522265537675312) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 155037179535378) (lf 1116992773615976502) (lf 1071957877524906022) (lf 155037179535378)) (node (lf 47834058006599) (lf 900819987072614454) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332555800609) (lf 8412724221582542372950) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244303) (lf 7969669054559328321544) (lf 3244303) (lf 3244303))) (node (node (lf 57727112241161) (lf 1080987066341130336) (lf 999917876880851032) (lf 57727112241161)) (node (lf 113263389532354) (lf 13422362682) (lf 113263389532354) (lf 113263389532354)) (node (lf 66528037642343) (lf 137997836353544) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 7453376393276635529224) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490069641) (lf 117658214260822) (lf 909828289865531414) (lf 13490069641)) (node (lf 11437512784544503578646) (lf 1026943867054456872) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974726246480931749908) (lf 8486511185782886891584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 138001997414432) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 123154631229530) (lf 891803990382395428) (lf 14161240211)) (node (lf 5033730115) (lf 112161729380396) (lf 5033730115) (lf 5033730115)) (node (lf 15101272265) (lf 8412724216084984234060) (lf 15101272265) (lf 15101272265)) (node (lf 893021) (lf 1130514569895690302) (lf 893021) (lf 893021))) (node (node (lf 990878240020267148) (lf 105563585986624) (lf 8560262118987189125158) (lf 990878240020267148)) (node (lf 127008023060679) (lf 8412670160794827784246) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789603) (lf 15301640282) (lf 15369789603) (lf 15369789603)) (node (lf 3244315) (lf 1071931485487104008) (lf 3244315) (lf 3244315))) (node (node (lf 26941055131685) (lf 94565113888808) (lf 7453376426261984362564) (lf 26941055131685)) (node (lf 121509793800333) (lf 14227767354) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807456308923179341512744) (lf 1130531058946473992) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211601) (lf 7453160222693544607756) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 8191264172823892541452) (lf 548883)) (node (lf 35737416605737) (lf 7114014760) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972619) (lf 15435874362) (lf 14966972619) (lf 14966972619)) (node (lf 61030076801067) (lf 1130494775867523092) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 7526974222789667537028) (lf 954857688062918700) (lf 7010555466210603302938) (lf 7526974222789667537028)) (node (lf 2039993) (lf 819749694074175532) (lf 2039993) (lf 2039993)) (node (lf 103367511432038939215151174) (lf 9150503904843137646664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056439) (lf 101166210834470) (lf 2056439) (lf 2056439))) (node (node (lf 47832446984211) (lf 123155772080168) (lf 909831583300042788) (lf 47832446984211)) (node (lf 55530505183301) (lf 1035922479409578028) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305045) (lf 8486466160781729382484) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 1130531064717836382) (lf 3195139) (lf 3195139))) (node (node (lf 11476983971) (lf 1026932875696308300) (lf 7969849220534656024624) (lf 11476983971)) (node (lf 4899512329) (lf 8855464076158700388406) (lf 4899512329) (lf 4899512329)) (node (lf 61029808365607) (lf 126459138850916) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195179) (lf 8191120055436793167880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3309935) (lf 7453250299084138692628) (lf 1409359877)) (node (lf 105564995944592) (lf 1035937872303685672) (lf 105564995944592) (lf 105564995944592)) (node (lf 7583899665) (lf 918839883140268096) (lf 7583899665) (lf 7583899665)) (node (lf 7315497005) (lf 1130507970141470742) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140957193) (lf 131950455947322) (lf 1044926379994693664) (lf 1140957193)) (node (lf 35738356244535) (lf 94565114003500) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002144061472918) (lf 9150593976835685220424) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 909820591472197674) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563844233) (lf 94568469839916) (lf 7010555472807673069606) (lf 14563844233)) (node (lf 125907571875973) (lf 1080963973643714614) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025162911) (lf 125358553464916) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227913) (lf 7305577260705321746440) (lf 3227913) (lf 3227913))) (node (node (lf 1324114369164140578) (lf 1035945572509204566) (lf 999906881764573252) (lf 1324114369164140578)) (node (lf 1044953874296258756) (lf 1035933474257109050) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 131407143297191) (lf 16845283360) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 1071957875511640072) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122439) (lf 3187075) (lf 909809593067241494) (lf 1122439)) (node (lf 12349489300) (lf 1117009263874179112) (lf 12349489300) (lf 12349489300)) (node (lf 14295916739) (lf 116561118134336) (lf 14295916739) (lf 14295916739)) (node (lf 1648378493627318350) (lf 1130512368456482842) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 1812111379) (lf 1080976069815566412) (lf 891820483057057824) (lf 1812111379)) (node (lf 1441187619047702560) (lf 7527172396562072010796) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14564384981) (lf 8412670172889455689804) (lf 14564384981) (lf 14564384981)) (node (lf 136904835801273) (lf 138001461477438) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 711654513434574986) (lf 112160655638586) (lf 8560145025396877279270) (lf 711654513434574986)) (node (lf 56630687883331) (lf 9150485880549023481910) (lf 56630687883331) (lf 56630687883331)) (node (lf 123709958095064) (lf 9150593984532266614870) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178773) (lf 7305604282303086018568) (lf 3178773) (lf 3178773))) (node (node (lf 57727649128457) (lf 15302099044) (lf 1071978769453793374) (lf 57727649128457)) (node (lf 112163810721930) (lf 1008918473160097850) (lf 112163810721930) (lf 112163810721930)) (node (lf 66527500754985) (lf 1130500272620437512) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162439) (lf 8781541966586139164680) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1400971) (lf 1278087) (lf 7453340372176197894166) (lf 1400971)) (node (lf 101717107859607) (lf 15033172008) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307415701) (lf 1026926275271098432) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363505) (lf 138004279394336) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1243039678052057092) (lf 1080987064931844192) (lf 101166478606372) (lf 1243039678052057092)) (node (lf 6644359235) (lf 954857686116761644) (lf 6644359235) (lf 6644359235)) (node (lf 52233044189211) (lf 9150593979034708475980) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105595) (lf 1130534361105285182) (lf 2105595) (lf 2105595))) (node (node (lf 14966579355) (lf 105563586117696) (lf 909828291207708714) (lf 14966579355)) (node (lf 7896134315035445444742) (lf 9150539923744552026166) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731139018789) (lf 868442) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 891787497707962376) (lf 3178785) (lf 3178785))) (node (node (lf 24741897609229) (lf 864791188308672552) (lf 8781541999571487998020) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 117654858416186) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905372803303) (lf 137998104789004) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342675) (lf 891789696731185164) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 7453160227091591118868) (lf 1204357)) (node (lf 62125695672337) (lf 954868679756480552) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040845519) (lf 16643981370) (lf 16040845519) (lf 16040845519)) (node (lf 109412288176133265261609002) (lf 1130512368053829652) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 18120032272) (lf 100064886734902) (lf 909828290133966874) (lf 18120032272)) (node (lf 33539064422427) (lf 8264961094718503436332) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610110881991) (lf 8265096218100487585864) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 1130512369261789222) (lf 2056419) (lf 2056419))) (node (node (lf 1252047979033059346) (lf 136349911810088) (lf 909835981346619428) (lf 1252047979033059346)) (node (lf 97926090784102505085681668) (lf 9150666019036560490540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832803997) (lf 1008922871206723668) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 6124949611188743929864) (lf 3285391) (lf 3285391))) (node (node (lf 15235113123) (lf 1117004868243882060) (lf 7969885249331675054128) (lf 15235113123)) (node (lf 5973286921) (lf 126456051843126) (lf 5973286921) (lf 5973286921)) (node (lf 108203214782563847118798886) (lf 131956697071716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326251) (lf 7231916385199915925512) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 909828289731313684) (lf 2483134469)) (node (lf 1080969475564863632) (lf 954875276826345512) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12396716473472877395984) (lf 918839884214009920) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 15906676941) (lf 1130522263792844822) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 1008911878707740736) (lf 909823886718533664) (lf 2214731785)) (node (lf 174826577150006) (lf 7379562415175108132908) (lf 174826577150006) (lf 174826577150006)) (node (lf 48934106603593) (lf 9150611991234194735176) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 1130531061228175402) (lf 7986667575) (lf 7986667575))) (node (node (lf 118757323341960) (lf 900819991501799478) (lf 8560081975002093977638) (lf 118757323341960)) (node (lf 125908377182341) (lf 7822284278442500816950) (lf 125908377182341) (lf 125908377182341)) (node (lf 123160269275294) (lf 1080980466318524500) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178765) (lf 675614713043927048) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981061849222) (lf 125354795368538) (lf 972886383511928902) (lf 1035927981061849222)) (node (lf 1044953874296242312) (lf 12885426234) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 9076843046387410583718) (lf 138001460928574) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3211583) (lf 7969849198544423469064) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122313) (lf 3416479) (lf 828753600967917590) (lf 1122313)) (node (lf 34638307680295) (lf 117654858416168) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8855401031261475225664) (lf 1744981) (lf 1744981)) (node (lf 16040902862) (lf 1130531060154433562) (lf 16040902862) (lf 16040902862))) (node (node (lf 10134659219) (lf 1035944471588290644) (lf 1044943972181000224) (lf 10134659219)) (node (lf 141300197695665) (lf 109962706092076) (lf 141300197695665) (lf 141300197695665)) (node (lf 136903762043081) (lf 116561923440716) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531562716496056) (lf 138002266783818) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 86871821664394) (lf 123155772080186) (lf 7969885243834116915238) (lf 86871821664394)) (node (lf 12027736550504451858498) (lf 918834385582129206) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 140752589652184) (lf 126458199326806) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162391) (lf 792708304429383688) (lf 3162391) (lf 3162391))) (node (node (lf 1342104577746755618) (lf 131951865233514) (lf 8191246185913173721150) (lf 1342104577746755618)) (node (lf 6241755211) (lf 1080976068271767610) (lf 6241755211) (lf 6241755211)) (node (lf 62129454227497) (lf 891787500862357512) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293511) (lf 8781559980984648679432) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1207006482650996740) (lf 105562176487464) (lf 7305793441184017317910) (lf 1207006482650996740)) (node (lf 7010591510958326464662) (lf 1117018059967332392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972894631594852500) (lf 1080969471202246720) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367919587504) (lf 138000520839204) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108525670547) (lf 1080990363466727526) (lf 891809487940616228) (lf 117108525670547)) (node (lf 15235326147) (lf 963864885371519020) (lf 15235326147) (lf 15235326147)) (node (lf 52232909840411) (lf 9150611993433217990732) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105565) (lf 1130534361507938372) (lf 2105565) (lf 2105565))) (node (node (lf 999903581552459926) (lf 954873082634993736) (lf 8191210146121038413866) (lf 999903581552459926)) (node (lf 8486466157489704943750) (lf 8412679167994082541622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132933) (lf 1026943867457142880) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293473) (lf 1044909887320260616) (lf 3293473) (lf 3293473))) (node (node (lf 59926672416805) (lf 1026920777309929512) (lf 8191264204709729747014) (lf 59926672416805)) (node (lf 1695823) (lf 125351037190202) (lf 1695823) (lf 1695823)) (node (lf 132506789388489) (lf 1130500272888872972) (lf 132506789388489) (lf 132506789388489)) (node (lf 3473749) (lf 828753600296828940) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3359079) (lf 7453178241490100633620) (lf 1335431)) (node (lf 11215908654132547092496) (lf 105560230330408) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510207049) (lf 900825484630753344) (lf 6510207049) (lf 6510207049)) (node (lf 7315742821) (lf 1130534358286712852) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 12214919222) (lf 8191264180520473935898) (lf 1695889)) (node (lf 32439015923739) (lf 864785690750566444) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 8265105225299742343240) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 1130531060959739942) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 864785696924631084) (lf 1071965570347876388) (lf 7896026205551422750854)) (node (lf 125907571876035) (lf 900819985864540214) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690034775) (lf 8486511196778003169364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 7453115184498247565320) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 1008922875233304660) (lf 891817192172601406) (lf 10773096719422698307588)) (node (lf 110514274869385) (lf 136351656640566) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608643239) (lf 9150666050922397696102) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178801) (lf 8191147077034557440008) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 7969885233938512265236) (lf 4630814725)) (node (lf 3691405331) (lf 1080976068271767592) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 7896161332227578953792) (lf 6107603027) (lf 6107603027)) (node (lf 1957999) (lf 137999044313114) (lf 1957999) (lf 1957999))) (node (node (lf 270353) (lf 1008916276754251848) (lf 111063023042592) (lf 270353)) (node (lf 105565935550622) (lf 864785692495446060) (lf 105565935550622) (lf 105565935550622)) (node (lf 66526426882121) (lf 126457259802696) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577781975) (lf 1130507971886301232) (lf 16577781975) (lf 16577781975))) (node (node (lf 118759605043336) (lf 100066027847734) (lf 909828290939273254) (lf 118759605043336)) (node (lf 8412670170696942895236) (lf 105565330604086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338141) (lf 136353669906516) (lf 6510338141) (lf 6510338141)) (node (lf 3293453) (lf 828744803935240200) (lf 3293453) (lf 3293453))) (node (node (lf 22542605918217) (lf 1278042) (lf 972888582535184458) (lf 22542605918217)) (node (lf 58829979607107) (lf 1008916274136809530) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454243941) (lf 1130480481410842632) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 7969876220142187741192) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152083120300036) (lf 3539325) (lf 828759098526138390) (lf 9740205152083120300036)) (node (lf 65425170161703) (lf 7114276904) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 1035933474257322048) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211049) (lf 138000118136864) (lf 7584211049) (lf 7584211049))) (node (node (lf 10403111059) (lf 1026938371845161046) (lf 1044946171204288544) (lf 10403111059)) (node (lf 140750441922736) (lf 8412634126500250615852) (lf 140750441922736) (lf 140750441922736)) (node (lf 15101272277) (lf 8855401037858544992332) (lf 15101272277) (lf 15101272277)) (node (lf 1007707) (lf 1130511271360757822) (lf 1007707) (lf 1007707))) (node (node (lf 121506572181645) (lf 1278010) (lf 7969903258232626429990) (lf 121506572181645)) (node (lf 118210990497987) (lf 8855355989767643299894) (lf 118210990497987) (lf 118210990497987)) (node (lf 6913024067) (lf 136353804124246) (lf 6913024067) (lf 6913024067)) (node (lf 3293463) (lf 909801896485847048) (lf 3293463) (lf 3293463))) (node (node (lf 11544125578) (lf 819749693805658152) (lf 8560199081786545356862) (lf 11544125578)) (node (lf 5167947789) (lf 1026937269984591930) (lf 5167947789) (lf 5167947789)) (node (lf 66528037642313) (lf 909801899774525448) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260747) (lf 8781650052977196253192) (lf 3260747) (lf 3260747)))) (node (node (node (lf 86321394720901) (lf 117656804573224) (lf 8781541974282720559126) (lf 86321394720901)) (node (lf 9076653869361651826838) (lf 1117019159478976552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 136352327729216) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007735) (lf 138001997414436) (lf 1007735) (lf 1007735))) (node (node (lf 14295474325) (lf 94568469332008) (lf 104465953177636) (lf 14295474325)) (node (lf 14161633475) (lf 11543461932) (lf 14161633475) (lf 14161633475)) (node (lf 104576584816600607743361050) (lf 9150621000632472748108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018081) (lf 1130531063107223622) (lf 17249018081) (lf 17249018081))) (node (node (lf 1297089473536073744) (lf 1026930676673052744) (lf 7969903260431649685546) (lf 1297089473536073744)) (node (lf 40136939708425) (lf 1035927976699183158) (lf 40136939708425) (lf 40136939708425)) (node (lf 129757741859012) (lf 126458870415456) (lf 129757741859012) (lf 129757741859012)) (node (lf 3227941) (lf 7231871349203642138632) (lf 3227941) (lf 3227941))) (node (node (lf 97318390292621) (lf 1116992771199516712) (lf 8560289158177139441734) (lf 97318390292621)) (node (lf 909391) (lf 1026943867054456890) (lf 909391) (lf 909391)) (node (lf 1080992019110461640) (lf 1130514566540247052) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490135) (lf 855785093665898508) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 8560172032700990390284) (lf 286725)) (node (lf 129753983303820) (lf 116553870164008) (lf 8781695136252470034526) (lf 129753983303820)) (node (lf 7449731143) (lf 15301640250) (lf 7449731143) (lf 7449731143)) (node (lf 59930565173291) (lf 1130488178797658132) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 112711552835717) (lf 1105960) (lf 828753601236353050) (lf 112711552835717)) (node (lf 12953526455) (lf 1117024657037197352) (lf 12953526455) (lf 12953526455)) (node (lf 65427317907527) (lf 8412634141893413404744) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007699) (lf 1130496976098770982) (lf 1007699) (lf 1007699))) (node (node (lf 14295474325) (lf 112160655638568) (lf 127555697704996) (lf 14295474325)) (node (lf 55530505150531) (lf 1026915280154820652) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510321749) (lf 136353133035596) (lf 6510321749) (lf 6510321749)) (node (lf 1157561459784024256) (lf 1130534361910591562) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 2885984291) (lf 963882480913006668) (lf 999900284157935664) (lf 2885984291)) (node (lf 57729259986953) (lf 9150593966940080570422) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 136354475212896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309863) (lf 8560036922513145774088) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 828753600833699860) (lf 7158066364012550996100)) (node (lf 132504104607917) (lf 109957203165224) (lf 132504104607917) (lf 132504104607917)) (node (lf 7584096333) (lf 109964048269376) (lf 7584096333) (lf 7584096333)) (node (lf 7584194605) (lf 1130496975025029142) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695903) (lf 125353386082362) (lf 101166210138144) (lf 1695903)) (node (lf 4094124077) (lf 1008900880973905964) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 109958277054536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 1130511270018580522) (lf 958549) (lf 958549))) (node (node (lf 14563860617) (lf 94568469708844) (lf 7453250308979743342630) (lf 14563860617)) (node (lf 125907840344261) (lf 1026920777309962294) (lf 125907840344261) (lf 125907840344261)) (node (lf 1576312652513853518) (lf 1026937270387376212) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3383707) (lf 828743704423596040) (lf 3383707) (lf 3383707))) (node (node (lf 1324087979945549858) (lf 117658213892182) (lf 1071961177267748926) (lf 1324087979945549858)) (node (lf 119310502109321) (lf 105559156588602) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108608413863) (lf 136355548954736) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359031) (lf 909828288926007304) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 7453178242589612261398) (lf 13221601413)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 954868681233039424) (lf 6107586579) (lf 6107586579)) (node (lf 13503521126143666995278) (lf 138001058578458) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 96766755176584) (lf 13422878792) (lf 972881979022753824) (lf 96766755176584)) (node (lf 35738356162593) (lf 8855301941074556616748) (lf 35738356162593) (lf 35738356162593)) (node (lf 12691900407449987498056) (lf 136352864600136) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1693419988264583256) (lf 1130525564072607792) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 155037179789339) (lf 12215091254) (lf 7305766428382346068006) (lf 155037179789339)) (node (lf 56630151028807) (lf 8265042165009354391606) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510288929) (lf 8486511197877514797142) (lf 6510288929) (lf 6510288929)) (node (lf 3260687) (lf 8191029983444245594120) (lf 3260687) (lf 3260687))) (node (node (lf 26940786647049) (lf 15033663584) (lf 1044953873154637912) (lf 26940786647049)) (node (lf 927853687049044106) (lf 954875276826345530) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243913) (lf 137997836386312) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178821) (lf 7969885227341442498568) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900799099506311300) (lf 10470088794) (lf 999900282413105174) (lf 900799099506311300)) (node (lf 105015777091763) (lf 1035951066443415592) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400518164) (lf 8855446067257749012544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107185) (lf 138002265882656) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1106010) (lf 909818389160312868) (lf 7748434236364146507923)) (node (lf 5570601027) (lf 7896161321232462676012) (lf 5570601027) (lf 5570601027)) (node (lf 16711950553) (lf 8486511192379956658252) (lf 16711950553) (lf 16711950553)) (node (lf 892989) (lf 1130522266477199422) (lf 892989) (lf 892989))) (node (node (lf 120956816359564) (lf 1008911880117026880) (lf 8560289140584953397286) (lf 120956816359564)) (node (lf 118211393151171) (lf 8486457137089800208438) (lf 118211393151171) (lf 118211393151171)) (node (lf 15504007363) (lf 126450951569498) (lf 15504007363) (lf 15504007363)) (node (lf 3277083) (lf 747672307484622856) (lf 3277083) (lf 3277083))) (node (node (lf 33538393350187) (lf 1116987273641295912) (lf 7969885260326791331908) (lf 33538393350187)) (node (lf 130305886822541) (lf 117653784674362) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404901) (lf 1130534357481406472) (lf 132506789404901) (lf 132506789404901)) (node (lf 3244369) (lf 6125012663782550487052) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3342687) (lf 8560199054298754662412) (lf 548899)) (node (lf 26941055115281) (lf 131948912001064) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714443) (lf 131948912394298) (lf 16040714443) (lf 16040714443)) (node (lf 61030076604459) (lf 1130496974890811412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046280383705464964) (lf 963864887317676076) (lf 7453277323980437848090) (lf 7527046280383705464964)) (node (lf 16711688377) (lf 7084369473998944649260) (lf 16711688377) (lf 16711688377)) (node (lf 103367511405016791359471638) (lf 112163608428616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2023651) (lf 138001058676774) (lf 2023651) (lf 2023651))) (node (node (lf 152835740327954) (lf 126454307012648) (lf 972881979022753828) (lf 152835740327954)) (node (lf 55531042054213) (lf 126455380754476) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305037) (lf 8855401042256591503444) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 1130534363252768862) (lf 3219847) (lf 3219847))) (node (node (lf 12013854883) (lf 1035940074951065676) (lf 8191210149419573297200) (lf 12013854883)) (node (lf 48933166948361) (lf 125356540198966) (lf 48933166948361) (lf 48933166948361)) (node (lf 65428391780423) (lf 1080989262411546724) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244331) (lf 8560054936911655288840) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 7969759133148945661972) (lf 2483101701)) (node (lf 131954281685164) (lf 1080973869248479272) (lf 131954281685164) (lf 131954281685164)) (node (lf 12396644405983100600336) (lf 8265060184905422045248) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 16175177957) (lf 1130511268676403222) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731789) (lf 1105978) (lf 909820588183601184) (lf 2214731789)) (node (lf 1432179870104240182) (lf 1080958476085575724) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 9076798001593970114710) (lf 123158724870216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 1130514568553513002) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 11544002604) (lf 7305703377987562766374) (lf 14564139157)) (node (lf 125908377247941) (lf 12214288438) (lf 125908377247941) (lf 125908377247941)) (node (lf 123160269340878) (lf 1035944469642133588) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260681) (lf 7453151213295266594824) (lf 3260681) (lf 3260681))) (node (node (lf 127005875298467) (lf 1080981568782991446) (lf 1044942878038360132) (lf 127005875298467)) (node (lf 972888033719779464) (lf 105560230330426) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9076870068535266394310) (lf 137999850315814) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 7231979435594699227144) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1044917583901622294) (lf 1237127)) (node (lf 1458324) (lf 14227767336) (lf 1458324) (lf 1458324)) (node (lf 14295916691) (lf 963875879414054976) (lf 14295916691) (lf 14295916691)) (node (lf 16108085478) (lf 1130514567479771162) (lf 16108085478) (lf 16108085478))) (node (node (lf 1812127763) (lf 963886877550231636) (lf 1044942872669356064) (lf 1812127763)) (node (lf 1441187618913386528) (lf 8412616112101741101100) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709622509769) (lf 8486457149184428113996) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315186392) (lf 138001998348358) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 711654513434574986) (lf 116558702215226) (lf 8781505954281794551846) (lf 711654513434574986)) (node (lf 56630687948871) (lf 109963377180726) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153045214564942040) (lf 123159664394326) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 7453178234893030866952) (lf 3195157) (lf 3195157))) (node (node (lf 1400875) (lf 126454307045478) (lf 1071984267011932264) (lf 1400875)) (node (lf 113263322349706) (lf 1026932871938015290) (lf 113263322349706) (lf 113263322349706)) (node (lf 57731273269289) (lf 138001058430984) (lf 57731273269289) (lf 57731273269289)) (node (lf 3211591) (lf 7969903241739952013320) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1663115) (lf 1278091) (lf 7969849206241004863510) (lf 1663115)) (node (lf 105015642841255) (lf 1035953265466703912) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330671253) (lf 125357211287616) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 138004682096672) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1220755) (lf 15033491552) (lf 909820588183601188) (lf 1220755)) (node (lf 13356277955) (lf 8855392013067104190508) (lf 13356277955) (lf 13356277955)) (node (lf 51133398278171) (lf 8486529206778466173004) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056429) (lf 1130512371275055172) (lf 2056429) (lf 2056429))) (node (node (lf 12819095703) (lf 1080969474155085888) (lf 999900283755282474) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 116560447045686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 16107044954) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 909801896485879816) (lf 3211553) (lf 3211553))) (node (node (lf 33538124898317) (lf 954863182198259752) (lf 8560199085085080240196) (lf 33538124898317)) (node (lf 1062970472097464460) (lf 1080981565829988410) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789404873) (lf 137998104821772) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 909804095509102604) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 7969669061156398088212) (lf 1335429)) (node (lf 35737416572945) (lf 963875879145439272) (lf 35737416572945) (lf 35737416572945)) (node (lf 1071978770998051014) (lf 7527172407557188288576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 109412288167125515646877738) (lf 1130514567077117972) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1187979) (lf 918834388870463542) (lf 7453340374375221149722) (lf 1187979)) (node (lf 34638576115755) (lf 8412535047308448284716) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653084887) (lf 8412670170690432434248) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 1130514568285077542) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 1277992) (lf 972886377069330468) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 131952938975276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 1117009263874228308) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 828739306377019400) (lf 3293443) (lf 3293443))) (node (node (lf 1017911383730471075) (lf 13691486284) (lf 7969903263730184568880) (lf 1017911383730471075)) (node (lf 7047028745) (lf 1080963973644107830) (lf 7047028745) (lf 7047028745)) (node (lf 108203214755541699262988326) (lf 136354743648356) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391789) (lf 7305703361494888349704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 7453340371076686266388) (lf 4630618117)) (node (lf 1466419) (lf 1008918473160097832) (lf 1466419) (lf 1466419)) (node (lf 12396716473472743178256) (lf 8855355995265201438784) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 15906676909) (lf 1130525562327777302) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 12886007872) (lf 104465953177632) (lf 3288473609)) (node (lf 105565935550622) (lf 7527136367765052981292) (lf 105565935550622) (lf 105565935550622)) (node (lf 66526426882133) (lf 125357748158536) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 1130534359763107882) (lf 16712130791) (lf 16712130791))) (node (node (lf 118759605059732) (lf 918834390011314230) (lf 855785095410728998) (lf 118759605059732)) (node (lf 8412670172896167502018) (lf 7896071254737473241142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1008928926440472734) (lf 14227947604) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195149) (lf 675614713312362504) (lf 3195149) (lf 3195149))) (node (node (lf 126456052375686) (lf 126454307012698) (lf 999907981276201030) (lf 126456052375686)) (node (lf 1663051) (lf 918844280247222330) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 138001997799494) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244351) (lf 8560145008904202862600) (lf 3244351) (lf 3244351)))) (node (node (node (lf 40134926016521) (lf 3441021) (lf 7305658333195195957270) (lf 40134926016521)) (node (lf 34638307680279) (lf 1080981565829988392) (lf 34638307680279) (lf 34638307680279)) (node (lf 51132995625029) (lf 117660629778496) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974385) (lf 1130534358689366042) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 1080980467862077524) (lf 1071965570347876384) (lf 10403094675)) (node (lf 106115624272048) (lf 7822338316140471222316) (lf 106115624272048) (lf 106115624272048)) (node (lf 14564384969) (lf 963882476483821644) (lf 14564384969) (lf 14564384969)) (node (lf 1153058409375531192) (lf 138003206307928) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86322065875085) (lf 125354795368506) (lf 8191246172719034187814) (lf 86322065875085)) (node (lf 12027736550504854519879) (lf 8265060179407863906358) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6913040483) (lf 1080981565830152278) (lf 6913040483) (lf 6913040483)) (node (lf 3211543) (lf 101164196823048) (lf 3211543) (lf 3211543))) (node (node (lf 1342130966025822242) (lf 1278058) (lf 8560181067388035842110) (lf 1342130966025822242)) (node (lf 5167996941) (lf 13690830906) (lf 5167996941) (lf 5167996941)) (node (lf 66527500738633) (lf 891787501265010696) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342663) (lf 8191327221019652587528) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797121270329483268) (lf 109960223064104) (lf 7969885235038023893014) (lf 9887797121270329483268)) (node (lf 9076653869361651925158) (lf 15301640232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 12885770304) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153054011731837104) (lf 16845832228) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295408787) (lf 16107233392) (lf 909823886718533668) (lf 14295408787)) (node (lf 13624729795) (lf 8855401020266358947884) (lf 13624729795) (lf 13624729795)) (node (lf 50033349713947) (lf 125358016593996) (lf 50033349713947) (lf 50033349713947)) (node (lf 1941725) (lf 1130514570432561222) (lf 1941725) (lf 1941725))) (node (node (lf 53330676293649) (lf 963880281889751112) (lf 8560145027595900534826) (lf 53330676293649)) (node (lf 1646665) (lf 8855401025763917086774) (lf 1646665) (lf 1646665)) (node (lf 1062977070778040516) (lf 8855464099248444571744) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3326241) (lf 6494001586253917896712) (lf 3326241) (lf 3326241))) (node (node (lf 59926672416781) (lf 1035927976698888232) (lf 8781560015069509140550) (lf 59926672416781)) (node (lf 647243) (lf 7114276922) (lf 647243) (lf 647243)) (node (lf 136904835899593) (lf 138001058463756) (lf 136904835899593) (lf 136904835899593)) (node (lf 3490133) (lf 7453232280287582666764) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 891794094777696276) (lf 1597575)) (node (lf 11216124826914660876304) (lf 1116998268757737512) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 7583948873) (lf 8265042170506912530496) (lf 7583948873) (lf 7583948873)) (node (lf 7315742797) (lf 1130488178931875862) (lf 7315742797) (lf 7315742797))) (node (node (lf 1302667) (lf 112159514787898) (lf 8560199061995336056858) (lf 1302667)) (node (lf 94905178124558541550665770) (lf 918828887084318764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631495) (lf 8412679177889687191624) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 1130534359494672422) (lf 1728691) (lf 1728691))) (node (node (lf 10134659209) (lf 900814493943660588) (lf 972888576092618788) (lf 10134659209)) (node (lf 117111747289283) (lf 918834384642457654) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034767) (lf 1008922871877861460) (lf 53332690034767) (lf 53332690034767)) (node (lf 3449251) (lf 8190984947447971807240) (lf 3449251) (lf 3449251))) (node (node (lf 88255274378863047984037892) (lf 1026937273742819412) (lf 909831590682116158) (lf 88255274378863047984037892)) (node (lf 128107668906183) (lf 900825483422728250) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805726957799) (lf 131956831289446) (lf 135805726957799) (lf 135805726957799)) (node (lf 3211569) (lf 8560081958509419560968) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 8191246162823429537812) (lf 9463472261)) (node (lf 1499315) (lf 1117004865827602472) (lf 1499315) (lf 1499315)) (node (lf 5704933395) (lf 954868680159297600) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929895) (lf 137999044345882) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 401425) (lf 1026930675263766600) (lf 122058139484192) (lf 401425)) (node (lf 12819284126) (lf 8265006130714777223212) (lf 12819284126) (lf 12819284126)) (node (lf 53332287332425) (lf 1117002666804592712) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577650871) (lf 1130511270421233712) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 1008906382558887990) (lf 972878685722574886) (lf 1269787)) (node (lf 8412670172895966150788) (lf 7527172402059630149686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338137) (lf 1008923970718351446) (lf 6510338137) (lf 6510338137)) (node (lf 3326221) (lf 7231799291609604079624) (lf 3326221) (lf 3326221))) (node (node (lf 57727112241189) (lf 1026943870812586080) (lf 999910180299456586) (lf 57727112241189)) (node (lf 12175256455500821782594) (lf 1026930672914726970) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 66527500755045) (lf 1130484879457419272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 8191237149027105013768) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989886728896521) (lf 3383707) (lf 7453277321781414592534) (lf 1188989886728896521)) (node (lf 65425170161687) (lf 131948912263208) (lf 65425170161687) (lf 65425170161687)) (node (lf 102762974726248130400632900) (lf 105560230543424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856913457) (lf 138000520839200) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 1035945571099918422) (lf 792724797103849508) (lf 12013723795)) (node (lf 140750441873584) (lf 8486421102795223040044) (lf 140750441873584) (lf 140750441873584)) (node (lf 136903762026697) (lf 1008918473160212556) (lf 136903762026697) (lf 136903762026697)) (node (lf 1007675) (lf 1130512370872401982) (lf 1007675) (lf 1007675))) (node (node (lf 86321998758028) (lf 918839887569453120) (lf 8191264187117543702566) (lf 86321998758028)) (node (lf 127007083520195) (lf 112162400469046) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913024035) (lf 1026943867054456922) (lf 6913024035) (lf 6913024035)) (node (lf 3326231) (lf 972852292208558088) (lf 3326231) (lf 3326231))) (node (node (lf 94569476931722) (lf 94561892663336) (lf 8191327250706466537534) (lf 94569476931722)) (node (lf 7315496973) (lf 1035944469373550650) (lf 7315496973) (lf 7315496973)) (node (lf 66528037642281) (lf 1130514566271811592) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342667) (lf 8781695088973470040072) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95118293082253) (lf 123154362794024) (lf 7969903249436533407766) (lf 95118293082253)) (node (lf 9076653868811560468630) (lf 15435874344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 7822338331533634011208) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 138002265882660) (lf 974947) (lf 974947))) (node (node (lf 1220741) (lf 100066027552808) (lf 107764488110116) (lf 1220741)) (node (lf 15235375299) (lf 8412724198492798189612) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 126457528238156) (lf 1810525) (lf 1810525)) (node (lf 17249018049) (lf 1130534361642156102) (lf 17249018049) (lf 17249018049))) (node (node (lf 1297089473536073744) (lf 1080973872201597000) (lf 8191264189316566958122) (lf 1297089473536073744)) (node (lf 5973286983) (lf 12214550582) (lf 5973286983) (lf 5973286983)) (node (lf 129757943210180) (lf 1080987063388291168) (lf 129757943210180) (lf 129757943210180)) (node (lf 3162407) (lf 7305658325498614562824) (lf 3162407) (lf 3162407))) (node (node (lf 130304007577741) (lf 12214255656) (lf 8781650087062056714310) (lf 130304007577741)) (node (lf 5302214727) (lf 123152416636986) (lf 5302214727) (lf 5302214727)) (node (lf 1117024664621465800) (lf 1130525561656688652) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3178841) (lf 882806691430170636) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3473755) (lf 7453376395475658784780) (lf 548869)) (node (lf 129754184654988) (lf 117653516009512) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449862223) (lf 126450951569466) (lf 7449862223) (lf 7449862223)) (node (lf 59930564976683) (lf 137998641659924) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552966797) (lf 900814492534374444) (lf 7453232287984164061210) (lf 112711552966797)) (node (lf 1581241) (lf 16107044904) (lf 1581241) (lf 1581241)) (node (lf 52232641372183) (lf 918844282260521032) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 1130500274633703462) (lf 811091) (lf 811091))) (node (node (lf 14295408773) (lf 116558702215208) (lf 130854232637476) (lf 14295408773)) (node (lf 55531042021443) (lf 8855464070661142249516) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321741) (lf 8265105231896812109908) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 1130525566756962392) (lf 3162371) (lf 3162371))) (node (node (lf 2886000675) (lf 112160655753292) (lf 1044936280431722544) (lf 2886000675)) (node (lf 5973286981) (lf 123157516910646) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 8855473108646722584676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326247) (lf 828755799051681800) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3457387) (lf 7305658332095684329492) (lf 1089541)) (node (lf 132503030833297) (lf 1008916274136809512) (lf 132503030833297) (lf 132503030833297)) (node (lf 7584096329) (lf 7822338327135587500096) (lf 7584096329) (lf 7584096329)) (node (lf 7315693645) (lf 1130500273559961622) (lf 7315693645) (lf 7315693645))) (node (node (lf 927828394321723526) (lf 126452897726522) (lf 891803990382395424) (lf 927828394321723526)) (node (lf 4362575917) (lf 1026915279751823404) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 1117002666804461640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1130512369530224682) (lf 2023543) (lf 2023543))) (node (node (lf 14564139159) (lf 1008900885000749100) (lf 8781415882289246978086) (lf 14564139159)) (node (lf 125908377215173) (lf 1035927976698921014) (lf 125908377215173) (lf 125908377215173)) (node (lf 1576312102422495310) (lf 8855464092651374805076) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3178761) (lf 7010429355525432049672) (lf 3178761) (lf 3178761))) (node (node (lf 1324114368224616482) (lf 1008923974744932438) (lf 891820490707484740) (lf 1324114368224616482)) (node (lf 128106595131529) (lf 1008911876090232890) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407143526599) (lf 137998776573974) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424567) (lf 999900281473581064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 101165136347158) (lf 13221666949)) (node (lf 12416606357) (lf 116555346772008) (lf 12416606357) (lf 12416606357)) (node (lf 102157552558725185994768402) (lf 8855392024062220468288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1648379043718709326) (lf 1130507970409906202) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 1204243) (lf 112159514902604) (lf 999903577189629984) (lf 1204243)) (node (lf 35738221944865) (lf 9150449846254446313516) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709622509781) (lf 954875277229064268) (lf 123709622509781) (lf 123709622509781)) (node (lf 1693419988130267224) (lf 1130531061630828592) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1270064576834265106) (lf 105563585773626) (lf 7453340380972290916390) (lf 1270064576834265106)) (node (lf 56630687899719) (lf 8412616117599299239990) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212121) (lf 1008923971389489238) (lf 123710025212121) (lf 123710025212121)) (node (lf 3293455) (lf 8559964864919107715080) (lf 3293455) (lf 3293455))) (node (node (lf 57727649128485) (lf 125354795417700) (lf 1071975470918910040) (lf 57727649128485)) (node (lf 927853687049044106) (lf 963882476215304250) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129454243881) (lf 1130494775062216712) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195205) (lf 8191246156226359771144) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155211) (lf 123155772399712) (lf 1071957876451164182) (lf 1155211)) (node (lf 105015777091751) (lf 123152416636968) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311307530437) (lf 9150593972437638709312) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363561) (lf 138003205521440) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1220629) (lf 1026943869403299936) (lf 972868784883023908) (lf 1220629)) (node (lf 6644342851) (lf 8265096202707324796972) (lf 6644342851) (lf 6644342851)) (node (lf 16711885001) (lf 1008918473831350348) (lf 16711885001) (lf 16711885001)) (node (lf 761917) (lf 1130525565012131902) (lf 761917) (lf 761917))) (node (node (lf 10671579287) (lf 1026926278626541632) (lf 8781650069469870669862) (lf 10671579287)) (node (lf 127008023044291) (lf 954863183674900534) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 15435874394) (lf 15504007331) (lf 15504007331)) (node (lf 3293467) (lf 792708304429416456) (lf 3293467) (lf 3293467))) (node (node (lf 26941055131661) (lf 11543085096) (lf 8191246189211708604484) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 1008923970718318650) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136904835916005) (lf 1130485979237498892) (lf 136904835916005) (lf 136904835916005)) (node (lf 3260753) (lf 7010456379322219577356) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1161964990027153412) (lf 3514795) (lf 8781559983183671934988) (lf 1161964990027153412)) (node (lf 62125695672361) (lf 475176) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 868410) (lf 14966972615) (lf 14966972615)) (node (lf 58830516477995) (lf 1130500273425743892) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046286980976582794) (lf 1035922481355735084) (lf 855785094605422618) (lf 7527046286980976582794)) (node (lf 34638710399019) (lf 7527091331768779194412) (lf 34638710399019) (lf 34638710399019)) (node (lf 122610110882003) (lf 7896161336625625464904) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 1130507971215212582) (lf 2023635) (lf 2023635))) (node (node (lf 152837887811602) (lf 10469851176) (lf 891820483057057828) (lf 152837887811602)) (node (lf 55531042086981) (lf 1080958476085968940) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101304989) (lf 9150548947436481200212) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 1130534363923857512) (lf 3227907) (lf 3227907))) (node (node (lf 15235080355) (lf 112160655884364) (lf 7305793455477668479024) (lf 15235080355)) (node (lf 57729259970569) (lf 1035927976967716918) (lf 57729259970569) (lf 57729259970569)) (node (lf 65428391780391) (lf 15301689444) (lf 65428391780391) (lf 65428391780391)) (node (lf 3260715) (lf 8781415865796572561416) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 7453277320681902964756) (lf 4630585349)) (node (lf 131953275011216) (lf 1117002666804314152) (lf 131953275011216) (lf 131953275011216)) (node (lf 12396716463577138528272) (lf 8412634137495366893632) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16175177933) (lf 1130512368188047382) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473613) (lf 954868683447631936) (lf 101166881308704) (lf 3288473613)) (node (lf 174826644299834) (lf 1116987273641410604) (lf 174826644299834) (lf 174826644299834)) (node (lf 1777753) (lf 8486529204579442917448) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 1130522265135022122) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139145) (lf 100066027585590) (lf 7453277330577507614758) (lf 14564139145)) (node (lf 117111747289221) (lf 7379562420672666271798) (lf 117111747289221) (lf 117111747289221)) (node (lf 1008928926440472734) (lf 8855473099850629562452) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293449) (lf 8191020976244990836744) (lf 3293449) (lf 3293449))) (node (node (lf 100066766635142) (lf 14362574934) (lf 1071964475802632260) (lf 100066766635142)) (node (lf 1044945627757707400) (lf 1080969471201902650) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9076870068535266394278) (lf 138000118751274) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 7305766411889671651336) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3375485) (lf 891795194289356822) (lf 1368199)) (node (lf 1507476) (lf 117653784674344) (lf 1507476) (lf 1507476)) (node (lf 14430134467) (lf 8265105220901695832128) (lf 14430134467) (lf 14430134467)) (node (lf 16108085454) (lf 1130522264061280282) (lf 16108085454) (lf 16108085454))) (node (node (lf 5570224147) (lf 1008922873824018516) (lf 909835981346619424) (lf 5570224147)) (node (lf 106115691389105) (lf 8486403088396713525292) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904298930391) (lf 954875278302806092) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186360) (lf 111063023394890) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86871888846986) (lf 117658213859386) (lf 7305793449980110340134) (lf 86871888846986)) (node (lf 12027664488512367419458) (lf 7822338321638029361206) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 140752589668572) (lf 8855464093750886432854) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227925) (lf 74769206870024) (lf 3227925) (lf 3227925))) (node (node (lf 58827831877675) (lf 1080990364876013670) (lf 7453376422963449479230) (lf 58827831877675)) (node (lf 1679437) (lf 1035940071326974010) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 1130507969201946632) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227975) (lf 8191264170624869285896) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 94567060045864) (lf 8191210135125922136086) (lf 1155085)) (node (lf 105015642841239) (lf 125351439925288) (lf 105015642841239) (lf 105015642841239)) (node (lf 990910679573217476) (lf 1035933474525855808) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419314353) (lf 137999849668644) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408787) (lf 1035953267681312868) (lf 1071950177184858148) (lf 14295408787)) (node (lf 13624713411) (lf 116559775957036) (lf 13624713411) (lf 13624713411)) (node (lf 51133398212635) (lf 1026932872340865100) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056413) (lf 1130514570298343492) (lf 2056413) (lf 2056413))) (node (node (lf 14966579351) (lf 12886179904) (lf 7453340383171314171946) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 963870381855916086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 16643981402) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 972852292208590856) (lf 3244321) (lf 3244321))) (node (node (lf 59926403964941) (lf 963870381587218472) (lf 8560262135479863541828) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 14362001466) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835915977) (lf 1130494775330652172) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391829) (lf 101164465291276) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 8191029990041315360788) (lf 1597573)) (node (lf 62126769446953) (lf 105559156588584) (lf 62126769446953) (lf 62126769446953)) (node (lf 5302231113) (lf 7822320312737077985344) (lf 5302231113) (lf 5302231113)) (node (lf 1941613) (lf 1130522263658627092) (lf 1941613) (lf 1941613))) (node (node (lf 1187975) (lf 100064886997046) (lf 7453376403172240179226) (lf 1187975)) (node (lf 34638576115739) (lf 8855256905078282829868) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110881943) (lf 9150539933640156676168) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 1130522264866586662) (lf 2056371) (lf 2056371))) (node (node (lf 14429905047) (lf 819749700650844204) (lf 999907975236206628) (lf 14429905047)) (node (lf 97926681115941660810297348) (lf 136350985551916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1008927826794610844) (lf 14227816532) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3318163) (lf 7231754255613330292744) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 963886878959517780) (lf 8191264192615101841456) (lf 55528357437477)) (node (lf 119310502125765) (lf 12214681654) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407277777123) (lf 1080990361923174502) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457325) (lf 7453277314084833198088) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483200005) (lf 3473779) (lf 8560145015501272629268) (lf 2483200005)) (node (lf 3959873587) (lf 1026932871938015272) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 9150503900445091135552) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 1130531059885998102) (lf 15906480301) (lf 15906480301))) (node (node (lf 139273) (lf 954873081225707592) (lf 107764488110112) (lf 139273)) (node (lf 12886466742) (lf 7822284272944942678060) (lf 12886466742) (lf 12886466742)) (node (lf 53332287348809) (lf 1035937872572366920) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130775) (lf 138001058758704) (lf 16712130775) (lf 16712130775))) (node (node (lf 972878684649324680) (lf 954863187030343734) (lf 882806693175001126) (lf 972878684649324680)) (node (lf 7822338331541218279556) (lf 8265006136212335362102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 122609909481630) (lf 9150666041026793046100) (lf 122609909481630) (lf 122609909481630)) (node (lf 3244301) (lf 6124994647185017716744) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981061849222) (lf 10469851226) (lf 1044943977549987910) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 954873077803057210) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 138002266234954) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277119) (lf 7305793433487435923464) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1188972292932182020) (lf 3473789) (lf 7453232285785140805654) (lf 1188972292932182020)) (node (lf 30239992635415) (lf 14362001448) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 1008911876090445888) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211053) (lf 16844619808) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013707411) (lf 14228185172) (lf 972888576092618784) (lf 12013707411)) (node (lf 1153027620231119024) (lf 7896125292435443646508) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16711885015) (lf 8265105227498765598796) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 138003608961118) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230805) (lf 10469851194) (lf 8560181054193896308774) (lf 121506572230805)) (node (lf 12027736550504854511682) (lf 8412634131997808754742) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181475939) (lf 14362165334) (lf 7181475939) (lf 7181475939)) (node (lf 3227927) (lf 882780298318970888) (lf 3227927) (lf 3227927))) (node (node (lf 1342130966965354539) (lf 16107405424) (lf 8781541996272953114686) (lf 1342130966965354539)) (node (lf 51132458688525) (lf 963886874261880890) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500738601) (lf 1130512367248523272) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162443) (lf 8560262102494514708488) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1207006484530069517) (lf 112159246352424) (lf 8191246163922941165590) (lf 1207006484530069517)) (node (lf 9076653869361651925142) (lf 126450951569448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990910679573102740) (lf 9150666030031676768320) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153054011731804336) (lf 138001460477988) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10537312389) (lf 16644104312) (lf 972874282441244708) (lf 10537312389)) (node (lf 14161600707) (lf 117659287601196) (lf 14161600707) (lf 14161600707)) (node (lf 104576584825608357357961290) (lf 1035940071595622476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140754267504860) (lf 1130522267014070342) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 158333969637392) (lf 109961632497736) (lf 8560172049193664806954) (lf 158333969637392)) (node (lf 4899528773) (lf 117659958689846) (lf 4899528773) (lf 4899528773)) (node (lf 129757943210210) (lf 125359358771296) (lf 129757943210210) (lf 129757943210210)) (node (lf 3178789) (lf 828753600028393480) (lf 3178789) (lf 3178789))) (node (node (lf 90673421238059478307651620) (lf 100062672109608) (lf 8191327255104513048646) (lf 90673421238059478307651620)) (node (lf 647239) (lf 131948912263226) (lf 647239) (lf 647239)) (node (lf 136905372803273) (lf 1130507969470382092) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359063) (lf 7453250294686092181516) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 909808493555613716) (lf 1335443)) (node (lf 11216124835161333661712) (lf 12885426216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7584096335) (lf 8412616123096857378880) (lf 7584096335) (lf 7584096335)) (node (lf 7315742765) (lf 137998775877654) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695883) (lf 116557561364538) (lf 12348325920) (lf 1695883)) (node (lf 94905178124558541550665754) (lf 954857684640153644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653068487) (lf 9150548940839411433544) (lf 135804653068487) (lf 135804653068487)) (node (lf 1126035161941164210) (lf 1130500274902138922) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12416376981) (lf 918828892453175340) (lf 1044946171204288548) (lf 12416376981)) (node (lf 125907840311491) (lf 954863182198292534) (lf 125907840311491) (lf 125907840311491)) (node (lf 52232909938767) (lf 8855446078252865290324) (lf 52232909938767) (lf 52232909938767)) (node (lf 3482023) (lf 5534689829625983565832) (lf 3482023) (lf 3482023))) (node (node (lf 10773348921001831055364) (lf 1035944472997576788) (lf 972881985465417790) (lf 10773348921001831055364)) (node (lf 119310502125705) (lf 918839882200645690) (lf 119310502125705) (lf 119310502125705)) (node (lf 131407277777095) (lf 136354877866086) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244337) (lf 855785093397463048) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3408249) (lf 8560181044298291658772) (lf 10000343173)) (node (lf 1466531) (lf 963886874261880872) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 8265096213702441074752) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929871) (lf 1130494776270176282) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9731940489) (lf 1035937874518523976) (lf 127555697704992) (lf 9731940489)) (node (lf 1581121) (lf 8412580083304722071596) (lf 1581121) (lf 1581121)) (node (lf 66526963769429) (lf 13422641224) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 1130512369932877872) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 1026920781068402742) (lf 999900283486847014) (lf 50031738707987)) (node (lf 8412670172896167501956) (lf 7822320307239519846454) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 53332690018337) (lf 1117010363385856086) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162383) (lf 7305586267904576503816) (lf 3162383) (lf 3162383))) (node (node (lf 26940786663433) (lf 1035951070067343456) (lf 1044946176573243466) (lf 26940786663433)) (node (lf 12175328519692063703115) (lf 1035937872303685690) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 57731273498697) (lf 1130485978969063432) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440961) (lf 8560172030501967134728) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907717) (lf 10470121512) (lf 855785094336987158) (lf 9731907717)) (node (lf 65424633159703) (lf 136347495645224) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 12885639232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210993) (lf 16845832224) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161207443) (lf 1080981567373705302) (lf 101166210138148) (lf 14161207443)) (node (lf 1597507) (lf 918828889097732140) (lf 1597507) (lf 1597507)) (node (lf 14564368585) (lf 112157300310092) (lf 14564368585) (lf 14564368585)) (node (lf 1007725) (lf 909831586185822270) (lf 1007725) (lf 1007725))) (node (node (lf 120956816408724) (lf 954868684588482624) (lf 8560199068592405823526) (lf 120956816408724)) (node (lf 118211393167559) (lf 7896161326730020814902) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504023779) (lf 123152416637018) (lf 15504023779) (lf 15504023779)) (node (lf 3162395) (lf 999873890375434248) (lf 3162395) (lf 3162395))) (node (node (lf 11476942986) (lf 864785690750451752) (lf 8560262132181328658494) (lf 11476942986)) (node (lf 100344827939107644646129676) (lf 116555346772026) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129453998121) (lf 1130522262853320712) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 7453151215494289850380) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112711552868493) (lf 125353386082344) (lf 101165404782618) (lf 112711552868493)) (node (lf 12953526455) (lf 131948912394280) (lf 12953526455) (lf 12953526455)) (node (lf 48934106488855) (lf 7896125307828606435400) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 138003608223780) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 10469457960) (lf 108863999754276) (lf 14295408773)) (node (lf 8338874188302428700867) (lf 1008900881645305900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321755) (lf 1080976068272013388) (lf 6510321755) (lf 6510321755)) (node (lf 17248952545) (lf 1130522267282505802) (lf 17248952545) (lf 17248952545))) (node (node (lf 1297089473536073744) (lf 1117002669220626504) (lf 855785096081817648) (lf 1297089473536073744)) (node (lf 7047028807) (lf 8412724203990356328502) (lf 7047028807) (lf 7047028807)) (node (lf 1892455) (lf 15033253984) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7453232278088559411208) (lf 3211559) (lf 3211559))) (node (node (lf 96768634470540) (lf 105557411708968) (lf 8781695123058330501190) (lf 96768634470540)) (node (lf 6375989323) (lf 1080987063388209210) (lf 6375989323) (lf 6375989323)) (node (lf 1117024664621449416) (lf 1130531059214909452) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277145) (lf 909828289194442764) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286739) (lf 3277151) (lf 7969903243938975268876) (lf 286739)) (node (lf 1450033) (lf 6040272936) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1080990361923141690) (lf 13893198023) (lf 13893198023)) (node (lf 61030076801099) (lf 137998641692692) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 918828891312324652) (lf 7453250302382673575962) (lf 6346382602072256233604)) (node (lf 16711688377) (lf 16643981352) (lf 16711688377) (lf 16711688377)) (node (lf 65426780905495) (lf 8855355999663247949896) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395718072385586) (lf 101166210785318) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 117658213859368) (lf 891817184522125348) (lf 1237015)) (node (lf 46734412161093) (lf 125355869110316) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820749) (lf 8412679184486756958292) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1130534362850115672) (lf 3187075) (lf 3187075))) (node (node (lf 6644097059) (lf 1008918477186793548) (lf 7453340386469849055280) (lf 6644097059)) (node (lf 7047028805) (lf 1026920777712959542) (lf 7047028805) (lf 7047028805)) (node (lf 61029808365639) (lf 9150621013826612281444) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162411) (lf 7453250292487068925960) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7453232284685629177876) (lf 872488965)) (node (lf 132504104607889) (lf 1026930672914726952) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510157841) (lf 7896125303430559924288) (lf 6510157841) (lf 6510157841)) (node (lf 7315693613) (lf 138001058545686) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 9329000506) (lf 909818389160312864) (lf 1187857)) (node (lf 1564735) (lf 1035922479140782124) (lf 1564735) (lf 1564735)) (node (lf 9076770979996205891734) (lf 13422510152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 909820591069544490) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 1026915283510263852) (lf 828759099599880230) (lf 12416360585)) (node (lf 117111478853765) (lf 100062672142390) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025162959) (lf 9150611997831264501844) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529))) (node (node (lf 1324114369164148775) (lf 1026938373254447190) (lf 909834889216999492) (lf 1324114369164148775)) (node (lf 128107668906121) (lf 1026926274868150330) (lf 128107668906121) (lf 128107668906121)) (node (lf 135805726941383) (lf 137999045009434) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522871) (lf 1044936277747367944) (lf 3522871) (lf 3522871)))) (node (node (node (lf 882786900221427845) (lf 3539321) (lf 891795194289324054) (lf 882786900221427845)) (node (lf 1507506) (lf 1080980466318344232) (lf 1507506) (lf 1507506)) (node (lf 14430150867) (lf 9150539929242110165056) (lf 14430150867) (lf 14430150867)) (node (lf 1648379043718676558) (lf 1130511268944838682) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 1044939574134423584) (lf 1543675923)) (node (lf 1441187619047702576) (lf 105564659515436) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 119311441764553) (lf 8265096220299510841420) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775456473) (lf 1130534360165761072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421711769747) (lf 109961632350266) (lf 7969849215037097885734) (lf 87421711769747)) (node (lf 47834057990211) (lf 8855337975369133785142) (lf 47834057990211) (lf 47834057990211)) (node (lf 141302345490649) (lf 8855446079352376918102) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326223) (lf 828747002958528520) (lf 3326223) (lf 3326223))) (node (node (lf 57727112224777) (lf 1080989265364385892) (lf 1044957171689521246) (lf 57727112224777)) (node (lf 113263389532298) (lf 112156226453562) (lf 113263389532298) (lf 113263389532298)) (node (lf 66527500755017) (lf 1130496974085505032) (lf 66527500755017) (lf 66527500755017)) (node (lf 3227973) (lf 8560181037701221892104) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1269899) (lf 136349911933048) (lf 7305766419586253045782) (lf 1269899)) (node (lf 105015777091735) (lf 1080987063388209192) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237829) (lf 123158187999296) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192074417) (lf 138003608223776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 151734014066692) (lf 1035951068658057312) (lf 1044926379994693668) (lf 151734014066692)) (node (lf 5033746499) (lf 8412670155297269645356) (lf 5033746499) (lf 5033746499)) (node (lf 9150593986187843240136) (lf 8855446073854818779212) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 14020074998952721350716) (lf 1130531062570352702) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12819095707) (lf 1035933477881299008) (lf 7453277332776530870314) (lf 12819095707)) (node (lf 127008023109831) (lf 8855392018564662329398) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 131948912394330) (lf 1876069) (lf 1876069)) (node (lf 3326235) (lf 101164196855816) (lf 3326235) (lf 3326235))) (node (node (lf 59926672416811) (lf 100059450884136) (lf 8560181070686570725444) (lf 59926672416811)) (node (lf 990904631520952460) (lf 1026938369496236090) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 128108608659657) (lf 1130488178260787212) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342673) (lf 7453178237092054122508) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 7305586274501646270484) (lf 1106053)) (node (lf 62126769446957) (lf 918839882200645672) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714439) (lf 16107044922) (lf 16040714439) (lf 16040714439)) (node (lf 109412288176133265261609034) (lf 1130507970007253012) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7527046286980775231620) (lf 1080958477629521964) (lf 882806692369694746) (lf 7527046286980775231620)) (node (lf 34638710399003) (lf 7822239236948668891180) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311441748167) (lf 954873078205808712) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 1130511269750145062) (lf 2023603) (lf 2023603))) (node (node (lf 152837888065559) (lf 131951865233448) (lf 909834881834975268) (lf 152837888065559)) (node (lf 55531042021381) (lf 11543593004) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832804045) (lf 117661971955796) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 630578716770140168) (lf 3252619) (lf 3252619))) (node (node (lf 12013887651) (lf 1080976071224852556) (lf 7453376415266868084784) (lf 12013887651)) (node (lf 7047159881) (lf 8855473083357955145782) (lf 7047159881) (lf 7047159881)) (node (lf 61029808136231) (lf 9150666049822886068324) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309867) (lf 828759097586614280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 891813891221798932) (lf 1409392645)) (node (lf 131954281685136) (lf 13422362664) (lf 131954281685136) (lf 131954281685136)) (node (lf 12396716473472877428752) (lf 8486421113790339317824) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16175177901) (lf 1130514567211335702) (lf 16175177901) (lf 16175177901))) (node (node (lf 139277) (lf 963875882433953856) (lf 891809487940616224) (lf 139277)) (node (lf 174826644299830) (lf 11543199788) (lf 174826644299830) (lf 174826644299830)) (node (lf 53332287348821) (lf 8855464086054305038408) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 1130525563669954602) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165137297544) (lf 864791194482769974) (lf 7969786164642314584102) (lf 101165137297544)) (node (lf 125907840311429) (lf 7527136373262611120182) (lf 125907840311429) (lf 125907840311429)) (node (lf 123160269340830) (lf 126458065109076) (lf 123160269340830) (lf 123160269340830)) (node (lf 3326217) (lf 8559955857719852957704) (lf 3326217) (lf 3326217))) (node (node (lf 126455045701766) (lf 123155772080218) (lf 909835988728627270) (lf 126455045701766)) (node (lf 1044953874296258696) (lf 1116998268757737530) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8781695141208057757862) (lf 138000521404464) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 7453340364479616499720) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3391869) (lf 909809593067274262) (lf 1630343)) (node (lf 1499191) (lf 1008923970718318632) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 8412679173491640680512) (lf 14430134419) (lf 14430134419)) (node (lf 131957436235982) (lf 1130525562596212762) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5570256915) (lf 1026937272333533268) (lf 972886377069330464) (lf 5570256915)) (node (lf 141300197744817) (lf 900814490588217388) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101272279) (lf 8855392030659290234956) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315055288) (lf 111063023444042) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85772310036618) (lf 10469720122) (lf 7453376409769309945894) (lf 85772310036618)) (node (lf 12027736546106405347394) (lf 7896125297933001785398) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 140752589668568) (lf 8855473100950141190230) (lf 140752589668568) (lf 140752589668568)) (node (lf 3277077) (lf 747672307484590088) (lf 3277077) (lf 3277077))) (node (node (lf 58827831861283) (lf 15436316774) (lf 7969885257028256448574) (lf 58827831861283)) (node (lf 5167996997) (lf 112157300195386) (lf 5167996997) (lf 5167996997)) (node (lf 62129454227529) (lf 1130511267736879112) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 8560199052099731406856) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1206988890464952324) (lf 9060171816) (lf 8560145016600784257046) (lf 1206988890464952324)) (node (lf 105015642742935) (lf 1080989262411497512) (lf 105015642742935) (lf 105015642742935)) (node (lf 990910679573217428) (lf 126456722931776) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153054011731837160) (lf 138000118136868) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312403) (lf 1080989263955099748) (lf 101166881308708) (lf 10537312403)) (node (lf 14161584323) (lf 8265105209906579554348) (lf 14161584323) (lf 14161584323)) (node (lf 52232909905947) (lf 8855464088253328293964) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105581) (lf 1130525565414785092) (lf 2105581) (lf 2105581))) (node (node (lf 14966841503) (lf 918844285615964232) (lf 7969849217236121141290) (lf 14966841503)) (node (lf 8486466157489772093574) (lf 8265105215404137693238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474425541) (lf 8486529217773582450784) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277089) (lf 999873890375467016) (lf 3277089) (lf 3277089))) (node (node (lf 26941055082509) (lf 1008906378532012072) (lf 8781695121958818873412) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 123151745499194) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905372803301) (lf 1130496974353940492) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424597) (lf 909804095509135372) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 828747003763834900) (lf 1204359)) (node (lf 62125695639569) (lf 1008911876090232872) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510207053) (lf 7896107289032050409536) (lf 6510207053) (lf 6510207053)) (node (lf 7584194667) (lf 1130525562193559572) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302673) (lf 100064887128118) (lf 8781541976481743814682) (lf 1302673)) (node (lf 34638576050203) (lf 100067101294636) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 116561655005256) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 1130525563401519142) (lf 1859795) (lf 1859795))) (node (node (lf 118209782145171) (lf 94568469446700) (lf 1044943972181000228) (lf 118209782145171)) (node (lf 112713432342723) (lf 864791188308705334) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 8412724220483030745172) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 7305541231908302716936) (lf 3326211) (lf 3326211))) (node (node (lf 55528088969221) (lf 116558702264404) (lf 882809992917844030) (lf 55528088969221)) (node (lf 128106595147973) (lf 131953610063926) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608643271) (lf 15435907174) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522861) (lf 7969786148149640167432) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 3691405347) (lf 112157300195368) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 112163071557696) (lf 5839167571) (lf 5839167571)) (node (lf 1080994217999302828) (lf 1130534358420930582) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3288604689) (lf 963880280480464968) (lf 108863999754272) (lf 3288604689)) (node (lf 12886466718) (lf 7896071249239915102252) (lf 12886466718) (lf 12886466718)) (node (lf 66526963769431) (lf 9150620998433449492552) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 855780694075883568) (lf 16712130743) (lf 16712130743))) (node (node (lf 118759605059720) (lf 963870386285101110) (lf 891813892429758502) (lf 118759605059720)) (node (lf 8412634141899923931268) (lf 8412580088802280210486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 131955623329876) (lf 1843297) (lf 1843297)) (node (lf 3260685) (lf 6493929528659879837704) (lf 3260685) (lf 3260685))) (node (node (lf 26940786663461) (lf 131951865233498) (lf 1071965575314260038) (lf 26940786663461)) (node (lf 58829979639883) (lf 109957203165242) (lf 58829979639883) (lf 58829979639883)) (node (lf 1908841) (lf 138003608412254) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989885118226436) (lf 3506557) (lf 7453250300183650320406) (lf 1188989885118226436)) (node (lf 34638307581975) (lf 123151745499176) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133264076869) (lf 1026926274868363328) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856946225) (lf 137999849668640) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 1008923973335646294) (lf 999910174259494944) (lf 14161191059)) (node (lf 140750441922744) (lf 8265060173910305767468) (lf 140750441922744) (lf 140750441922744)) (node (lf 123709622493385) (lf 8412679180088710447180) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007723) (lf 138004682702958) (lf 1007723) (lf 1007723))) (node (node (lf 121506572230797) (lf 131951865233466) (lf 8781541983078813581350) (lf 121506572230797)) (node (lf 113812943986883) (lf 8486421108292781178934) (lf 113812943986883) (lf 113812943986883)) (node (lf 7181492323) (lf 131955757547606) (lf 7181492323) (lf 7181492323)) (node (lf 3277079) (lf 891787497707929608) (lf 3277079) (lf 3277079))) (node (node (lf 1342130966965346338) (lf 16644276344) (lf 7969903271426765963326) (lf 1342130966965346338)) (node (lf 59928551710733) (lf 1008922871206674490) (lf 59928551710733) (lf 59928551710733)) (node (lf 57731139051561) (lf 909801899371872264) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195211) (lf 8560289124092278980616) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9887797121270329483268) (lf 116557292929064) (lf 8560181045397803286550) (lf 9887797121270329483268)) (node (lf 9076626847213796245654) (lf 1080990361923141672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 131954281152576) (lf 1761367) (lf 1761367)) (node (lf 1153054011597586608) (lf 138001863180324) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1286293) (lf 16644137080) (lf 1044931877552914468) (lf 1286293)) (node (lf 15235342531) (lf 94565114265644) (lf 15235342531) (lf 15235342531)) (node (lf 104576584825608357357961242) (lf 8855473095452583051340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018097) (lf 1130525565549002822) (lf 17249018097) (lf 17249018097))) (node (node (lf 158336117121040) (lf 1008916278163537992) (lf 7453376411968333201450) (lf 158336117121040)) (node (lf 48933166964805) (lf 1008906378532306998) (lf 48933166964805) (lf 48933166964805)) (node (lf 127558718603460) (lf 8855473106447699329120) (lf 127558718603460) (lf 127558718603460)) (node (lf 3195173) (lf 7010510420318724866056) (lf 3195173) (lf 3195173))) (node (node (lf 90673421238059478307602444) (lf 1080963973643681832) (lf 8781623065464292442182) (lf 90673421238059478307602444)) (node (lf 778319) (lf 737338) (lf 778319) (lf 778319)) (node (lf 1117024664621465828) (lf 1130512367516958732) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408215) (lf 7453277316283856453644) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597587) (lf 3359083) (lf 891794094777729044) (lf 1597587)) (node (lf 11216124835161333628944) (lf 918844280247222312) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 6510190665) (lf 8855337980866691924032) (lf 6510190665) (lf 6510190665)) (node (lf 7584194661) (lf 137998775910422) (lf 7584194661) (lf 7584194661))) (node (node (lf 1302663) (lf 9328869434) (lf 108856349065248) (lf 1302663)) (node (lf 94905178115550791936065562) (lf 963864884029112364) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 117661166649416) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 138001058709546) (lf 991349) (lf 991349))) (node (node (lf 14563860629) (lf 954857689472204844) (lf 1071967769371164708) (lf 14563860629)) (node (lf 125908377182403) (lf 100061598400566) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913153249393756520526) (lf 9150593983432754987092) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3514795) (lf 666607513789169672) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 1080980469271363668) (lf 999903583229689918) (lf 1368103)) (node (lf 128106595147913) (lf 954868679756480570) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407277777063) (lf 16107044970) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260721) (lf 882806691161735176) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 8191264177221939052564) (lf 13221568645)) (node (lf 1466515) (lf 1008922871206674472) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 8412670166292385923136) (lf 5839151123) (lf 5839151123)) (node (lf 62129856897103) (lf 1130496975293464602) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879456909) (lf 1080973870792310856) (lf 130854232637472) (lf 11879456909)) (node (lf 35738356260913) (lf 8486367059599694495788) (lf 35738356260913) (lf 35738356260913)) (node (lf 66526426865737) (lf 9150666034429723279432) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164312) (lf 1130514568956166192) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 155035032051730) (lf 1080963976596946998) (lf 1044936279760633894) (lf 155035032051730)) (node (lf 1630279) (lf 7896107283534492270646) (lf 1630279) (lf 1630279)) (node (lf 6510338081) (lf 14362034262) (lf 6510338081) (lf 6510338081)) (node (lf 3211535) (lf 7453160220494521352200) (lf 3211535) (lf 3211535))) (node (node (lf 57727649128487) (lf 123155772162144) (lf 1071967774337515594) (lf 57727649128487)) (node (lf 12175328519692063694914) (lf 1080973869248479290) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 57731273498665) (lf 1130488177992351752) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522881) (lf 8781532959386884407304) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490004101) (lf 116558702633044) (lf 891813891356016662) (lf 13490004101)) (node (lf 11437512784544503578662) (lf 737320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974708232082422267924) (lf 8412724209487914467392) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584161841) (lf 138001460477984) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013756563) (lf 14362402902) (lf 855775192826560548) (lf 12013756563)) (node (lf 4765294659) (lf 8855355984270085161004) (lf 4765294659) (lf 4765294659)) (node (lf 16711885013) (lf 13690945612) (lf 16711885013) (lf 16711885013)) (node (lf 1007709) (lf 909831586588475454) (lf 1007709) (lf 1007709))) (node (node (lf 120956816408716) (lf 963875883843240000) (lf 8781559997477323096102) (lf 120956816408716)) (node (lf 127007486189767) (lf 8265096208204882935862) (lf 127007486189767) (lf 127007486189767)) (node (lf 15369789635) (lf 15033172058) (lf 15369789635) (lf 15369789635)) (node (lf 3195163) (lf 1044909887320227848) (lf 3195163) (lf 3195163))) (node (node (lf 1417261) (lf 954857684640038952) (lf 8781695118660283990078) (lf 1417261)) (node (lf 112713566560397) (lf 1080980466318344250) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500509225) (lf 1130525561388253192) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178833) (lf 5682272791614206427148) (lf 3178833) (lf 3178833)))) (node (node (node (lf 95118293049477) (lf 126452897726504) (lf 909811792090497050) (lf 95118293049477)) (node (lf 1515703) (lf 136347495776296) (lf 1515703) (lf 1515703)) (node (lf 52232641470535) (lf 918844281186779208) (lf 52232641470535) (lf 52232641470535)) (node (lf 974899) (lf 138004279394340) (lf 974899) (lf 974899))) (node (node (lf 1745045) (lf 105563585773608) (lf 111063023042596) (lf 1745045)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 13691076684) (lf 6241869909) (lf 6241869909)) (node (lf 17248952513) (lf 1130525565817438282) (lf 17248952513) (lf 17248952513))) (node (node (lf 1335331) (lf 13423050824) (lf 891813893100847152) (lf 1335331)) (node (lf 4899528713) (lf 8486511180285328752694) (lf 4899528713) (lf 4899528713)) (node (lf 57731273482311) (lf 9150666047623862812768) (lf 57731273482311) (lf 57731273482311)) (node (lf 3227943) (lf 7969741112153366380552) (lf 3227943) (lf 3227943))) (node (node (lf 129754184655018) (lf 109955995090984) (lf 8191327257303536304202) (lf 129754184655018)) (node (lf 7449731147) (lf 15033172026) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084363) (lf 1130534357749841932) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342681) (lf 7453340366678639755276) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p39898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6140d2531f8b1e0b9c1aa531d8dd21a54344827705b60ad298dc2e7090a0d5298cc58f069d4c5e93c801d03b94c560d1929102fe077474e5313893e14d2988c3ff08064c3e75f8cf11d79248e30582e709e20efa3ecccf11ded1c2e3ec92d125324a6c38589231d3d4c363aa810aa617031406592ad1c7d4c1e7248cf11c9537ce06587109247248c94d87d90e164b449838df2941729f40e68a0aa6130154000810aa5fb02ec1fc92fca5f74bec048530783ca2c4e37586e90ce6197458952f390961e6a491d29b0fb23ad4385d2d1253201343768265057606b404d80a302de059c010817f02be0f2c979870b1c8237c47388e9d1d863afc27881e912451c2e98393090e1607840f28deaa613398c7258eff016e101495753078dda057c6f78e6f1c7e3aac75781ef09e2248a979c16b01364a649798e22a60b4c0404847118e220242981c8390ea94c063aa92ff90721d02388c7110e854bf6048865d25f71d1410e87a18e2a1e8297bc005069d4bd63058e2ea5e321243a847d98fb2013434a92f103594bae01580b125d30154973c091250f4a1c3924af7890a04423ecc6eb00ca4b940ff929b0dda004c00e8021255a4bac97b8097014605bc0458087079605741e687d902d64ba23ecc01d255a05fc37592e503fe4bd49738af71c823b0c75f80cb080a13c430583bd0fb2050297cc8270ec52bde0e181e10e163b440938dda8e170ffc3058af703a61e24385873f012202dc71c84f11ccd4b9e7388e3b1caa39f49738e7aa5ef1ba415b82bb04ca0b6a97ac6eb25ca07fc97982bb04ca09bc71352f3803a4ab401080a302de05ac1e58e251c3e386c7178e3303c2182c2788af6a5d34ba471152eba5361a5497592f184ca091a977c6e9012e49ea73bce771b860de473c52ed839a2832975c01d255a008403292e5056a0aec15e80a302de05ac1e592eb1c4a388c70e8e3325da387a975d2e925d63afc73d8e631dfe4bb60f080b7080a4a32975c60b15014ba672c8e9d1c7e3abc75592e7816e032c20292c989e24b22972c18903b94b8e15e8174a5c30b3413282b48e231c443ab810aa5bf02449468741057a4b7638782b50efe093c0d152db857a4b6612782b4a5af21243bd52d581964b4e2788140a5a31bac102522d879a33c41ef8efb1de20fd416f8375259a3c2c20485310a6a14dc23b922ca59f21243e452cd87ea024439e87410e0e1c3c3ef87cd085614641a652cb90961cfa964c1410ebe1c2c963c73f01211f663b188270fb14b1638392c38ed205da960c2b7014a4afe15e83f1257b05d495dc09125734a1c3b452b780ce053295ac6950d12012c026827724fd4ace04b8228a5631c1c3928054a55f032c048873d0e7e1d04383870b0e1e1da43af875502ee050428c810ca55b059c93c52ab837a02dc0ba87690eda1dbc383870f0e221cf4394879f0122016c20d821ea55306f408581a3254f1d5c4138780a54b042c02a92a38ea2212439252a1850a0ad294fc0e70ed64a76425874aa5374a6c1428ed6a5370ad413f8ed6a53301a40ec482190a2208294bc78301221c543a252958e6a4a4e387874d01cd4a3e033928ea52306140d1528f81b20542946c21925170244944c799250f212439e5285817608643cc87070e7a02441f983f525014a0e20083fd25033bec6788f02a4ff027c15d527d812e0aea416c6610e3b1c74416527b85b60ada93bc04f05d649da93cc06702a149de349868906d60db420684a4a4eb194405182b68f4f0c84287846c8e431c843d352738316063434e471f8e3e2112938c6a70b8e1afa40cc8190f5149be3568345091149b611d82488f47216c3d1526b82de0ae2934c2890491499e07c815ca4cb111c26492638a2203e423746c38d3e1b0a930c6b509aa1bec14386ce8fdf21043f7480190b6200240cc85b10751fd62fa86ca8f871fac391c85b0fe91c6e11380a488871b9c42688530e461c6c4008819102213d42b5856d0cfa0b8c01c8591030210e42218311001a1f0c4248704a4bf1a8c258843708b533e6008801f06690f0e17983c299e301ac20382f3079533ae6758cf10b72173467c4cf19a0216ec67b4ceb99e233bc2e08ceaa4bb1be4369525b8ef649664248798a4af025c92ac0990a61494e206816d24a3127c296524f800a00041fa837b08fa0d34086924d8f9e492e4138756a4930dac923c5970b421a72922c09d0142008a921c6e7102221044295241809e101c1b4523f8cde48f620880a4a4771a2c34b84a4a4731acc368523787e610ba91ac50b07dd48ce02480c100c548c6024922f874a018a916c34d245710ac346c7c9095321243ef43c380d6101c1e144a389521a3425152298dd21bb42a8452f9bb613c46ef452b8a5e028c29552278d36091a912c6e7058e213c42887baa447144c37a52218a021b641da861b243f13d490ec6e71002486e42d884ca4331a7c360856d242f20f4407c851101d48560fa86e70f2a20bc42a52138c6a351e28586f489f31b6428083b509f1052e070814a9a17342c68e84b31a8d342e25b84bd1a15484634f86ab0d85255e4b582a112ad112e224844b0045483e31e8090a41b1b6c11a82a905420a6a905c4fd0db2146421e84f4a413482425b84b91835482660b84c11899481e9038b3f09822dba903c4b709722d0a35fc69f0d7d4816210842519d1) (ReplayFast.packedGroup 6 0x508e9918eaea6131cb43ac9308a8271014941540da826503494781670d2a1a240cf827b13f54bfe97f81a69cd339a43338e6aa82706e40b4940d251e059c34a8689033e09eca0954219cc633c4730541f8ede1d5c087941d8a3205daa09ce550dda1ba473e854d0a7e2e12a06c1672826095ca06941b837239d2a0cc53f2573024495c817aa82704ec9c38167251e1ba470e80b128260b64a0581bd251e38740b38e29058605a4719940f251a077c9cc8e23039a2ec2a09d28f2826379401381691c66503c70e80b101221cf442487690e62025c0ba806f282f0af4a0ac1df0451504e94781691c66503c70e80b101221cf44248725272238040148055282306e470f540f87fa10047178cf11c5950360b38257272a397c05880550e4a212439e81671cbe02c40b48ee507ee0242a05ceb904ae3892a04c0970dd6080c72a92e30451501e0c287430f0202440d4857d0c8219449418f0aa80b032c14b8257027e4f64a01d3030ec150069ce8baaa7ff20243c753fd8cce192a9fdc267274d4fde9fb8e52a7f30f2c73d53f7852e3aca3e3c8390f8d1f4e3db87d2a7eb01940fc81d8a7e70fc41fc8e9b27e3199c32653efa6860242254c091086212a439e53ed805202c402b92a1a542039a9f5c0b11cad4fa606480c71c7a4a3c7104e039c06042c03380c5029d4f9e74e82971d714f9603492e4a7c702fc11453e1a6d605d29efc297027d4f7605493dc9c0f00a470353dd80de015c9edd3670e694f66065810aa7af0a5c0e853d582ce0ada0a6c0670dda08a404b80bf029a49e40698162a7a70a9410482ca98e308241068c70a7a31bac0ee8202a70f0a2c9df805104fe4a3c34a8689025e4e1c13a47ab90a21eaa9e7c0b102ea042c9e6d3030ed94f2e413878ca7931bb437493c78aa214aa9e2c7cd069d1cee3f387b70e754f0e3c788090e714f060158e3aa77f0a2c13f8e428f7b20fc3de47198e321f9a389c8090e254ef636093bb8dce20f4428884e85170a2c9dcc69504954a1e1bf8d5581224a1c02b47a5802200ec0b1814e85171e949dc8067251e034c0a7927902d24e749d086e9054e0b5c37686890d2603e4145812b094a152c6b48d331b4235546be84b30a323c129dcc7a5273a4e841428e42a76f1ba409382d6a76b047416b471f8e3e1fca9d8c1b71ce94e9e16682b48f4b1e9460648038e0e3a123dcc285048d1eb62d181b28f53214440147a58f4a31cc1428695274e3b223d2ca810daa0af415082b51b623b245ca8235053a1ea43d6885b10821ee441d87a527620a246d053b3842a0b1a9d8c6ab0d82097c0df82c6907f210441f53af8e8a02429d6ce45251e38a29d5d28f1c851fb642887eca75303dc12453a784924e1c72153a5850a0b5a9d1c1dd1d414e7615e939d181949663c3925904314e869ce8baaa73f4a440d193231c7d4e765ca82a918e54e6e77083ff1dd14e6603381d8a72f059c15d528f82ca4a3a9c8c06727214e560338027005237d4707939181a6054c0a752a18e96212c393527b9c7e182c7254b13a4f64a6c1038b12a4f74a8410386e9272249ea297c52f1b7d4e4e37486eb082219dc3265391a542081c37480a302ce05ac0b7865105b64c742d482b5049e2b1c7658ed513ca10041098e271c861214985c0cb26c12bde7578ea526162bda9c7c2e700194d8e20083fd26c54e360b5826705754e2e0e18e6ca71302f499f538781a64ab29c2c64b0ca2194c1f892faa6ff4dfc15d4e038216032c0638e02a707074c965c09125961e229c0c8490f0d4a8613f92a0a6ff09f415b537d857a0ad2976ceab19e23a9296fc18525be4bb4540537b80d207640ee81df02fe4b7a9bcc1850b1e06a29bbd2ff25214dd641c877ea6e7042c7115371836e06f46e1536f83de0794737536b8eda4d9e41c8728a6b3376c6788dd4a6a706f49a94707a5361c2c1fc870f0e0e099c15a8e57057a4af2383c70b0e0e1c3e05b8e568e0f4d9c3858e2125360fe4048873d0e821c1c38787690eaa4dac7418e5726b2042c086824f08ee0ad415e817b0a6e14ac74b84850a323a446b48cf126db182c749536ba6b201a40ec81dd25a2004c00c8e6d038607146e28e99017a018c1d3839f1d2a3a4423e810ca6cf1c2c94d83f926ce3a0c03481d903be395c05b93698cba4a2a9b3c70b1c424d6494d83f91cae02dc9b3824f056a0af494681e11cd94d9e1fc8710a6cb1c3c98653639d2633c4748536181224c040885359818a032c9ac535f88ee121429a8e96a6bb02ec048535b90b61ea29acd2ad1c794d5e05182baa6ab02dc0598dc0a5e71e24979821aa6a700a402a53519d26163c779534f90961cca9a6ce3d1c96163c6788e48a4371a1c373921b10614d2e31d8d68a6934cf499f477d830a4c840e9877d268f212c3c452ffa5fe1dfa989c40d26254d16048807126871cf44248730a683010c045533f80ca00ec043533d8dda4cee08d815ca6731bb401d803d02c14cde013871500b20694392800b0e0e1f241a7533587fe100c77947d18fa61c6604887190e8d1c563bd87830e0e1c5439287d125ed4cce38793318e820242997c0bb1d4a371c201932d81221cf43a087070e1e1c943e692f7a5ee0162995c091069e1d04994c8390f99301e1fc865d1b2a301c0e6928ba516086a993c7070e7a0242992c4090a694c8e0bf81dca643)) (q (ReplayFast.packedGroup 6 0x1daca15c10d02ee50a623b85370a5539de15e81b5049e0ad405881090dda38f474680cb05523a2c4ac815d027e03e409587610ebe2f8474a883910961d543b5810d095e05da0dac2bd0162041c08481b51cee38f49ec8757104e1d0c9f9d3f30121507e013806ea7e7028c34a86910d120fe49b18e9b1d2e19440b7827b1d1a2dec161939d076e3a1474993f319e216c273bc1091cee4c3671d80b103724a9273bd3eb1cee02c49ec875110921c949868df11ce2009c0dc8054a7d702c40de92a4a61b4f643ab88270ea221243988e7701624c349f592a4a81b15f432853eb8162025c0dc822903be4fac04d817f000607740378deea7d71d0c0488781014606a42be86511d0219044e9530da7b21d5c413878d0f021d0c05880a3012e061404881a90afa08a432881df03a60744a038641052e05bc7744e778162025c98693d90eae209c3a187810f1a4fac0de81b9038239c49fa8229045e077c7378e7f030a199c0e980910352190474041b5836a1bb4084815f261a4f649f581b9037a1d5441c8761019639dc0a084f11ce24fd473e8e6f02de501473a53eb81624a92986c0b1254a04240dc8e3a9cef02c40848e77104e1d5c3b793d9021e05dc72584770a6e33c42958e49090a393a73bc0b10e5639dc3a186ed0212057c05880a3013600b49868cf1078e0f7c77593e987ea0242986c02b1cf539de376810902be014402a8057037239ec051809b19e20f1c1ef8e76836b1bb4084815f0162041c051809b1c7a032c9ec87510eae1d54424882710721c943a18761028206d47498cf1078e0f7c7488e8f25ef0dfc704c02d00ad06d634a868909e23a5c0b7827b1d1a4e741db809082131a54344928f02ce05a4a0692f7021206d413d93eb1d1a3a5c72b944528863a0c9cc81df1c120b0c5bd8e85283e4fd44138ded0e6e01ba704d44527d605d49e7876f27d2209c704873727220d460378dec836b06d41fb93e502124bdc1a88e59016202443a09429107200049865429a7ca396405881671d4206d404b873d10921cc43b48175057a0b0c74e82292856077c0374351816a042497b835100021c42a04c74301210d4602894092852059ca0481b5021204ec9c380910e8650ac41383510f6a07940e682b11d7150260da9409016a0244a15c10925ee059c94786950d121d043a18839104e1d5408580c72856507c5bd827f04e950ae6f493911c0950269f2806d01520d440f480910e7a21243b4940886a302a49f7806e836b042497b816902ce025c7728e67016206d4048873d0e82212441c87310ed21d540ba810b057a0b0c00080c71d86385c114939103be01bc6fd41b582d2513477f8cf107ea3bda084d2f7281a05a4051809f0136093ca158e971cce4f940588eaf1cfa00ac0c1944925d6015439288490f921c14a268eff19e20f2c77b802105ba0bb40da800d1dde15f4084837906a1513605183fb07fe3bdc785944b8b521942a24d42b02d2093ca068e971cfa4f94757813b270e028c04f809b038e06b47848021285a0f2c785860b1dfd50aea06816728564fac7468e5726c65114a218e832732077c73692c710961ccc0378ded27ea3a1416181c32519510ea06944526c64bdc9f5813b270e028c048873d0e82212441c87250f9a510c749860b1d3619442be931b1d22167474c94478726015aa22c027005237b49c88e08a88750349b192f70146026c67883cb1d220b741768485069a0de4747542b87ee50aaa1ed43d1cb150aea1594418f9a20e43a0943f816a0242a1ec0b1012150e6161821ea8574bdca1594390146026c0288e7b19e20f2c73c82dd05da121473b834ca8774f947375439a856093c97b816902ce4a3c051809f01361a2434981ad036600841e58e631dc202c404892eb0e7a071c4248f010ed2168c0ba8ef309560aa4a17c48517d950ae9f2824f25ee04ec9c3809f2856182c72c8e6f25d6071c0d98eb10afa168c98d8ea4a857093c97b942b285e50e42be931b1d0216a473c543981461944740542fa5ee028ca1786510afa4c6c2d492eb1cc150be9758e6aa857027c0d9857d263650ac77d8e810b46071c786542b8b5250b473c81c71df14bdea06813b270e05a49478e211c3a38cc9f280b1281e388c048873d0e82212441c87250f9a50bc12794391c5e182c71b942b25ed50e6051809f013633c41e58e2d00420b7417681b51c5615f4a19c379069d50be94781691c66503c0b38e29281a38849f28e231c3a02c40488745101220a43a188270f6a1d0441c87cd0e7a2124392813b270e028c04f809b285e4bdc71b860b055e38bc16183cb1c4a0084a1994378afa06ba97bc0a30ca216a4a16857d1c5a38d41c192f6a85f4a3c0b48e33281e059c7148e1d016202443a188270f6a50bc71282c3055d50be947942f1c3d50d629f8430a867025c3239431855e194c15e822ea85f4a3c0b48e33281e059c714940d1c424f947118e1d016202443a188270f6a04ec9c380a3012e026c37581c71c6a50b471b860b055e38bc15e83c7079608a400f8203010a053aa16c0a30b3e1942a15d28f281a38849f28e2302764e1c051809f013606b40d98e1f0042071c1e58e351c5e167c3058e36a647026c94881a32646388aa14c0b126aa396aa13c1bd037239c2a12c09b2522068c984d3231cb14a9698488090f06068c00380032549) (q (ReplayFast.packedGroup 6 0x3a4ca368e84a84f51bca139460a8df1ba40b582d9013605fc0c093a303ba39c472c8eab28db0b0c2788c5ca8c310140488743104e201c3a088390efe1ba40b582d9273e068c2c7824f28de51b4a308e6309e21c1aa37c57d080a028c04f809b1dc23b6c75084f103ba00841b884770a4951b6a3082c328da1c1aa30c40518ba5184a36c4f11d7d51ae37481b502d60b642028109013638f47228e391c8238fc0de82c303ba05fca3053098dd206d40b5946905b2101408493091c7a391471c8e41030a06f41619460a8d3101405a81090146026ca3493871c7a51ac71f927b0122182c67883cb0e824d3472482dd05da20e472387cd286551ae08480a3013e026c0ee93f5004205fc6f38e3b004e06e4048939f0e7a15f42c788491c92516e392945aa8d3101405a80910e7a212439294691cae514c72a5469880a02d4048874110721f3498493190e86209c403873d10921cc404d946509e23aac0ec93f503be507c6fc54658a7e1482991ceab09e2359298cc0a301360ecc1e5802105ba0bb40ee8ea31d064c649765309816a4c2298cc58f28654c2604d80a3036a05ac20280910e86209c3da930907960b74678874110721f349918e571cc20dfc98c53238c8206d437486ed0a9a026c051816b080a02443a188270f6a4c241e383cd19e21cf442487df26460a5ca1fc53f17fd4c8e76d853f06fe10aa984d30928224c8c77054118daa0a5c1568bf70562303416084f109de13a430486011d2636d4a07c25904a2486a984d3091cbd4fc63058bf2a613398c14b860b09e22fca0dac1b50212386c3208e330136028c9848e2303ba00841e58e2f09e2388470f81b90dda1ba470e854d0a7e295a9cfd29703494c260da86411c66503c710920f01464c2471b86510afa4e7c0d2878310121d14a1f539f837a070471287b31c694c260da8e210c8238cca0781091c364c24717932389e24c763058d68a613028c04d8cf1079638b416e82ed0b1e38ac1bc834f0f9a20e43a0809101623872320c1b502da3884a088640a5a738dc348868903ae30143c485b5109633c439f8e2f07fe02423d9c0a327e119060da816d1c42483c0b78e291c3a02c434480a30d2219041618e250f6638dc328864d0afa199c0d285b10f0633c44048e2f0e8a4aae1f980908f67483c05887b30f0620243a283f901211ece0d182a9141919060da816d1c42483c0848e1b02de38a470e80b10d2a1a2413d80a30f6606942be86410ca2389471b858f1c5a33c471783ff01221cf439f884910961cc43c492d31c460a5c30581d68c83483c70e80b11c521ba410382d92742509471b864128c1483e04d817f030a077471147b3836a05b40b78e290212386c7108e1d01624aac34a868904f6028c37487830ef6202442487450f321ecca0582d9043e4e84329920f0c9a38da3d9c16d036a042470d816f1c521e0c404877f10721ecc39c92d31c460a5c15652d382da3874058809b03b24fd40ef941f1bc94aae051809b26461e0c3bf880910721d143d9809105560a5c71181dd00420f2c1f98e2e836b1a543448107036a4aac9699309054e095c13d931d273e095c04d8b2b052e51940d1817f03020774737546787fe100ca10525ba4b6069a9cfc10901364e7ca32c77f10721ecc1575463852e2caa984d309036a397aa30c0b301221cf43a0884910721e643bf821f034a18ec63954599d42078473a542581461944326857d0ca6069492dd25b043d4c260da945d1cce4b4c95581091c724c74a1280a3013639741668e5b0166516473586510c9a15f4329821f0f3a20e43bf81a526424c22a2fc1dd1cb1516672d840526f64b7c72c52d3836a0424a2c945d25a638e2a2ec16f1cbd4b4e95581b5263a06d4a2c8e67057a4aaca1293a30196028c05a83f701221cfc3a0884b10721d7c3bf81a50afa1944774858f1db633c49698ee0a8b70dac1b98058906721444198686a84b4aac0da82b5049e50943acc78310121d649ec5459a55606d40848e3904ae4f643ab88270f02509498ec1b91ca94c360c2829703be0742955c1b51cad1c1e5bd821985522fda0dac1b504324aac383930d049e4e9c745530d836a0864955816f1d2e042471e80b127b21d44424876928a91c1e10c816f036a4aac08380a30dd21bac742931d0e0e194432686771d2e041c37686890dd21a4c2ce85eb0a9a3a44255853f090a0dfc64c52aba61a51649558e70a8b302c49f09452a8af1db40ba530da61a093c0b780b1274e3b5473994530e5220e43b694558a7e05ea986c10928924c32a29c1b90056015210cd453043202c495281b9036a0424a248e3aa8a7086408481b51c7a512606593ce8f3f0a5c1554219820e04240b894491d1a514c6f681091c7a06d4058809b02ea39dc3b78297104e3a0c3cf81d927ea077c7428e6d03860862a29c1091c7a06d4058809b02ea39dc3b78297104e3a0c39b81d9289f077ca0f4e778196510c09f41b5857a06d412782b51cee512612b94492746513c0158e74a8a34b9c02d544f82123914065810702e202c4051809f01361bb437480570e4a21243828751001a043416e8477079614ac770855105c20b9c76c8edb072a0da29d1c09b02fe06149d15449820e04240b8837f0722512476d84911dc551261b980a3013e0dfc1c48edb1db20bac1b454438ec21d7c41c884b0eaa) (ReplayFast.packedGroup 6 0xfd4a1381b527ca041c0b5945f1d423ba4048873f10961f5ca5b89231dc152de0da83f529460244051809f013652d61e5948905da3b6269fc4851a7d528e1fa8091294652baa59cbf7052e388c75784850a4952c612782b0a95f0fd4a1381b50212028c04f809b292a0f2ca4482ed1c8d528e0da93e507ea02443a18827100e1d0441c87550e7a21243b494a31cb252bca469465a8ca3abaa51c3f501221cfc42587890ebe0a5ca51813ea95f06d49f283f501221d0441c87550e7a21243ef87690146026c72c837f291a3abc278853f1d5610ac1e683c6a947002400381d103be0dfca5154ad8056015aa55c3cd085552a61bf8056a94f028c04b809b078e02246fc84f11bf55296241921aa94706d41fa80910e86209c3da874110721f3432d8097013e0d3ca50c57d293f06cc114824f057a0aaaa4ec2bd0451526e00981aea9331a4c28b8689067e12ac5fb8bed09e2525e2428e2ea92b06d49f2810929274e1ca48d27b1ca5523e30583bea91b04240da93e51c7e05b471193d91cee522e1548174a9131d0441c87cd05ba00841bc9437069d4bde97b8e46a90f093c0d6542787ea028c32686530ca215f40da942d0136509c1bf80910e321d042168839079a1f341e3834f05ce3c02a13c0a30ca215f404d8383284e1f441a782dd05ce0f2c731548189e22fdaa13c0a30ca215f41c187190c9a194ca4084310a6e1f44a13548588ee520e065810ca84f0d4c1a7847705ce14aca13548181460e0c38c864d28ff194ca1a47478e8e0242a3ec53f095151eea2e8e66a8f34b8476a5477a5c2389a941d3670fc5196e0da81090146196c72092831d7205ac0b7870b1c4a3b0c328942d2896032c2be8ec51d7a0e0c200946d890a04349268352a50706d432d80a30dd21baca36931125063b1aa3ac60b181951ce14b8009001605141dc81d6a8db02443a188270f6a042432d8e41036a4f9474e82970146027c04d8e5b28da3b0c0b68e771c4951b69f28e9d052e2fdc15884f1049e3afc1e580210359196e0da80a30dd21bac32d9283a5061932a30c297176150ee01581c300a9196e08481b50cb61c2c9f28e5f1cb250ec71c54278146026c77f8cf107963bdc16e82ed284d50ee14b865b036a4f943758e5503fe0784557425b84b6094c90d53f9863a15e29b1ccf11dfd282e24293608cb706d49f280a301361ba437593630c9a1c2c16c8a0b28da4fe416182151dd23a84764865b1dce50ec01083cb03fe3b8430589e0a87706d40848e45013e06bc0d685a3049e09a476d8e29080637ca9fcd363036a028c326870b0dd20b64505946d27ca0424375946127f2394c75981ff25114fe60da80a3013e026ca39928d038651d40d6943b2742008430593f8a8eb51cc0488743104e1ed412782aea8c33ba4a399461251951ce31e8c72a8db08341078a1c94171ba40da80a326c6193438582d928da31dc9f282c30412282c750546d836a028c9b1864d0e161ba416c8c7705863ba41fc82c3251651860e18e74a6c71ba437593630ce54cd699a8efb07f63c0aa2fcee502da38a2a2cc2c312d9508e01581c300aa1ca441c879d043650e40f08ea0a6c706d437486eb25054a26161829715314a0ea1686768c830244945873d10921e64a1c9458836b0424051809b0dda1ba432081b502d64a0c3268653251238f472b8e8d1d2e4d8c058942305b23a1416192fb03be0764741854d052e14fc5d25423a512395c05886411d2e4d8c048873d10921f7c05192830c9a194c3d98e99261314fc1c98430a513028c94186510afa190404d93092512399c0589461284651ac76182c3284a05fc0c2945ea8d7028c32886910d121ecc2d88cf107e63bfaa30d289250619040de81c11d861ecc784542381221d0441c877f01364e7c9909422a8bf077475754219c7e06149cf530787fa10049835289a8da028c94186510afa4a24a2f80b5273e0ff42009420a8bf026c0bf818528bd4a26a3680a3250619442be809b0d221a2405892890b6e16c419f946102fe000c0c281dd25da0ff497452b1a5621cf2944c0b128da028c94186510afa4a240c0946187ee4e7a944c0b128da4c2405192830c9a194ca30947328d602441619289043d51ce051865101360ff42009471058650940bf818503ba4bb2a38cec50b3a3af2a36c0a32506193431c81bd03720704a3680b107ee51ae941863901461934a36871928d551be72087b31ca151b67348e5aa8d7028c941864d0ca61944a308ec50b3a3af429f946986fe10c2a30c7b31cfd4c6614b8beea613028c94186510afa06d40b586411cbe4e8c77280b107ee4e7c0de81c11d721ecc7735283816a06d40b5864101364c2474d8ee91e164a0c048873d10921dd498c8eb303ba07640bf81df1d0206e4a19c02b03314c660848e532506024439f884b0ebe028c04d8297027e050c00484f11e0633c41e383cb1df60f341768ef106f24b32984c0b5036a05ac320810926123a5c7728e4f26323abc14b943307fe100c3ecc7d91dfd50ce98c8eaf030a028c04d80910e7e1d0442588390f121f340eb860b1dfe33c41e58ef705ba0bb42c79427a8663bba98cc0a3013e026c0ee802102fe0f2c73e8eff037200ac1ff939f012215f42c7873d1dee2124a2d5309816a06d40b586e9080a51a416c930928d602443a088390f9a4c64a138e571d1a)))) (q (q (ReplayFast.packedGroup 6 0xd3aa60c64d0ca6190405a810900d24b940ec81dd1d2e077c00c80a51cfa08940dc928b1d854bbe32092ef1dfd52ee424857d0f3252ec3255499859a3b52a4aceff07e65102a2ec26f27b24bd2977c641081e3bdc1bf82e7013202741f980b525de508c75780910e7a1cfc3a08849109620e43ef87890f9a0d3c2be864b0ca610b41e683b5079e0f4c0ea8eef1bf64d060ef9340a8474b9474b945d1cf9248e4918090a71f2124966c7df08594ad60de939e8c83190497781090dda1ba437592cd271e193432892b500d633c41e383cb00360bb405283ef00fa02fc33b85eb29860dfc5e052b5a71e194432692ef0c824b3427881090dda1ba477094c1056e4bd406592a9256a153473188a18a7e2282954c1090576093c37486eb0cee3afc2cf8e93030a4aa295ac71b059a4ad29c7d2ef0c8213c4207840b1de65304a4c52cd89e24b34326938f00d60f1ca5f83cb079a5254976538f82123b8475582b7016a0fdc03492e503b23a4c1118ebf037a4dea966c13b0dda02741f8840b1dc23aac05a92e51d2639ec0dc937b1d7e4fd40af88fc8c830a9c08486ed0dd64e3c0e5864100d633c420583c7079619341e6801b05ba0bb432980a507de029c05f92cd1cf23984a118ebc8c83190497792f5019602d41fb94c781221cfc425875f027d52e66fc820125130794944464180960a9c97781090dda1ba4375938f039652e40358cf108160f1c1e580a50c9a19441e682dd05da029c32983ef017e19dc2cf92cd1d22398475e83f7037a1902a5cc4f1016a0fdc048873d0e82212441c87df0f9a1dfca5c864d0ca2194c2be94bd1de6512c2ce8e931e0253160e09320a97b0fdc05a837f086214641a954b989e202d41fb80910e7e212c3af873d10921c942078ef306fe04fca36c00100ad50de0bf800b030a0d3ca1b8e92a71f13c49c794bf29724bb29c7ceab07ee01a497281dd291a05fca5e52ef827a4bbca368e3302124e3c77282bb056e093c15e93cf1ccd52ee329821ea96f006c052546d8dd652dc035840b078e1bb41e582ed07de0b7400d83cd297e33c4a5d84f125de04f40848651014a15f403e80bf28da4b34a61d42b1cf23af4589c1e1162551b69768e2308020dfca3654b7a97613c4977813d02124bd477082bb056e093c15e93cf1cc54bbe09e92ef271e3b949c68ed4a71f0a5c757806925ca52fc0ee8e971dfe05fc73e81b9005602d41f9939f012215f439f86511096103c384938f1ded4bbe02594bb296e50ac08482b7271a13c4a60806b08160294326822725dd52dea5d84f1296e5306770938d1da152ee2788297297638ac03492e503ba05fca5e94bf80d20774010840b079552f67798e931cf6103c05a83f7037219442be939ea9770a5ca5cc40109e252dca46ceab00d24b9405a948ca96f01ac20594af878e0f2c1e6949585ba4b3605a837f259952361bf8e931cf6517604881b90056248e3a0865ba6ce0162084c0b5021106d678584851c6d04260da81090146248c32d8e4919e2512ca4a5443a63a3b829b1ce2d1d4a3b6c0658e77852e051232dce770cb605bc0b69363288633c4a2e948d0ebe212c39f94af012152360a0814301960a5c714545d836a248c9f2945d291a0242a57d4892735528e0028056a6c7028c0da865b2896510a984d2e11d3d196e98481b50cb6248c9b18e7727ca0244a5192e102d64a6c048873f10961f5c73b94af296e33c4a5c80090196523c71754b9a96e52bc67880910e8220e43aa873f10961f5c39e88490e4a39dc713810d08ee52e4a478ed0a973028c04f82dd000a0da41b98056a96f248c76554af836a4f9474f54a38e7e212c3eb875f028605040049465052e3b6c7748cf1291e3b82a32c743104e201ca328e58a9130a5c5fb5309836a248c9b187192611509e14b9474a5eb38cc2788e2ea5b73c2c27892809cef248c0da80a325b605bc0b692f5284e510c678944b27360a5ca4e8e772911527671b83ff1c5d510e0b6816f124606d49f28e611c5a52740659442a84f4f94752944b28b94bd696d816d02de248c0da93e50146024439f884b0ebe1e24a4e8cf128965234a13813f000e032c0eb92f51c6d509e96d948d0e8220e43aa873d10921da40b78517027a0a5ca13548d8e8220e43aa873d10921da40b781b527ca3a84a468e58a93b38b47528edb01964f7aa44d4671cd551de41c870ca8bb4bb41ff8eb2a5b7248c08481b526c651740b880910e7a1d0442488390ed21d54a3b8e3325b6399aa3bc1b5124651749b184f128ee33c473192af1c5d51de4918e61255e38b2a2ec1b512464d8c9f28e2b02d650ac14b80910e7e212c3af8789027e001c0e881df01221d0c41387b50cb6025ca4e82aca6c7028ca1694131dee51349b1542da8960fdc77b5309924606d4051864d285a512c3298ef71cc24c2477c542b9db63b9467884f11dc138ae97684f11d5d248e1fa8923295e0242491d42b17ee50ac49194a31c5605bca2e8e771c5138ae1fa8e2b012150ae1fa942b0122248ca51865b036a1cfc425875f0282032ca3b8e28a8570fd409e809129461cf43a0884910721da43aa8e2b0a2e05bca13d45d2856517a715c74110721d5439e88490ed2248c32d81b5021205c49708e5d1c564b6e0ba92db27b138ae49183f5036a028c04f809b1c6613c471783cb29120bb47154923a946) (q (ReplayFast.packedGroup 6 0x36dc36a84e91d8606f40f88657052a0ac41568c0d04b2094415f860724350a5632b8295051e51742c68589243507c603480910e8220e43bf873d10921e646db86d5043e4a2c15f81df03b605fc9cf81a31cfa16342c4825103e2486a274c0690e7a212439882e927ea0764a278dfa85d302d491686410f5a0ba49998ee92826024439e87410e8a212441c88090fbe1f3441484e90e163ae4a158da98cba195432244e98c82504c91687ad05d24ccc77480910e8220e43e6873d10921f7c2748cf10dda1ba4606943f0cab01ac1bf84ef0c761952277c37f00d652aa274c4e909de0a6414880910e7a21243b48cf102125124048873d10921f7c3a088390f9a01ac1bf8da90b16161c26d8655886210b428c83cd069a0b741e444db8d121b54374863b0caa32f490d869f0d4636c46d08d3325c2136c3674da986fe024439e88490ed21d0441c87cd0e8a202441486d525be52941a982bd0a3205e46d45333852e02d40e5941301221cf43a0884910721f7c3e69333296e3034678806b28261ba43758673181e18ec32e8ebd06fe52aea61835305ba1464a5583c8a96f504c0488743104e1ed437486eb1d8e19cc1568c0f042a2832999d41301221d1440488290e86209c3da804d296e0ac4156824f057a4ccc37586470ca608bc05f8203045552dea0980910e86209c3da804d19e23bec15882ad049e0af496f93338afa06ca96fc0910e8220e43e6873d10921f7c03594c3297a0b7432983cb0c93026411742e9816a48b432093330d121eb467886910b6a504ca5b92df28263ba40488745101220a43a088390efe1f3439e88490fbe13a427786d529ae163c99094bd181219240de861705320a446d782e8a9af3a34401c8031d154b7e76d8e9125be3af2a5bc641282648b49998ee901221cf442487df0d121eb467886910b6a1bb437494d71812303431d94b7287f39842a6943ea9af024427484ef05320a44a6b94cca9bf3b6c15b94dd859a3b2aa6bc73d10921da408494d728935124a6dc53f1cc153360848e8d299a0adaa6bc745101220a43a088390efe1f3408486d5030a163ca5281a91b62535612782baa8933b6c15b82bd02f23982999c6410f5a48b414b9449016a504c048873d0e86212441387df0f6a4ccc15854d185da02fc1f753338d1233c434885b51812504ca6893331d215346606863b296f163c1bf94351cad512605a8e9b0d1233c434885b5282602443a188270f6a5122a57d4b70795512660482b126670684506522d821248b499993e51d420aec15b824f04de0af471194491cb14cce9998641245a3ba43d680b5295d53361668e8aa95f01ac0ee802107920f340ec81df0d1233c434885b52826024439e88490e625364a6883df27ea52ba774d29b1dd14cce91687ad19e21904a098ea1016a4ccc3aa81090576093c57b8e23271a3a7aa57c6ed0dd21baca6a83eea8b73a6c77d8ec71de206f4016837900b148b63d68641016a48b49f28e2b00d613a427784f11b5a0264a574dada7ca0dfca0980910e86209c3da873d10921f7c75986e90dd636b4157867328b63a72157c2ad057a2f0437486eb045e19bc2f582ae9b5b4f941bf941301221d1440488290e86209c3da874110721f3439e88490fbe3acc6d686d50dd21bac14a828f294a15f42c3858b0d0e20d44178825055e19cc74e865d1b3e10b430d8612855f013403581b3035e093c01082af07920af41e6822f0ca610b2a52c649294a191a916c6410f5a33c4035941301221cf44248731245a53340ec81dd0042535c1e454d9804e01caa6bc3cd03be024439e88490e621a2434885b50dd21bac03a94d127ea5356042867329a727544e9863b139d53466f68df71bd6533e1bf858f03724cb2a66c641282602443a2880910521d0441c87cd0d121eb467886910b6a13a427786d51c5636b4741858f1b2e30243238295051e529630b82e986fe530c1a982e9294948b603581091d6607640ee81df00420f2474083cd245a00ac0398dfea8bb02443a2880910521d0441c877f273e069c323818704b2195c90d540f9e061a44344940ea5bf06f496f540f8b6a4d4460447ad89e202d43208f0309d213bca0981090f5a4ac475580910e7e1d043a1884b1072209c3c487550efe1ed4a0794cb1dc20aec127945ca9970a5ca08545b8cba303aa08c6ed0dd21534a1f8e62a81f0424749940f1dc20aec15b824f25dd503e74981851b6a1b5414b81d103ae0ab4158861d054a1824a0752b180d24b940ee8e93003200840bf8e7b012206e4015873d273e21242be945b26a11eb627880b50c82504c08480a10132104c19f92b11d5602443a087431072209c3bf87b50f5a50ac15d82b7049e4bbc74982651da14bbe94881bd1da20b3475f47ad89e23c0c37486eb052e0ab415882bd049e4bbca0887ad0cdd5046607865d045e3afa977c4f12822398a958c09d0c8213c4a0992e51d2639ec04881b900564ac2320c64125de01ac678840b078e0f2c77b83cd05ba0bb47778379292953069b3878aa92b0fd405a864d0ca2194c2be842d0d1a530a977c6411dfe0fcc97794c11d5e19442be86411dfe0fcc05a949529923bdca25859d1d2e3c240c281c1273d53261f982e729855316328857d07e602d4048873f0e82212c41c875f0f121f343bf947329863bdca25859d1d2e531478454c386fe) (ReplayFast.packedGroup 6 0x1cd4399883910961f343f09432888702d422154f184ae53a63058b26a96f01340524db79d664fd46ff4c0f8d221a24a74444383e204246db8297181e0ecc204853129e253cc22194e31b671ba437583f929d64a02221c06b03e210241e582ed19e23bac6d981090a6214dc16e83c7079a0ecc28b86d51d2252dc31c86411d7a06f40c2802d0712016439287270e52212442588390ef61e1c3e287e3034a075c0e88311062610cc2ab861d03c613fc2dc8442a96f0ecca5b54f387ea53c60f88109181e1024298853700d60f2c17682dd078e0f3467880910e7a1d0442488390fbe1f34a198eeb29df0e2421554e380d60f2c176801b078e1bac05280bf2469303e6db829703e2042460783f107ea538c779931329de512c1fc8f02a9df38bc15386950d123a4c13d94ed84ae2caaa71c3f3181d52861618baaa90b016ca34d36b02f5303e6db81f1021202443a088390eaa303ca3494271de64c4c20694851c5d51a660780910e8220e43aa873d10921f7c0f88109286e14d423b949b2726538ca3485891de64c4c7175393821214c429b86511df2167c9c9549b821250dc29a84772906526a77cd44b0c9a194c333843107263be2a34c1f11b6e02443a088390eaa1cfc4258789052e538c0c281d7076a51a2a4dcefb262638daa34c0910e7a21243ef8109286e14c429b8535246e10ac32983910c9a3c1c2488efaa86f10342088efa981f36dc048874110721f3439f884b052e07c40848c0f0a6a11dc1bf834d0ebe002409f4c0f9b6e024439f884b0f1251a4a13949b009a18e43a088390f9a0a5c1bf943703a2077ca508c0f1d7d52861bf8099009a02443a188270f6a1d0441c87cd0e7a212439294a32942530aa73c5370861526ea348639067e36dc048873f10961e243af8297281e0a5c3058258a8d307c437486eb28d2539ca4d8f03082253ae32686510b3e19daa73d4691b6e0a5ca738e931d7e06f4506546981221cf442487df03e20424a75949b1e06104432685310ca614dca34549b809a36dc048874110721f3439f884b0f121d7c39e88490fbe0a5c0f8810928e60dfca649433069a15f41e683b507a611dca4d88a703aa14d40ef80990822022c6ff54eb867e07c4348868929ce3c0c20894e98c9a194433385b0a9cf36dc048874110721f3439f884b0f121d7c39e88490fbe0a5c0f8947302120dfca19834d076a11dc0eb8535030a104474d543386fe0d34a14842a9b6f07c4a1983b31b6e48aca5f83f5296f0fe4940522b87660fd49764db7881201ac1e5802103ba042420485310a6e01ac1e582ed05ba0f1c1e683b325da3a8c6db8379245550cea5b83f9296e07c408480910e7a1d043a188491072209c3ef87cd0eaa1ed4a1993e51d5650c47529313081a52147115431a7ca0b9c6db94311d3a19741bf94b1886250a41a64db7821236daa18c2e7009a02641bf94c9069a15f423b852b0a6e06cc218824f286150cea5b81f129620d44a7381f101221d0441c87552866538e0848e91262610347109485a90a14d2a19c09100d2042437686e903b207740ef817f29c61cf442487751d7a39e40de9432a9cf02443a088390efe1cf44248725067e535c74993511d7e06f40d2800300a9535e0488deb29ae3a126dbc53508ee36daa6bc0690e7a21243ba81d903ba077c0bf8e6d0056070c0cc4deb81221d0441c87cd29ad0d46034809103e204249fa81d903ba077c0bf83511bd6539637686e929c71034a70c5350b1a14c26f5c73d10921cc473c8df7005601ba1a8c0910e7a21243988deb00560d44a0fc58f03724e7a6f5c73d10921cc4a0f8deaa96302443a088390f9a04247558e8329ae3a94989840d2962388aa6bc58f299152de0f8922d1e060fcca1f8090a96314d4065825708ee4d82a55c37f00b200ac740543f8e7a21243928eb300d24b9474d94531d0148b608484110a6214dca1f93e5289619343288ea5289e194c2cf922d1d621f241c194a590921f7c218543f821210443d6943f29334ccca275479837a517612b92a4a89f0fd41f98ef2a87f04243d6841101221d0441c87cd0efe48b4a1f9449a81a4b7aa1fc41126671ba4375864d0ca2167433b52df9d223a9475e806903ba06f40bf81a4a45b0424208853508ee52341738db786fe0d323d6c4110c8314d429886ed0d221a24374864d0ca2199c2d8858d892215422c4c0cb05d3095c9b041f18c820ba40f88cf11dee162405a86571dca3c2c2c68403030a13a42c787ad273d195e05a82971e16195c7618c0f8dd21bac32e8673181d195e67886571e163bdc20180910e7a2124392874110721f346db804d0e86209c3da87df245a530c2be94b1036548b603582dd079602641574db79e163bdc2018e970b1e3016a51834e8b1319041748f0b03e233c477b84031d5e02d42c447ad837a3b0a32bccf106fe3bda2c4ccf11dee01ac1bf942283e30ba40f880b11ccd0afe2c78c0483e319041748f0b1dfe0ffc0f88ee5057e3abc30585890b1b3a5ca3c870a8b130ba42748ec3037a2a02274c10929320ada15fc10900d24b9474b81dd057605fc1278e7d03720a5694b81a283e319041748f0b03e24f94a138eae84b3075c128c007027d07c632082e91e160ffc048873f10961e2474b81f11d5e182c14b818503ad07c61748e970c823c2c1ff80910e86209c3da84ed09e6))) (q (ReplayFast.packedGroup 6 0x76498ec225014939fe005939f1cf307040dc8e7e8d5b0f0409e809d07e21ab476d8cf1081e3b8477480910e7a1cfc424884b0e621f5c6b080051cf24c747504e79a7ea07646fa81df07a601ca6b0d48f07763a841e993f51be92f8e002941b00b11ab61f883c1027a539c048873f0e86212c41387d7100e39e46788be30d5a3584a4494f78dda1baca798521083e0eec66f92ed27ea0faaa79ceff1d5e0eec9fa83d31bf535861e0813d29ce0fc404894f31cf2042439f884b0ebe1d0c413880717c61ab41c883730e8a202441480a10dda1ba416e8d6108ee0db42be8647084a53d62a68d5e9ac30fc42c485251c663c1424c844297c70fc452fce970a4214fc72b46ad8e7a21243ef83f1027a1ba437594a317c653cc6b48ca706be359435685570b0618ec6b5842d0cde17c42fa861b14be35846b681b9243153ce39f884b0ebe04f4a1f94eb852e050a5f1ccf10e86209c403873f10961f5c09e94eb287e0a5c5db835d17c553ae1f8809d027a1494a118eff291e3abaa51c73d10921c94a514e79827a3a4473c81b914bd539e1f8809d0816103c7798e9101221cf439f884910961cc43af87890fae3bac1dd800528e64c3675293f503b237dc0ef80729dd7026404e83cd079e0f4c7758df727ea010c752930d01154c660028059037239e21e0c13d0d221a2419f83c1181e16d498c8e8d283e3ba298cc3c107ea4c6404854af80d652baa6ed48f07a64d2e74193f51bd94c661fa837f067e303c3a088390f9a1cfc42587d70e7a21243ef8725027a4c64a6e806b078e0f2c1e682dd085a4d2ca6154dd86fe0fd419f813d2946530c9a8858f077e3a5c72b863b28694c6637486ed0a9a04f47858e6b287e14fc98c530b867e0d341a982dd05ce301c9a88f0287830cfc09e86910d120f04746930b1dd252ce2da941f8b1e3592985c3f508163b843e894c90afa161432586671dcd381e6fa93f51d410f061bf83f52616024439e873f1092212c392875f29ba11dca0f80a1027a042434a868907820464139811d00ae00ac703541f81221d0c4138807013a04f4a5981b5284607742428e1f02fe507c71054dd8e8220e43e6873d10921c941bf83f509b5533639f8741109620e43af87cd03e20d32985c3f50122102c1bf83f5067e04f408480510e7e1d0442588390ebe1f340f8834d298611dc2be864b0cce162c22183af194d162e2c585851d2e1214710458b9e12121471a444381421a5434483c10232049413943c1818a05020f8c13d00120b9c0a28297291904f605a8443027a07c408485350a620f042c594dd1dd20fe423b86ed0dd2533415d824f04de1544248930b1c595336221813d0782162ca6e8ee907f25332a6ec1090dd21baca25864d0ca23b6c2cf82b729ba19da2c5c3c103e2042409e85310a6a110c37686e90b163ba41fc94cd29ae1634a6fc6e90dd619cc7488ebd037a197454254d78a6214d437686950d121ba415b82bb0aa20b3424a8276a99b0f040f88109027a14d423b844328a33b6c9898e2901964cbe04893010219162e0f88443027a161c1e0925b1db6162c67883f31dc1496e08486e90dd60adc15d864d0ca20af412786530cee15f42db859d28e23a440de925a8b170f040f88109027a14d42218e8d1db63ae40de84911dc60e44a2845878212190226dc057000a0d32254c6e90dd653aa1e0c58703e2042409e85310a6e14d423b844307ea0dfc1e0868d1dd21c2c75c865d09510f061bf83f50b0e07c4084813d0a6214dc29a84770886162c774809109b60f022c5c37f0d19161e2c5810903e204f429894e30a6a11dc22183f50b0e3b8415d824f04de4c2c7174587827a07c4084853508ee0dfc1fa85868d1b0fd432686510ca615f43464c0780d60f2a2c5c13d03e2042429a84770a6214dc221833f181e3ba41bf858b0782100c048468d86a61a3421843c188060cfc39e8741109220e43ef87cd08560d341a983cd05ba0f049a8458b86fe110c19f813d181e3ba420181f1021214d423b858785ce1f441a6413d888607c437486eb081a1044774813d1db6161c75e86730e16197474881bd1509161e084844303e2103409e94de86a306f453d413d888607c42088ee908121ba43758351027a19cc2c3870b1dc23ae4305865d1b3d161e0f884110dd21bac09e867308863ba41a88409081a0fc434886890b6a161c26d80908b0f3afc7499351037a301a26dc74110721f3439e88490fbe0dfc17394c9069a163c23b8e850a561974a73413d888607c4204932f027a3b849708ed0827b04f422181f108223ba4a3a8350827b4cbc0f884090886042409e84db1dc20aec15b824f04de0af473193cf1c5d136e1f8844303e21044774835101221d0441c87cd0e7a21243ef829105324cbc1bf84f309da0b9ca64834d0b0e162c23b852b0a6e136c218532f888607c42088ee906a210241f8810901221d0441c87cd0efe53340c2858f299206a4a6a8ee086a307c4208844306a24cbc9f2870b1d414cbe0f8841106a20dfc2218ee9081210341f8809d0e6607640ef9309a9ae3afc74981bd26d11cce0288e9d1d0606f42c7932e86a3110c1a893e526123a821a8c44303e20fc408494f30e660d449fa8ea1056e0b3474f4351888607c42088ee907e20d446f754f3888607c42088ee908120fc41a88eaa8e67009c17383d300e2) (q (ReplayFast.packedGroup 6 0x2c048873d03e221242be87df0c96194c21684e9079a3a347708eb907a60f3c0de928b1bea4d0476c400b8212002c1e08ef587e20fd41fc83f31bfa4a04298944b29c63bca73bc0910d5a1cfa32bc53f11c10f061e0800b02124b821e0c3c10016042432b80910e7a1d0442488390fbe1d5473b8ef51e0a3b94a728eda9e0b4f9409e81091df214d4298949b29c63c1414b8bf30c1653947794f0588ee3a9424f94831c453be677b8eaf1e1633c414b93f11dfd3bd6a2593931ded39de005865701221cf442487df27ca04f473b8f05261939de1e0800b2896536c77c46578782002c9f2813d02120dfca18941901221cfc42587d70cae3a847748ee5263214c4a718ee08caf1d0441c87cd0e7e212c3eb875f00164f9409e81090cae14d4298847729c60d3477a80091ced195e09e8f0b1d5e195c98c8efea8330dfc19f800b27ca1934333943f28323b92a1fc37f021214d429884770a6e1a32a0cc13d00a23abca62829728323bfaa18c3c100164f94026813d2862024439f884b0fae3c147508ee926323b8403594b49e0b1d0c413880700164f9409e8f04a86304f4a1894331cbd23161e988c4a867145c5f1543180160f04328857d0c9a199c32993e506fe0cfc09e805128fa3964048829703e2506644f8bb7078e0f2c18b83ac8783002c08483c125c30aec970824f04de02443a088390eaa4f64713532d881e3b2a98cc2e7291d4c2e1a6800905ce04447174d61890a043269dc6930d120cfc25586e90dda153472c8e230a7e121469d43c19ac2002c9f283c1027a4c2c986cea11db63ba46789442a617002c9f280910e86209c4038d61027a4ac4a4492ff9d5e103475252b1a7ca3c165fb85211b5b0a5c29f8e589ac30f0409e80911b5a1cfc42587d71e0a3b9477484091dc20b9c6b04f0580160f040488743104e1ed43a088390f9a1cfc42587890ebe36b404c804d027a3c1414b81450012001ca6181d10afa077ca4f4f05a7ca3abc2048ef58e86209c3da874110721f3439e88490fbe4f94a1f94311d5536b61bf83c1001604f408480910e8220e43e68dad1e0a3bd47644f058a2e0cfc3448693095634fc7144dad81221cfc425875f0e7a2124392833f0a2e104c1bf8099027a53cc3a18827100e0ecc005813d0a4a148423f85391b593bd60268269035a06cc00e857d023211dc1a943c180164f9409e840f07823bae76d94891d492f8e37686e90b1b14fca7a43c18782002c9f28e9f1d9213a609e94888783102c20880910782002c1bf804d03e215f40d982691cbe399c70e848529990f06048800b06fe013439e8741109220e43ef875503e215f432581b30ca6093c134943527b238ca0f8c74110721f3439f884b0ebe5324a6181f11dc1002e08483c100160fc41fa94d71bf9002e00583c10212535c274400b80160f0408482b7059a13a4a728eca89d3163408482b7057a5064274458d82120adc1668e5c8017002c1e0929b02120adc166858d1d15297e29f8d5e8b1b04241e082bb049e0adc166858f0b0e06e47394587a5fe0242005c3c1081e042415b82cd1d960f0408482b7059a3a2c20883c102120adc1668ed507820dfc08482bb049e024439e8741109220e43ef87cd0efe161ca61800b0351161e31c857d0b0a192ca3f8e6887830f042c683f107ea0fe41f98587250116362c68e8d078204f40848a5f0a6a161c23b8ee928a21a44344833f2965297e09e840d0822102476d8ee91dc2163c17394c91ac21f2c356c84b0fad16361e081090b1a0fc41fa83f907e61904940458d8782042437686e90d5a14d4298858d021214d423b864101221d0441c87cd14be1cfc42587d70e7a21243ef87250a6214dc7488efb0b1238b424a8ef5072210ac1e68be31de639fe03583c697c704f498c83d3291e37dc9fa8ea494bf0dfc98546ad878204f420684110812024439e873f0e82212442588390fbe1f5c3e686ad1d223a4c74d82e729ba50ca356c0910e7e212c3eb87890e7a21243988409081a027409e86ad06fe50dc7798eeb077a0eec305800526191ab6048873f10961f5c3c4873d10921c94208840d081204f43568ef31dd64c641dd46ad81221cfc425875f0e7a2124392813d29e602443a088390f9a50fc2c7932d299206e473d43c1827a0f043568dfd14be3a3476d804f19e23b8473f8ee901221cf439f87411092212c41c87250fae1d546b082dd00122f8c1b9839106d23b8c23b8499021a38a273fc64d0ca2199c2be8ee71cf30e4c73c4dfd87ee0fcc3ec4a5f8d5a0f0409e81091bfa02443a18827100e39fc52f8cf1012204f495883911e0a52243a18827100e1cfc42587d7027a53da782c373009e02443a18827100e04f416e800b06d60da42be8477273e16240dc85251ce63c140928e32a5631cfc425875f0e7a2124392813d29464ac4a79c29728db51b40a252b199e2013c3a18827100e1cfc42587d7027a0424a1f94f30a42329c29d94f92562506c1dd84231ad553e69768ead07760e541e78ea29cff1a443448efb0b6a35945fb8d6911c618ec14b8d6b28363a926fec13d0212303c3268651009e33c4333857d283639fc6fe94891d0537f609e810901221cfc42587d71cf20e4c7808eb107760f4c14b8dfd113e02fc0524e799cf2539e048873d10921c9402c8003273d39fe0028e7f1d320e4c6aa541b80d2) (ReplayFast.packedGroup 6 0x3abc7388f0587723be61bf84851dd7015c1a68ec5a59e1c9275dc00b021239147508067262d3ad605a81091d6a303c328864d009e0cfc2be859d28364bb47418eb107e639e275ac0b5013a102c2078e711ac60fc46514e718016042472493171d49358e00581091c964c5c7554ca380164e1c1da837f15ee02442be873d0c96212432992cc95ef1f44a64400b816a002a52dce8d1dd21a4434485b51db6163c6b1492387f24a6a401c2c3174513a63838c5c87830b0c62e43bda6223b1a0f8c3f1297e526209ed36d1d35002e005813d02121a5434481f107e20fd41fc83f31bfa4a046d9925b261e0f0467893131dc23a4c1de922c87830fe41fa83f3250204f47488edb1de606f4a5f892324550ef613d8e2f04330a5c12b8b1e83e3002c09e86e90dd613a433982190e164a6c0f8865d14b606f440141f183e2002c27482190e164a6ca6f86e90dd619cc742809102121cfc3a0884b10721f5c3bf83bd1d3a01a40ee82bb1ce205fc12781b903450ef66788ebf027a182ca4783bd14b2359c17081c108423aec76283971945086600586e90dd613a4339813d15ee0efc274821927ca04f40f8800b0dd21bac3398af70782024439f884b0fae1e243af873d10921c9409d8eb4843313a457b800b0dd21bac339813d1e0a13a457b800b0dd21bac339813d077e13a4048873d10921c9409e81f100161ba4375867315ee3bac02782191d3606f477c805906e60e441c48f071de20bac1b484770932162471b4ef981221cfc425875f027a00040a0421995ee002c37486eb09d219cc0f8813d04324f9477c83c19dd23b6c750865d19e20f0277cc0910e86209c40393e500161ba437584e90ce607c409e92e1081a4ac477c4eb5a5023acc9fb947325be3ad2970cefb1d4a197414b8bf4843304f40f884e900161ba4375867315ee3bac678809d04323ba47468ee10cba06f46b3928b0c16077c0ec8ea0843304f4274800b0dd21bac339809d25c207740ec817f03be08641df8e9a843302443a088390efe04f40de928d0432068a970c0910e7e212c3eb87890ebe1cf4424872500161ba437584e90ce607c409e813b077e4a0475993f728e64b8496fcbf508420eea775c3bf1df52bde00586e90dd613a4339813d1d8e2bdc005806925ca3a1409e81dd1ce205fc0dc939f1ad218ec6b544e983e2002c0848eeb057613a42548265265913a600584e924b6042415d824f081e3a440de937b01224ddc7524eeb83e2002c09e92df27ca12a42078eeaa5bf07c497792df00164c249998edaa61304f4a44800b03e24bbc048874110721dfc96f933328914b7e005813d013a103c7488edb037a024439e8741109220e43cc877f25be15f432586532516087c0ef870703b2093c9488ea4a5bf3a4499092dea5df002c274cebd081e4cca0f8c00b027a1a4434486e90dd60cfc0f8867309d21c2c94d85b5077e507c74244e983e24bbc9f2813d001613a2977c00b03e204f404886e90dd619cc1bf873d10921c9498483bf25de3a6a984c33f0d121a442da8e85283e3b1a0f8c1f106fe002c09e86e90dd6193432886770bd6329a977c1bd00b54b8609e946c87833b843058d6683e304f400583c127ca07c438584e98dd21bac3398af706fe024439e873f1092212c392875f0f1213a475a82971e0b0efc7744eb5827a05145fa8001000e016410681d095ef4f9c5fb44e98dd21bac3398e9d1d660efe32e8d6a83e3102c20883c127ca0dfc08481f1056e0aec15e824f04ca09bc274837f001602443a088390f9a1d5498587331daa0efca4b47339d86121471244e9867e3abc7558e2305ce2bdc242875b0fa60d320f8c40b08220dfc005813d0dd21bac75a80910e7a1cfc0f88849109615f43ef875f0c96194c33b8431085a13a4a758ee489d30dfc09e853b09d23b8c77083cf0e663b6275ac40b08220f049f2837f001604f437486eb1d423abc75582e701221cfc0f894cd109615f423c87d70c963ab41dd8677079e3a8c399c3a1194d0f0600583c102120244399874110721dfc75a82bb2536093c9bc88029d6b0f04399837f0396002c09e8eb51e0a52247464f0581221cfc425875f0e7a2124392813d027606f4a7380590b1e000477493f702893ad6a448eb88e671bac005809d06fe0f0439981d903ba08140ef802101221cf442487250fbe3ad478293091d3606f4a554f0586fe0cfc1e483cd07be10b432e945a8e670cfc3998eb29d6b3a1473894cf1d8d0f06208800b02120f0415d824f1d6a3a5c76181bd01224ddc7824eb5a5c204241e082bb049e0adc15e840b06fe002c048874110721f343bf8eb5077e4bbc74943bf81221d0441c87cd0e7e212c3eb813d05ce53241df857d261b4e140e68bf69d6b3afc173834d1d6a12149c68e24a5c30f040058f05813a0dfc08482b7057a3c140ec81df081602443a088390f9a1dfc9709385251a15f40de94c91d254b8608482bb049e02747428e7103724c52782ce9d1d0606f404894e729761cf21e0c411013a0dfc005813d07823a5c7618ee5037a508c7578923852e281a1e0c40b06fe002c1e08f051d1a3ae473a81bd0056248a782c63906fe002c09e86d50dd21baca46809105ce1cfc0f894cd109615f424184790fae192c1df83bb0cee155c30d85b70c22207c653885b0bea20ec35f8d6c8783102c04c809d06fe))))) (q (q (q (ReplayFast.packedGroup 6 0xd3429d84851c9a386c0928e42851b002c9c3810907720a347228ee900ce05449ca801f078e182c7708cf107963b6c1f880b5250d0f1e75d828d8772042437686eb051a328c9f28c050c8e01ac1e383cb29a252da651c28d001604246518eb500d633c41e58e49003e054275acca307720a340848c051d691e0608485351c6e38647598e9b1df6095c01481850922190478387510eae212441387490f0203a40d4929108b215f40e08ef106d60e5c7864ef980ce04240a880c5251e002c9c383ff0c163a0c711825702161d5c4138743287934fe033810902a203149478f0b0c82504c3ab88270e8634fc0484eb580164e1c0848e491ca638f47258647009e0ffc9fa941b1c76379c0c081b901524e7c738c63b150937ae26784a699470ee4146800b0212328c1d9806b0796007c16e82ed24f2391c729934d06f2100ca20834e836b019c0848151018a4a3c71b81b51d36095c9b08d3f816239aa651c3b9051a042460280b5067e4cd40058e531c7a37ac7254c058dda328a323c00b2925180671193cf1cb10abe3448691067e16d424182ae851b0fc4050809d0772042405a828d1a7e3014300928f02a2007406280d3035e191c6788e2d1b4f02446aac1ad0e82093c9b246478afa4f9400580b507e24e1c20985a306be3554048873d0e8a212440487251052369c3058f010cb2191a6d3c0b51c323c3401494469aab1ba4375866f1d663ac432c83931981301614683b9180934fe04e800b270e0424a1b94e5081239c43058ef2980b02d41f8809d021218049478151003a03140ee865519e23a4471682570e2119561f8800b270e1824048874110721d54320860b1d26162c71746419c6e162c74d460987e23a0c711825701224c049b94601816a0fc404e800b270e39247298cf124f6392c9fa81d91c76379c0ef809100560f4c9a1807285d30dfc05a83f115ee384c0148d54851b0ee4146813d014202740848151003a06bc2be837f016a0fc4048873d0e82212441c87250f9a301209ec09d0212054400e81dd018a4a3c34a868904f60ba4204813c8a73182c711413d816a0fc400593870a72120c048874110721d5409e858f1c6e162e12b810a8a730cfc34486910b6a02d41f88af71d2613be1498e2e85d34a3c34a868904f60cfc34885b5013a04240a880c5003e0dfc05a83f100164e1c20983c9079a13bc17480910e7a21243ef842d085614fc6b2863b1cd513be19f86890d2216d47858e971c66163c14942e986fe02d4005938701221cf43a0884910721f7c3e6842b0caa146471b82e91d35120e759858f1d050abe7418e230527095c5c8428d86fe02d41f8809900164e1c36a8da71ca613bc9f28e3f24f6182430084091c9e024439e87410e86212441c88270fbe1f343da88070caa0abc2908525051a0a4c29c847f890611fc90d44ef8016394c1bf833f016a0fc49c386910d1216d471e858f0b1649ec20484ef1ac9162e00593f51c76379c0dc933689df002c7298e3d0b1e0cfc05a83f10826393c048873d0e82212441c87df0f9a13ba1dcc00b02121bb405a83b91c8a019c95b8151002e034c320800b275a39149ca83f1081610442078ee11dca3b6c1738ef88773162c1dc800b021239e469f8f05181e3ad4a728dfc9e0b19340058109009a512ca5b871b1c9208940a64eb58b16193433386510afa0ee405a800b02121a543448c0f009e506c38d84e904f64a3c71e8e510382508269fc64d016a0cfc1fa837f181e50fc69f4e798dda1bac033806500d6379c1f588c51c9534fe005804d0ca602d408494b70e3608940a68e4f28fa38e22c5c58b0016103c1f880a1013a02d40848e49251e05440488e2d018a1d0441c8755021648b412b8e908b17002c208840f08160ee434486930b16392c77f928f1c5e12ac69f458b8b160fc4050809d016a042473c8151003a06bc2be8af69cf30dfc00583f1016a2bdc048857d0e7a192c42486670e4a39449e08e3b038e01622c5c00b0822102c1f8809d016a042475a841107e239e494782e706fe02d457b80910afa1d0432588390cce1f342c5834c9cf3002c1f880b51c7a2bdc2be85850c96358e3338e50877302d400581090dda0ee47228067256e054400b80d30c82002c9d68e45272a4e1c1f8840b0822103c7708ee51e0a3b6a651c067256e054400b80d30c8348ac05243b9816a0ee400581090dda328c320944b1c92019c95b8151296e034c9154641816a0ee46078cf11946193433386510afa04243208dfd01221cf442487df1ac63a4c73c8f009ac7199c32980b50c72002c9c383b5246e10b41c98f090a7e39a2651c0b50772193432986510afa002c1fa837f287e0244651873d0e82212441c87df0f9a52f42168e4f1dfe0f3403383c687731044207840b07e2028404e80910e8220e43aa83b91ac648b600581091c924a3c0a88e2d003a0314a43810a9ac7002c0848ca31c963bfc94781511c5e03146b043b99ac60fc4048873f10961c24207840b013a3bd40059387021239247488ef302a206141dc80c501a600340148e109deb002c208840b07e202740848ca31d6b392c77f8e93251e054471780c51417095c5054d638016042437680b51d6a4f9471f8ef500ce4adc0a880d31ac652dc915c0bf02c5358e0058e3f251e388c033810902a2034c7058029270e102c208840f1ac6) (ReplayFast.packedGroup 6 0x195416d826f80ce04240a880c5003a04f415d826f009a301404c83f1258202446aa8e1c8cab04f414681090c030aec132800b1c850a3609e86950d120a34300928f15ee191e9ea9397059a09da300c0b1001638e2146c109051a019c0a8801d03ba191c09e89230c8e0fc4146806702120544062813d251e069c328864d056e0aec15e824f0c02496c1fd92a91c5d191e146860980ce04240a880c5251e04f415b82bb057a093c048873d0e82212441c87690eaa05d40858e1c851b069c0058e411c9638f41f98608834f04f400581090d2a1a2415b82bb059a4eac13b413d80160424146813d1c8a3ae4033815115ee007c0d38ee119e20f2c1e48edb07e2102c1e687151dd1069e005813d275a3914033810902a2031400b801d051a2bdc9c381a71d1a4f94750860b1dd20f1c6d34641882212a21e3c3f107f6512c76d41a7851a04f475c800b275a3914033810902a2034c7078af726a61c9442487510e7a0314048810d07e20ff423b85351dc904f614681a7027a4f941748cf100d60ecc00581090d121ba43758693078e4a049878e4901664a3c0a8801f07960f241f88409079a024433987d909561cf432e83bf1092355c3ef8519085d0f1e678806b02121a243498641078e4adc0a88af7003e034c1e583c907e210241e684ab0c8e195438ac0910e7a21243ef837f0cba10b232ac6551c31191e00593871d8638943998e0d1d3a50bc014837f039a4f7457a80851be10f1e00581091c82386c72980b30806024439e87410e8a212441c88090fbe1f3441483c7180e0b741768e4706f20d3423b84850a6a393a320c00b251e390472980b30806024439e87410e8a212441c88090e4a1f7c3e68829078e301c17692f6878f002c72984031c8202cc37486eb081219cc7278da9077d0ba620584a8827b0a340d38cf10766002c09e930f1c923a44059928f1c0104f614681a7036a01ac08482e902a2007c09e83ca877312145ba42e9836a0ecc0058e531c8238f49a68403016606f4a10800b1ca6100c1d9934d077238f20daccf1001604242058c07003e0bb493c8e471c82392471e802d06f202cc0de80590e4a212439e93e8834f0ba40d393e50c8e019c0848151018a00741468af7251e06d41e38e2f0c8202441f88db28c8301346aa43c785d2069c9f2864700ce04240a880d3018a007c00e828d15ee4a3c0059387055e06d4955800b270e4f941a8804d0e8220e43aa83c70c16521c9b943c78e8220e43aa873d10921c940268e191df600a402a8057021a07241b984771e1a168c1b641a7851a0ba40da871515ee4a3c0d38deb261d069e174828d036a1c54033928f15ee04240a8801d018a0f1c3c083f32732019c0848151018a2bdc94780910e7a1d0442488390e4a1d543208a23034e51149c58054834f02443a088390efe1cf4424879903be002c9c381bd043618ec9cf81a70302328e12b8e1e944738942c58e848f03019c084815101a6031400f8017251e3be43c08d3e8e2b002c7298e411c9638f41ff80b30c13024439e88490e4a02cc00594531c7506d6174828d00164e1c0da93e515ee0abc323806702120544069833f266a1824709865580524a1a304c0910e7a21243b4872500164e1c033810902a2034c304860b1cd614e6161817486a314e471b42af9d7e3a743058ec6836b0a34174835100ce04240a880c5003a1a249478af7067e1a4c1e3870705d20a341a88067251e2bdc0848151003a03141e3833f266a02443a088390eaa328c174828d06a24a3c033810902a2031434a868904f62bdc19f9335055e19549cc81df037a0cfc34486910b6a06d4946858f18120aa42c34655a81638943999360855f0d44033928f15ee04240a8801d018a0f1c19f933514460abc69f8ebf030a4d4495a43c783ba19521a8c33f0d121a442da800b1ca638f42c7800b06a239021dcc06903ba05fc0d2837f0e290ba614682e909520ee4174828d078e4a3c57b86e90dd6194432686770b6e1674a388e911c0351e471643c780164ccc72443b985d20a3425482e907724a3c14686950d1209ec1e34deb9d2651e47174af7816202cc72d4a2385ce0fec033810902a2031494780910e7a1cfc3a08849109620e439287090eaa1dfc5118af7194738849af810c95ef019c084815101a603149478185001a00a47068e01037a095c9484a2380ce04240a880d31d3a382c9a98e82878f019c0848151002e4a3c19f86890d261944052857d014e0f1c383c5351bd614c21e3c33f0d121a4c25583c71d7e3a4c7178eff037a121412b89ec878f0fec57b43b985d20a340058e4b09520a340058e41001638f40de82e7067e002c9c386910d12194432685b10bd60dfca4a83b514450ba61468109013a02841f8840f016a0ee49478151003a031406982e91d7a38b470880910e7a1d0442488390e4a1d549a9810b290e3a42174c09d02120ee40a8801d01a602841e381af0afa0ba2304c0b51c1600a4a5443c7813a042414683b902a2034c05a83f101221cf44248725078e3afc74993531c250f1e17383f1051a002c20880b5013a04241dc8151003a077494780c501a61824048874110721f3434a868904f64e1c1bf82e91dea0d342be8707261a1cca1dcc00b082202d420783f11c96393c7248af706fe0b9c048857d0e7a1d0432588491072194c3ef87cd0862)) (q (ReplayFast.packedGroup 6 0x2c3448693021237347708e071dca3b6c22183d309e238a4255889b890a334a44bc06903ba0064a0d864c8213044403481d903be07749fa8109289e195422188971d2638bc7798df91dfe095c0658485015e4d8244bc1090d121a5413d8c0f01321bac37693f507d601a40ee817f0032004c0ec81df03961a4438380cb112e13c427482230c96018c2d88b7b276e0e9412b81611d1e4d2c1ec8984912f3bdc73e8dfb112b0b9c01883d3015e01cc00694770e691c1e37586ed07d64bd46f283d319bd195600586091bb5110e00e80190d2a1a24349812104e6110c08c46098016370c6dc803107a606d605781a7a7de01ca088c6ed0dd2069c0da874f0c121c1c0888ee11dd2182c32a94e1067e50ac3ec4655881a1952088c6950d1209ec14b81111d2653b471741118d2a1a2413d833f0222224c12b94271c6d2246a4487ad89e24bd412b8e9682230a5c58f8b2709e20d4430580cb1e1650dc29a847702221d5441c8761027d1c1e30481b50e9e1a240d3800b0d261c1c6e68ee11dd2182c52d84f11dca3b2409684a727911c1e34481b50d2216d4304874f0d2a069c13d82970e0e3a4c7178f0326a2095c59247078c1206d43a786950d12069c13d87810f5a1a243498706857f095c7168e3706a20afa3d6c2970f5a2fcc58f860b11223a6a3d6c2970e161eb44488893a84e3a6a448c18504ae38b470e8e3706a2163c05c92d28f5b026405086890d2216d437686eb164e2c9430583b51d363bec58d858507d60f94786803b245d1c2e0058dc51b7a53c46f14609836a1d3c34a8689034e09ec7508e831c46095c10c833f29ca0ee2241c3e50732018a1dcce2b16f5086634886891d4a16d42418b90836b1a5434481a704f6002c37686eb036a4efc7228e4b1b7e38f470d80490182095c10c840f014a01943048e78843338f470d82570d121a4c0848e4909560ee472741b5834e06d4385804f067e103ca7286950d1209ec37686eb04320304052806507d61eb4770942b118a37d23d6c2971122227c453889b25ea0ed412b8e928e171a54344827b0d26303c08483f109561c2c7708e8d1db63b9471482e7090a13c45b68a4d03420d5414687d08e170424607829707e22fdc97a870b01963a4c7798eff0c02282a385c3f109e24bd474b8e670196095c05c871084331a54344827b001637146de8dcd0a5e08620dac6950d1209ec00586ed0dd6371c7508eab1d06388c02480c104ae06d420780a500ca225c44a860987d60ed444941b59c461a2434981091d4a12ac757848509e22db20d3c1a7036a1d3c385860926260cfc3d68ee128563ba430587d99dca397c37686e90a9a14fc6ae47ada6260cfc3a782970f5a509ca0887d88f5b4c4c19f92db2911182634486910b6a182437687ad1dc23a3476d8ee90b1e182c99d89ca8f5b0a5ca0786ed0dd21e042988535092a15423c0c29728ea1494785474fa9224efa385c1a7036a1824385871582423b42385c689036a1a440d386090caa4c4c2da870b1d1a3b6c774858f0c164cf44e5470b852e509c1f88e6b0172024439f884b0ebe04fc064811b1c31195632a8ee129963bfa32ac6e90dda153432a8ee5284e3c2a32ac4f12912397c774853f0c163572304c00b0d221a246e28dcd1bb6378c14b860b17e614bc98985b5057e37520dac04b00161bb437486eb0c124efc7258dbf1c72030405c81b5181e029498980651cf2153472783eb076a14fc4634609834e182460793130caa195e0058ddf02423b5232ac6e90dda4c4c2a6833f0096002c32a852f285613c406082971cc6228405246558dd21bb4989854d0096002c5fb82971b9a397c060853f11c20292304c1a7082206d414686010a4a02e473346018172398a292c2972901110e09184a0851b02e472f426f801602e46e042658d221a2475285b509064c8a0d3ceab04ca3acc1ff8e3f1cb2069c1378eb307fe1d0441c87cd051a4c4c29a8ea508ee0b9c2418354851b3acc1ff8eaf09e251920d3ce591d563acc1ff81a704df02e404841a79d660ffc0058dc70e8220e43e681a725fe0b9c241834f06f6048c75641a78e86209c403873f10961d7c72c83ff09e2149429084770a7a069a132c00b1b8e030471f8eab00961bb43748e59017206d43d680a50a9a3abc2788656836b103c20883f10132024439e88490fbe06d4132828d049e09bc9df8e451c9638e472784e90a7e0ed42178653045d0f2e2788ed484df0fc420780910e7e212c3c4875f0e7a21243ef8411013208bc11486530cce077c13782971cbe3b9476d8ee705d30df4a1a428d87e2103c048874110721dfc04c828d1c7a39240c281a90b0a358c117428d87e202443a088390efe1cfc42587890ebe103c2088099045e08a433381df04de0a5c7468edb1dce06142c281a884df07440038185028a3a4c2788e9684cb1ba4208800b05ae09bc005826500160a5c090852f17ed09be0908dbe84cb04846e641b58e86209c403873f10961d7c1f88eab1c7e3a947578e5909e214fc28f847708f2069e2218eac827b209c3a741098822303a005c13d04ca02d4005810905d21c2a084c0b5001609bc084813d016a1804005c26500d604240058151003e0f2c1f88608801709940d38cf1027a002c71e8e491c8206f40da929b0806163c9bd942084cb02d409e828d02120aec13282b70dd2) (q (ReplayFast.packedGroup 6 0x162414b94750d221a242d686e90dd619bc3768e9b1c6e3c3412b8b2504ca2ca41f285c307322c621dcc6950d12195c13d829302220cfc084809b0772072c9fa81d903ba077c19f86910d12182450585ad0e0d0ee61dc829711221e021dcce831c46095c1dc4781964e2c7c30592da8caf04240b6829302220cfc04b809b0dd21bac32b878103ba048450582d70cde08ba3c0c781112d195e37486ed0a9a002c2978ddf14be3702149c1110212028c34a86890f66193432982931d263c0432b827b1c5e095c3a2ce7b037627ea32bc33f0146027c0b68e630c023bfc6fe80910e7a21243ef943506e60e1c1c78eed1dfa0bac24c836885270424051864d0ca21ecc0888097013e026c00586ed0d2a1a2437486eb0cae09ec14993f503b207741f58223002613a43a2815f128622846e28063114e3a2a450c2571c6a387c45081bb055223fa3a2c4f1014619442be87b31cfa37ec3d6946b1d2e3c240dd80af0b0d0a4e34a86890cae09ec084811105261c2c2c482970e8a388472b80cb07e602e4a634483890602223a2c0a30ca2025c04f800b0dda1ba43a282571b7a389c01d8063114f04b41b093c68e8b061405186510afa1bb43758265164e2c7c0d483e5076e1e0c02188090e8a024413783992465162604b809f00161bb43748dc71cb23a0c711803b07e602e42c484770a56018c44fc4e10aa11c2e37686eb07d6057c44f829704ca228412b870b1bd922863858de4913f3a0c6f78e2307a6095c49942938526195e08480a30c9a1ecc0888097013e026c37686950d221a24375816d0cae4fd40ec81dd0aea057c1118013113e04840318273073213a427889c91e1239f42b48eee913f002c6dc8ddf04de370c1fe83d3118d195e084816d02220cfc44b8297290205b432b48978dd21bb42a68e591c56297c75748959bf61c2e1e9894889df1ba4376854d001614bc6ef8dc106bf14fc5f74265964e2c7c1da8b1a822304240518c0f266a04447708e8d1dd23b6c9d182e70b1e099471480cb06be182c7038e7500620034384884b0e7e1f2c048931b015651ea1afc6891d1a028c6078ee91db6163c0058dcd0d2216d437689cb1d920afe093815c84cb3a340518c0f1dd23b6c2c786890d2216d4376810728be13c452d860b1d424fd40af89b2843306ec9cf41118d1204240518c0f0d2216d434a81111d263c0c9a8821904f613ba10cc6ed0dd205b4731854d1dfe14fc6bc41118212028c60786890d2216d434a826504f6044403693f506be086415f942726950afe12b82bf052e388a10cc2190cab0a5ca7444438016371c14b870a86bf1a2434885b5266a002c37686eb1bc63a6c71b8efb1cd64fdc12b80cb01722c9c58f8b2526c20ed42c2834516363c3458c83a507c9044634486910b6a4cd437686eb07d6057c088835f1bda0f4c4c9435f8dd61bb41f588c5114e227a088ce9b1c6e37fc088825707a60a5c58d429382e20422132c1090146303c99a86950d121ba40b688970f020994090827305ae13a42788e7d27ea23846fd426584ca3aba088cdb711c23a02084c00b0dda1bac088806927ea077400980190212110c7258dbf1c7a394c6f380c1014a0a4c505835f07d639441e9858319f50a4e22181091ca638f472286950d221a242da8e490b1e195413d82931c351956221800b1b7e048472144438212044403481dd00161ba437584431b9a3ba432a833f29ca282ca15866f1dce19646b546558222072c2218e071cea00c4084939b1dc201a40ee817f1db60b9c32a8e2901960034384884b0e7e02bc04846559d1a04247748edb0b1e1a2434885b50016373408881cb1c0e3b849fa86ed0dd60fac08d83d302c2262a221c109022201a40ee8019002607640ef93f503961a5434486e90dd6110c19f94e5112a030432a80a504f60d7c505866f0e0e3c047498f030cb2160c6cd47078dd21bac33786ed07d61c1c4508a230f5a095c6b586591d31288e44f8b950c762e5a450ce9b04ae2282505c0c10032004c491c39f00c50d7e060835f00c522866db92db07a62d4244ac00b0c12376a32ac11100d2077400c8443003a004c34a868901820484052827302320d7403146098016378c1ff86088887042408893f50dda1a5434886890dd64cd42da844304f6195428b83eb112a36d47498e2f1e064d446fc825716f22e345928b57015e0a3c2c4843d2441225637586ed27ea0fac03481d903be077434486910b6a4cd40bf81cb112a2284462934b1cda23861e980af118f00c49a248c58dd61bb41f582571bca38b41e9858f19f522869fa81cb113e229c450934a913f227c5bc48a78b1e37dc450c3d316b5227e5c683b516ad225671b8db71d023bec06588948cab044403481dd00324fd40ec81df0212195406084130149195699a865488871a2408486910b6a4cd4088806903ba007400c81d903be4fd40e586ed0d2a1bac22183eb0caa030409080a504e6046408d81230a4e058476b889f26963a5472b8543130e0f4c768489f9d963974769858f0a8626f2221c109022201a40ee8443112f1a2434885b5001637146f18dd50a5e507a084c11100d207749fa800b0dda1a5434486eb0d260fac44b8411081e04247278e491c8a392c6df8e3d1bce110c1e9827b1c3612ac12b8485169d04260888897081e104437586ed27ea0fac03481dd0396) (ReplayFast.packedGroup 6 0x110a0f8c63b1ac9044608881090d2a1a2437482d903e2096c7498ebf1cc60b0c05b83bd1dfe05b413d88031c5d096e0f8809b0dd2042416c81110d2a1a241df851702da09ec32a81d90e0e096c72b8e5b1c3a395412b81b713f5096e0ef86950d1209ec27484ed09e61b543d682c3016e4e841db87b30c0e17fc4498dab1c422ce412d828f1761224e94681b719462ce23d9ce9b1d0206dc94647ad8d2a1a2413d84e909e63a146d7940b16720b049ce9221128602145ad46558d2a1a2413d86e905b21eb43d98e571cb239ac70e82570ca91ece27482c3016e4e841db835101221d0c41387b50f66182c741880384ae2ce23d9ce9b1d66095c3cf47ad855e4f9ca0043bf8dd2042416c800b077e200c6e4465797462eac27885898c163c2a0f8c109022207c475f8f031cc60b0c32b8896877b398ca0992bc83e31ba408482d9022207c41de85891cae39aca33806903b2077c05d865d1caa06dc94545898586162474d858d8dd21bac339858c8b130b0c2c4865780d207640ef92fc8b130b0c03481d903be4a140db8e80877f042408886e905b21bb437586730a9a16247358e6709e20efa2c4c6e90dd619cc161858d0cae3c2a1dec6e905b2002c3768dc91d0a0ef476385891d861c1c01d80bd0f02002c6e48049081a3af43a282e70b1e1d0441c87cd00c60dcc1a7470780d21bac10281d88b131a5434487b283e31ba408482d902221bac0f882650b1219cc304829704e61cfc42587890e0e06144494707817a00ec03286ed0dd607440eb81df0c16022c73583e5058648c45d6865f1e1918267598e590586163632e8c768b13042408886e905b207c437686eb0402057c2c488e10212044437482d903e21bb40af8589030a1634425873f0e89163614b8789284e07440f28dfe8b13516472c42658016378c6e38dc10c160a5ca5041f1855e4f9c6064111822201a40ec81df021209947498ebf1cf6398c0db82c3016e07c494642658dd20424375811100d207740bf80190026099404b80a30ca219342c488a7001637146e0935526e20b0ca1245898032004c00586e90dd6229c6e442658dd601a40ec81dd040a05fc00c81df001607c41328411014a02f42c68dc884cb1ba416c86ed0b1216342a682651cae1c1c74b42658e8a1d0441c877f0dd20b6434a868904ca09ec27484f10f5a39f40db81a284cb1d143a088390efe1cf442487990c1215f43258653112a13c40908264912b399c73e80b7036e50e2304c1a5036e0484739458d801637146e0935526e20b0c94645898dda1ba472d8ec309e21632088c109022216247498eab030a3afc0058ddb014619343288097013e1ba416c8e63058602dc44a9425131606fc78045898222028c3268651012e027c08486950d121ba437582d9118e05b413d86090b120a5c462800b1b8a37246e08dbd0586095c58b498b807622822c4c16d0b11182634a86890222027c04b80a30ca21934463816d0c11238672b92891bd9231e374810905b21bac38a8483118b00ec453c677114317ac03141118212044444bceab052e3afc37482d91cc60b0c5d848959d563afc37594b8912307fc04548038d2a1a2476187b389e20994274812104f5120e37686eb0402057c3d982970906200c2788e67251237ea401cba315420b0c0f28de88907120c76147b39d3a396475782c309e2258238ac00b1b8e37246e0852f052e200a088c1111d060a5c0848e850dda1ba416c8e5705862e8c27887b31d2d09ce1f9935c84cb1a5434486e904e60b5427441118212044437686e905b2099438a87b388221e062988535099e154238ac70b052e06143a2873f10961d7c3c481d103be1c540a1813f01964bd23a2c3f3012202ec05c8e5a8e2b02f49a4470b8dd21bb42a68e9d1cb23abc383c2c30caf13c429f8c5484cb1ba408482d90dda1a5434486eb07d6057c13284110a6214d42a884950c1309ec385426584ca0a5c44a848389e2253a132c6e90dda153474e8def1cb23abc1e982c30a7e30aa088c00b1b8a371c6e480bb07e60a5c0c280910e7e212c3c481d103c2370a084c109013604447228e4b04ca1d3c72993f503b20ffc71d8de703be00c41e981a7015638e2132ce3d1c96028c04d82070ca251bc2be83f304ca4fd40ee8e3b1bce05fc32b42659c960fcc05186510afa38f413280b91c71099671f8185001636fc04887411c8620e43bf81210352095c70d41118212026c005811104ca373474693a309063ba49cd86091d42381c0ee8e7514163b9c2c18657837602bc9cf4609821209940888e8d1dc2120c774860b0d124e6c9d1800b1b9a028c04b809f01361bb434886eb051a024439f884b0f12074c0ef85c30076022c49183e50b5a0bac1cc836a8b873b8437686eb1bea0fac0af83d31319120e1328ee107e6042405186510afa1ecc7738e8d27460a349cf81bb1ce90a4e01d8097013e026c37686eb0905099608881090136002c34a868904ca376c749829304f638bc12b94631d56077450587451e010a4e132800b0e2a376a132c109013609940ee802103b2077c37693f50d120a4c08880a3013e1a4437486eb0c120fac505866f0b5a15d41b5839d0d960ee4376815f29a50ee637486eb0cde37fc78683d319d5099608483b90d2a1a2432b827b0526099408844438c165002132c443012e027c385803b1246)))) (q (q (ReplayFast.packedGroup 6 0x392c01293e50e9e0aac72482e707f60444728837d1c7202e4048873d0e82212441c87df0f9a0d3c2be864b0ca2194c20894351c9d04462cf93fc80ef0444770802527ca3a8403b81451dd2182c75c800b1b9a1ba437686eb0ce6197476482bf13a105161e38e5f1d7202dc9f282ab1db602443a18827100e1cfc42587d705ce3a846d886e90dda1b5425484110a9a3b94278853f0fb20eec5f7851f0c0a18341e88291053211fa088c6e900ee0b6401293e502223afc7318eab05865182088c02500ee1ba416c811127ca0514174829703aa099402686ed0d2a1a4434486eb06be018c12d8353081a0e7c1cc85510d960f942b9852b0a62494c1b0809b036609d40ff8127011605741dc860b12a90d7e37686e9012e02643c0425ba7ca1ba416c82e904ca013437686890d26018c1a985510a56129c090811504b63b5a1a9c4e109a614aa174c6e90dd619cc3048e9c84cb1c2c29282971d86399c161865683ab1bb4375803b267200fc1f6894f12aa0ed44a44145804a01dc37482d902224f9402686ed0dd612a404e80990822120c385803b0e8a1cfc3a0884b10721d7c3c487cd28e60514325867700c60e941f28890828b0aac026857d028a0dcc031414587e60d3c77b8e6109e250ca088d3e50016372438a864104c901de0a28ee1004a4f9475081111dd2182c0058dcd0182397c03b804d0dda1ba437582e90b8619bc01d8063074e0e94771855107ca3b642a183cf19c9051603b81450016376c01281111e064f9475586e90dd60ba4300866f07f202440ea80c10e7e1d0c42588270f121ed49eb8353282907569f28eab030639ea0a2c111004a05140ea942704a302e473541d5a7ca02e472c4145804a01dc08881450182013437486eb04a20ba433781d506be1034491839f0b4600541b5435fa66a02420eac29701821cfc3a1884b104e1e243da83530452077c0ea93d70306182c7404353852e030402682bd04461e7ca4f824f1142004c0d642e981824f9402686ed0d121ba43758693045e08b416b82030076018c1418121025a06cc2a8852b051f0d842534251a7ca013437486eb1d660ffc1478ea504a219bc50585a3035d094695d8250851f030417380910e7a1d0442488390ed21f7c3e682510ca652c49f2804d06e60dd4031803f1d4509469f28e5901824b8c1174145a7ca002c6f194271b8d044603b8025009a002c20882ab0c9a194432986670afa04446e68ee11cbe0f1c1468edb1dce0304173837d069e1f2442487df086210b42a183cf1dc6051476c4111804a01dc20886510afa19343338653055604443008ef31e020fd41be80910e7a1d0442488390fbe1f34218942906a504460128077082219442be864d0cce194c1558639021203041f981110452077c13482510172398473482e706fa0d3c3e58e551096060c3c493d684a3077c14b83f301221cfc425875f0f1209449eb426987e64f940268e591d623a9405c837d05ce0d3c3e488490fbe10c42168543079e3ab47518145807e0e8c0314111804a0aac1f980770822193433386510afa042431c86e9057a0b5c1118111028a076605c80af1bd1051606086ed03b1044604892bd0e823984734883905ce0df49e24109801609bc6ea8de107e60b9c1be932a80ef01dc1478ee080ef00949f280771dfe532c7554077804a01dc9f281091cce02e41f986e90dda153408881091e163abc14b860b03064b2c0eb41098dd21bb42a684f10a4a297c72c4077804a4f9403b80c105560ef40848229045e077c329866704d2051405c8e5c828b024439f884b0f121d7c39e88490fbe3b5427881451cb23a941748eb084d3030411786530452077c1af80910e7a1cfc424884b0fbe1d7c3c48268828b0a5c9eb8007028909a69f282691d5e3c2477b829727ae0df40ea8007085a0ed40a24269a7ca13c4274826926c62fdc14b8d3a82130ef41af8108877b0fc41fd942c86bf4f9405c8e590a4a399a155c40f2895042606080910212194c33382230d221bac2ba80910e86209c3da874110721f3439f884b0f121d7c39e88490fbe1ba4376854d27ca04441af84f10556281c6d68a5686bf4f940268eaf1e120a5ca39949f0afa16a477b837d069d0aae27882ab052e060c0e8819517e10aae72c8eb10a7e50d42eb8d5a822339bc73e8e55052e13c41af41098e7e212c3c4873d10921f7c37482d701824f9402686ed0dd61934116809d03be080c01d8063276e0a0c1b9815d035a02240bf83cd27ae3964757853f085501de0058dc7052e13ba012c0251c9604247228e410dd20b6471c82c300ee0444729858d1c8104467228e3d277e04441db83c08223044405b80910e86209c3da873d10921e64161943925f6077c15592991c7d0aae0df8e51001636fc02493bf039a07941558bad1bce068405e898b1751044620886530c9901de08480251c8a390471c80b71c9e4c1c048873d10921da41618e4f1c7202dca2a4025822204247708025273601da0ecc2bf267d01de75c8e5f016e3a3477486e905b21bac339865d00ee01a40ec81df27624a2a03bc0b701221cfc42587891d42061430581d318e229f2012c28f08223ae472f80b70dd2002c6e680490dd61d1439e88490e620ef404b86510c9a19dc4c588a11bea00941e980770e0e4dba1dec6ed0dd21e02147ce5f1dca13c45f1425b852e) (q (ReplayFast.packedGroup 6 0x424062825102a208c409d86950d124a3c13a828b0dd20b5403386ed0dd613a41db81d527ca099493c814f012e05a40ff808b02c604a4134825b1cb90996024801d0359054601282310092031494786ed0dd6054404b806304e64e44132813284e71bb437583ea82a300941188049018a4a3c03386ed0dd64adc0a880d302c604cc05e806304cb0e8c1f2414d801a1c4c3c140c5801603146e6812d1dc6397c0848eb904e63b82062c109004a002c0628ddb1d7e398c09380b7058604b477e928f1c5e384c0638e6302ea1db441c8755021a11dc23d93c91dfd0316084814d27ca1ba416c802504f6049c0968269018a05a4141825b1c0a399473380c708f60a3212dc689251e1a4c25286e90dda152c12d826485070ff4a2642659d82099476140c5804a0424134806702a203141f9828305560a36146810c8557399423b847b2792399a141c02502121ba416c93e504f609a412d80250dda4adc0b180bd00ce0544062801d02124f94947813b1c1a0a0c157828b049e0514146c757104e1d0c3a24283809a0aac05281ad1d7a1044127873301724d82134c109004a4a3c13483fb293a0aac716427ba51e002c6e493551b7a3704161827b1b76031c14181691bbe0ff4048873d0e82212441c87690eaa05ec085810d049e1464274428380164a3c6de81750eda1dbc41c88270eaa1d0c086809108ee0fc41fe85351bbd09ee0058dc71b921bac9c88db904020794563414d8212002c0a68dcd1dc23ae40968ee31cbe09ce05b82730a864b1439e414d804a4a3c084800b029a376c7498ebf1cc638bc0938257016e0b0c7098145025a1d4477e88490ed2150c0bd414d804a4a3c34a868904f61ba408482d909d204ec14583b704d2053404b80a7051a02420a6c02502124a3c34a868904f61ba416c84e902760a2c1db814d024e04b41188049076a018c1b982690e8a1cf442487df051a05a414180c71c1a385470b853b085602dc702428d80ce054406282838e7a1d0442488390ed21d5408582571d0a395c387853884d34a3c70e8e2504b702dc16192bc829b4a3c0058dc51b9236f46e0825705864dc44f44145818e042a084c145004a04247708ec902764eb40058dcd0462013406081271c1e031c0968ee300c60dcc72f93e51d420a341f98543029a0a2c0d6860b003a3ba493c82ab014605a476d8ee5090a1a320a6c24f0506042c11787510ca65292084c14527ca0134012928f02761a5434486e90dd6096c16b8275029a0a2c0d682030212004c00e80bf00c649e4117837302d2194c768813b051613a41db8e5d06a63b5212dc025028a013413f81ad003a49e40b48689251e1a4c09d828b0212004c04b812d094a049c0518067029e06cc2be80210dda1ba42a6825b1cc638bc77e8eff04cb14f423d8d4a84b70134031837327ca096c174822f057a0d7c1f980b92579096e37681630d124a3c34984a508de013403183730d221bac1558111077a193413283a90aea194c19d8269079a02141d38e670172096a1d3c64d0ca61ba4376854d06a6399423d853b17ca07345774109828a4f94012800b1bb6371c084860b1bc50d7e72c860b1cd50ba637486eb0cde16dc32982e906be39643058e6886bf0fcc1a9c0b928f90ba62c48eae84cb387405c86e90dda15443448693094e14ac70e8e311c6638b429e84790d190426026806705560444084857d0ca206bc051801d02a109460058dca828b05147708e5f051a0fcc048873d10921da4764800b1b9a04b477182198a8605da0eac2e909d10516012928f0d2a1a2413d814504620304024813b0516019c376806306e607549fa81dd003a053c0b193b7024e08bc32982651da10756012928f0d2a1a2413d814503aa04ec14586e906a60b5c34886950326094437486eb0cde0862128c049018208c4031928f00ce1a443498923074e0e9409982fd01a6008a118c03d04a108660608049251e1bac1188203272200ec099806309ca0862128c0670dda1e9210cc03b077209447498eab0c023c0c73d8f01030a0fe42c1821884a30d441f983bf0c16386412880c706bd0efe7418e591d6639bc75882570172160c0dd85868773030402480630d221a243758923074a16d42bc85f686bf0d441f980910e8220e43aa810b04ae3a0c3058e9a83ab009494786950d1209ec0a2813b0516019c37686eb03aa4fd40ee83eb003a053c0b193b7024e13a476882e9876a389c1af8b5a83ab009494786950d1209ec0a280c1009204ec14586ed0d221ba4375869303aa064c1a982d7045e08a4274866704064e4401d813300c60e8c1ce82fd07ca303c92283f1018a0ba41af810b0eae209c3a180910c020ed45ad435f84ae3a2a1a9c1450d2a049c12542e99c42387470f8e351c5a061405c81bb0b0a4e7a132c1d909d20edc1da825b81224e3c39e41d5a51e3aac7418e591c46095c1f980b901221d0441c87550efe042c062800724f206a4051940c828b04ec145928f00ce002c6e28ddb1b8236f412b80771bc60ffc3058dc727324fd40ef8dc31b7202ac01881a7076a2dea03bc00b04de0fcc048874110721dfc03b81a902fe06140ee8dc680ef002c2be864b0ca2199c2078de10b0a3752012c02527ca01dc3a781451c8a38e472080b705861ba416c8e4127ca38fc3758e3b03fe07844ee9385038a167c728414580ee) (ReplayFast.packedGroup 6 0x1c5c00645258e1a003228ec709001913ce382800c86a702c41a944ef8dee1fd2047c065011d022e032808a835b01340d643c580d60f121e4c06b079106c602681b0835f01340d741b3809a06ca0edc06903b50dae027836a8233012c08c408980ca0222043c065010d0236032808c80c70124031414b80ce052a0a4c0670291053e033814e86db013c1b6436f809e0dba1b4c04f06d101de1d9807683bb01a40ee44ed80164d62274c2f3248112a60058de28907002c6ef447f80163772221c00b1bb511060058dd48837002c6e743d7801637221eac00b1b8d0f460058dc48797002c6e143c7801637021e0c00b1b790efe0058dba877b002c6dc43b9801636fa1dbc00b1b990dc60058de0853301240d4c3f1014902460d48091228a461c860909322da3b7c76e83711f5e0a64819811d23350e9e92c81d2853306f405b818501920ba40149353058a1c9439387291092212c41c87050eba1dec3c3874b0eda003410d814126424a440e980e902ee156422082990d5e079c281921a86e304848cd435f8c621bd21a9d3e100a90afe059802901920afa1a8c78b10721ca4158409183520244845912d22ce0a5c0c281d70f1e20243b2918104360474816421b819204fa048c21b035202448918f8721560b0c1749029023a45a21a5c54307225212174c0b327c24d4a16cc02901660afe9509352846320bc3ca4091843606a415f82311e9641fc0489019023a4242118c185052e0b640eb878910961ec4174811d046242e2174c2970462407215fcf7d210a429c059829705860afa048c2c3037a02cc9a987250e52212441c873d0eda1e74048817b083a50e216cc18505ab032412c42bf842605d2158c0b326a50a4e3808d46843706a410d8293024245a2157c63503fd0ab614b81d70f1e202439c8259000201ba149c293055704848484293830a0964064828d8242046c8184259852e038e071813e8437048489c42138ede1dac413884b0f1a1d7c12c41a98352084c8a2918722da41a40c290c1016e086c7ff81e503a61e3c404873900de00bc819827b824e466a10dd19b007602f484990c1030a032c024827b03a61e2c41c8755043606fc03191d9025a0e7c08691d708fa473210dc0b7043509ee01d80bd00ca077c99f808b0a260afa10dc1850092074c3be878b0f1215f441c884b0eaa1cfc3cd810d0122086c23b834b07e247341b7839f0cbe4762109c213211644b48b3905b052e0614134c1d70f1620e43aa8272842709a4109908704f6415a141c63507c909ee139875110921da485580b70a71084e109904304f602dc83f427b84ae41fc1619457107242443aa814504eb049c80c4213830a0a5c0eb878b0f1220e442587550efe1dac3d88275016e412412b929104261e7a13ac2730a724122139c25727b109a68429123052e09a43c4884b0f6208c485341a9835245148c3916d1f5e02cc0c281bd04e607560e9878b0f1220e442587290e7e1e6c0ea805a84e7078488441a98352448c8429055052e032c139813e83b31e2c3c4883910961d5439f81d9021909ce14b8763104e1e34134c1d70306438a0d4c1a904ae410c82d9057052e06140eb878910961ec4824823185860ab20f8c0c9202106a60f88f4b211606a482141f1846207c48b34265a31e096e027837084630a5c0c281d70f12212c3d882b083e3415c7c381a9837a06a20ecc51d01210756048841b0435038e07181d6835302cc95240e3a7961d8a062d13904ae418203bc0250d2a1a2403b928f0c8d01de37681d527ea057c4e9802500ee49f493f82bb01460ad40ea92990446193404d81dd002605ac0b793f503be06a40ec929b018a038a0d4c00b035236f2062c02500ee0aec0b793a70189076634886890b5a248c2da41d583aa4efc0128077274e35a401282bb02de0f2a0eac02500ee4e9c7218077004a07549d382bb01460ad474f860b253619341118bf7039a2be20eac025057605bc9d383ca818b0f2c7214077818a1a2434a807704ee1a5408d824883271edc3ed40e383e235aa062c25100ef093c3768077018a4fd40af89d2818b009416682b7012e027c04d93fb0dda1a5434886eb0d2603140ea803b00c6049c0c9815d01c6008c044831707c9075601282cd056e025c11486eb040503161278077004a0b3415b816f012e002c6e28ddf1b8e0ff40c2822903be074c3c4884b0e7e09bc0484077818a009416682b702de026c15386ed00ee4fd494c81dd02be077c00981a904e6049c70187510eaa212441c87310ec2075471c92d528f507560ef81d91bce0f4c0ea41d981960504a5383b503ab02ac03a41a9801636fc6e0852f1b8636e40658031015601bc0a081518e620426424875c80ef009416682b727f6026c03b80c502de028c15381090c164a6c60781a903b2054471c947b01960ff496441a9804a0b3415b86ed057e0a4a0a8c0a30dda057c05c81271c061d443ab8849104e1da43a1940727e605d2084c6ed0dd238fc72c8eaf09e204b4093854b1d5a057429e89ae80ef002c6e28dc70c1601dc6f140c5804a0b3415b816f01464fec7108e1b1c3a483c71992f507fa04240628d68821300949fd82cd056e05bc70d92f51b4a081c15386ed0daa4fd40af8de504e625844a7898505420f5c1ea9224818b0d44328857d01724a5c0d44025818a3b440628ec9004a))) (q (ReplayFast.packedGroup 6 0x1d2e0c2874b004e1d723a5c1bd0e9e3fba133c2671f0e1d2c1338ff51f0e1d44017812720511d4606582671f0e02dc093812d20521d448bc421f87b201c2030c0610a86087c3d64267830a02dc13381b70eb21de43cb875f03ca074c3c6934727fe180496387390f3305dc3c1c41700e91de60c281b7016e1de47f747598eba3fba133c1850eb21e0c13387979e323cfc017811d1e55099e0938267005e1d7a3c1c759030a1d7478c875f82423f823acc1850eb21d7c05b8f190ef307940ea81d28ebf049c0c280b70ebe099c0178fee84cf02dc7ee81e503a61dfc3c693470c02099c963475f83c21d8c01a8fdc8eb306143ae8f19024e1d623aec0b706911d660658185016e0d247ee812d200e1d462a187a4869307943af4299853241fa174cf4b037a009c02a42998f1242aa132d0850532448a0ccc0910eb20664896908b22ce3e5485880b104ca416c0b5811d205a0d240148779057a0ba2132c265069306e487942658196099401590f284cb061402a872525e24b5c99384f3021a4c841f883f505ba11dc2be826485d302d402a81a30e4906663ac80910332448c8438f87037a02cc1749029023a415c06590ab21d60604a29802b25d61c94393851d07e24bc496b82dd021a069423b83490afa096c8bb42e98166019485582e905620af43929327043e0afe04b82b6843f1e641fa804f22ed07563c5879d2606093c9ec41998f2e1d643c187590f6207543a880a7012e1e5c04881990e9e0afc095875d0e4a1cac3969327034618043d082bd043d1d7602d839122351d463ae907e83ab1e5c3ac87830eb21ec43d987970332075402082be83ab1d440ea81df01ee021a0eac0b7030a07523a8c0b7030a1d440ea47b38eb21d743d8cf4b0e9e42023d7c53d08f605dc9e6810c8e934bc43a44797853242123acc0bd0092019404887970f5e04b4858919301721d623d7c3f7035205bc8ca4797817a012403280910f2e02ec3cc812d21561d648bc47ada64e4b0a3ccc3f7035205bc8bd4797807602f43cb9085030a02ec03181270f5e074c3d69347037e1e623d7c03b017a1d423d6c0bb03a61dfc9a3865f0f334b1c84d83f5073e42523cbc03b017a0124032809105321e240c280b7024e04b43ca87988e2b02dc0e9877f268e4b1c1fa865f235e0e7c8de43a780761e2405b8299030a02441d38751030a074c96e878a84cf10740bb419981220a643c48199024e02dc0c282671ed60fc40c281e10efa1dfc2be86530c7e193c7e84267a75e4ffc38a81d28333066405e826683331e5c79581991ed51e9694f81768f3f0434a0181408f3b1e34300879ba6fa05d23cbc065030a00ec09687970f33074c3a8c1df0ea11e5e02480b70f2b1e349a392f90c024b1c3c9c793019205dc0a0851b035205bc2a191fe8f270fc41fb903f02de0292133c0970576093c13382791e7d1d463a880868f130a643c4875c8f1f0bac12d4789836e42823c3c1b721fd1e0e0db81bd1ed51dbe02a80271ff9068e0c292d703451d763ae874f21410d46175836a857f0d440f082bf20410d4605981850ede074c1a890208ebb02ec3ae8feb03ca1d8c85047819fd64074017806e8ebb1d747ac812721711d7614c80910eba3d623bfd2f303a51d7601d80bd0eba061405e804900ca077c0e9934727fe1dfc0b792c707ee435a3bfc1a9275d06660c281e10332074a1d3c03b017a0af41d3877b83be1d769c487518116144c0ae471583c23daa0d1c1a3049e0ae20ccc1850f161c5401a819885330244853875d05321d447be470789121c1c2ac4299a2720a64093877a8217032c39a8737260618040858175049e0af4159477b816e3fcc0f29027019200bc94a806e8eef200428d84f48533019405e82988ebb429c3ae87771ef9087e0bd841d043d1de601483528eef1ddc0f090e28eef02dc871876f830600ac0e994c100a91d7685380b701221d747f981e52272049c813815b005e217403782990e621cdc03093270c0224043b2c41902ed1d8e01881830ebf01bc9e181d28ebb429c03280bd22720a6605b812d22b20a643acd3270eaf1da410c4299853205bc1fb915a85e30bc4177869c8eab015495193d88ea3070c8714745805203243a2474f805607840c181d30f161c540cc474d8dee1b4a3a5c12120ad1d16950805484f31d64948427184e21a3c13c4743809e49223a0c0b529dd1cfe1fb94348e7b03249f646138dae184a308c6d70c21183e36b860e89eb1b6427a445f8d46117a231c6a308c51186351846088bb1a8c22e46c18d3e1b0214dc6db053513de36c84f6853f1b6c14f429d8db60a72362c69f0d89116e351845a8ad71a842b5456d8d4215b2399c8411021167e428859e8e5321443ee471790a21e4a292c8390a491c5641c87788e2720e43a644f3909213ca387c8490fa91c363e087be8e171f043d747098f821e5a383c80d0ff11c1640687f28dcf20bc41246d5905e206a346c82f102514be42d852e8d0f216c40f44458f6e111232bc7b7105519563db880a8c8f1edc3ff46418f6e1f9a306c80910511826404881c8c0f209c4034605904e1ff2300c8270edd1476425851c8bff212c3e245f790961dda2e1c8590dcd16a642b86e68b3f213c373458d909a1b9a2c4c8550dcd161e42986e68ab320dc3434539906a1a1a297c8310d0d11163f48444801b) (q (ReplayFast.packedGroup 6 0x68c1598725049e015413c80271fc1075613d81b903a909ee13d87250e56180496b9291049e0a343cd90b88557012c0b580a4851b09ec39281852702074c0ef80bf059a08a213dd45304f607560ea82cd21fd09eea29805500b6000401490ff06e602fc0c282cd045240840ef811d03a61df4827878b268e15f498192c7021a0fc41a1847706de44420eac0bf030a0704114822f223a077c33381d303aa447a071c00701c6000c849907f04ea061413d87250e564b5c9c086012522522c0eb427ba8a6420213ac1b921010996013838907b2015c9ed807083b31cbc320843081c7000c00380e3037244240c2829703ae1e2c3c6934726ce4be430092c727be00040ec8056842719b437a41d98eca42820ccc78b268e4d9c9ba92c700aa016c99083f1005a009c1b983430afa40041a8900481c7000c00380e30332466c0cc8745023a40ca0ccc185052e075c3c5934726ce4dd4963945300aa016c99083f1005a0dcc1a1857d221e0d4488840e3830a038c834829703ae1e2c9b39453209d038e9528257019644249528257030a00aca29872525e24b5c99384f3021a4c841f882dd08ee0d1c2be825b2399001e0018091000e038c7a5827b018206140ec822903be074c3c5934726064b1c1fb909902de066480c82b3049e05120ecc2cd2121038e071809701820adc1668fa282870b3415940e38286038c79f93fb1f4507569a383f9258d038e7d18185059a3d640ea80e30451050e0ec814283d74bc496141d9830a076413a90fe83b301b416681270452077c0e9878d268e4ffc30092c70e721e643c04143828607649fd8ffc83b305ac024818500ca048405283f121724ebca0493ff0c0205d4a0b81d2828706140a18fe11ffa0b3411481df03a61e2c98193d9049e076493590088287050c83090b900ca012410980a507e24cc498193d9049e07ac85c421382de46ec1fb92ae83d7029495f82b2828701940248185059a049c114812d03be074c3c6934725f2180496383f1014a05bc0a181d92092099483d41d98f1a4be406581d90281050e03280490f26435a071c1df03a5001e00181850122050c06080bf1e963ebc7ac8f19052e084c07181d7000e05dc00093470e624b1c20b80708287000c0a190931e9609ec840825703d6099e0a28035018e099a13dc2ab208507ae80c8199824e42420a1c003030a066413d8dd71bb23ebc7ac829704b20ab4003821303ae000406781eb03da1cc40bb878d268e01c428292f9258e16343bb814284f709d414691088333000c0c281991f5e3c647ac8297280a019410981d71e7e05dc3c6934700964be4963814307e2146c7e6816d0149066600181850332000c146827b051a06148cd90c1007604b48eb83530f1a180410c43538ef6074a146c18504b25014064828d2022049c83041999ffe0964a0280c91fc2046c7ee413fa336061412c80c92061000e09f8f7d00063fcc054912304ea438a001c13f1efa448c04880bf0332429c058800306a6438a3a4c62d0de90d4e0c181c7227245741668229045e077c1a94003a24642148a28003210a448c8539145027e3df40588297042605dc003872500ae438c0c181d7268e106496343538cce457c1fc93828333024405f8065027e3df48429123214e02c40cc914506a600ac871435381620d4c02a82bd0e4a1cac9b392f1021218040bb874920aa032c08693d902821464127926b22b51d26025816b014a0fc49984199800e1c9402a80038002000c12c4007852e04249c093df000e075a09fd0850122066485391391fe602ac0609123027e4514166822903be049c0968121204e456482a80c9005e1ebc037915b02de042a09fc13f024e409a09fc02f01920a5c09f92930ec11c56117821b8c5e080a0ccc091210a448c85391390332086c8a2463f82de48f21d3c4c7088e1e9a1a4c54308550ba616f834c84370b34060822903be0194093812d21c6060c05c80c100921e540e94199852e049c81380c90436038c3b08003252502460cc809123010a66068811884cb14f40bb41f382ee01c49a7876a81230664048916883cb009c1a941e38822193a048c199212209940c2809103ca074c9ff87390f1a1804056878902ee1e0c9d74091833242440cc8ffd04ca06640488fa3037a1d3c87f41a9881a0da2048c03b017a09940cc829903e602440df8063023641848de8129073e46e492791ae81230a640f980010f1209940cc809102520b1405b8ecd1d9e46e417481e303ce1ebc8dd81a9264e4cc4a04876926064be40bb810d0282150490e920a85d306140e9877f0efa4d1c329857d258e0fc431f864f237d07ce01d80bd04ca06641d381f3037e00dc03191bd074a469a14cc19905d20b14174878904ca066414c81df01ee4e220d4c16f017a012403281a885d302f413281990f0e0e9a162c11b20c10a6605b818503a64d1c96383f10f164c0c065810d0a4a11dc1a382dd235e0da438a839f037e46f20f9d031033306640f991671fee42c405590f304eb07a43b142678e92039a0f9c1990122099414c80b703e6421c7f3818503ca074c3c5936705d2421c7f3818504ea02dc017834883e7099c3a58ff5004e3a9c75481bd016e0d4c02a82c50e4a1c9c3958109269e4a74300806f00e205dc0f985050b861c2c3a89029023a415c06593eb241a04fa3a8c0c901cd) (ReplayFast.packedGroup 6 0x23160de81b921dd229e31988a18eae091a44bc04d009608ec13b48958aba16c2408c04f00923e840dc90fc89b7013c0248fa1037a45fa0a8c72b0f9e0dfc26d40c9815e13c410f81510191201616f837706991e7e4d384b713751e46215865b8cb61f8a3c2c40f06d51df604c86508ceb0bb41e240c9819205020e9c031030607a4292878b03a519c693981ac8caf19c437786748c87054c3b1421781961e7a108c0bd00c5082e305818504164e7c0d2877d0f0a084432b86428417082c0e98791268e195c96382170c85082e106820b1022190a17dc69d08160bec1e246e78dce201242cc62510b1224e224833691230c2c435c5550ad52176286854c90b709fc93648598612174c2b5485786161d5242ac6f302be0574020808a9073157441c40f3847e03cc12548538c76155c30742018c6a0214100485186320ca401141f78c4e0a940ca820903ed213e89091390c164502426c6b310971bec366484985fe11c2420d059224e095c8be48398bce15ca41bc82d0ae920d626887dc90631acc366482f899a1f72416c699048d15662ac882b8e0a116a414c50705a9209e31586f4904b0ed490548238a260faa40fc55d0ae9207603280690c66080a40dc06500ce14440818160902714242628686902318349d7480d9fbe3f8c12b8fe485ab0b542c3480b80d601941f548098aaa15b2403c5db0d81200e1da84f48fff10e422e45958b2a1a72308c82d0b1110560e684150c211f3636d82a30f991ff634c824a8ff31bc49da47e78fce21aa3fac6ab04c21b0c3f9c721108d1fa603280670a1a057a3f3c06500ce03dc0ad47dd8d6a1b3a2d4c5a908b51f6e407859f0d0215b20c4c189035d1f66021808a8faf2904518830914411f5633d868509111f3630e81cd0b1a4d6c14d47c9831e064434e42ef85de111c19d85e7066913ce0c084f284f30bac13c47c587fe4c7a3e0c40f06dd1efe90b86c08f4f012c3d347bd8d3e1ede90882a527751ed6152820f24490bde17b86108f67198438e88428f6340ac30590408f5f130c323872e8f4f013c251479d804e0f4c038479b89e20eea3ccc6a324491e5e06f92788f2b1474393479381321932047c5790c6218cc0474165813206bc009806281b3059406c81188f1b12443c4c40d06dd1d76203875c8f0f404c80a8491201d1e0e982810e8f03144c04281628eff138c92e477b8a1215423bcc68d0eef154c2b6476f886e12bc22e47658a121bd23b1c0d302911d7e34486f48ebb0bcc1b5433d8dee1bd2199c333002a0cf23acc04307be0bb419a47578d3215e22d4c7050b511d563f6880f0ad61a1422d47518be215ca3a7c28504991d2e1928749888e11c23a2c32508e91ce637e85508d0f111c23745a5865615e22a7c6fd0de915262b080228a731bfc37a451b8ac2157c01144158d0e16321c6c4bd08b60bfc1f743798f7a0b221a9c10304950d4614282da868f04ac0ae4343a7761afa17bc83f10450b5641f86c285a3155430942cf87fe4c9a162c2eb072a0da2156c5910daa14e2148c04301110a3673f8c0705da48d213dc02d016607241c6805884eb14340b14273805a0de41a78ec500ad09a631a83ec84cf138412cc54f0de215220f8c229045a0b3c3a441ed81be05220d4c0c1007e48c20a6c2eb093e06a209fc14d0349042e0b7853281af0fdc1fa91f081ab007c06a80d704b6038e2d285a70d39031603281608123144437a400785ee0bd434e40038006001c05c90aa8007001c05a800280c303148cd4003800e000c05c907e8007001c001809100c2038c08580b91eb1042e093810a81c7038c05c80af1fd5038e0718f2b1f460b349fd8f3f1ed64b6413340e381c6042e05c90b881c700ec0c280a7059a04840318229045e04b40ef81d30f16042c05c90a101c606ec2f590d882170614053822903be074c3c5877d0afa02e4071d303203a4124064810d08ee407485090d5006a11ec23e852521ae433416e81d480c3038c001810b00c23e8a085c127233650141624061823a0182084c2d10de9038e0018185000e038c09f8121021202e48604109830a50140f8825881c73ebc16a8f2a80c306147d78f3f052e09a2003c0030122001c03080e322d2042c84381ed2052047482b80cb059a43ac01594530eaa1c94395824f25e20424300810d02820acc0b7917b283a42aa0f6c02900aa1c9c94e8751210d038e0039169000e000c03080e3021706e487540e3a2da421ca2e90570e8a04748144061800e421c0488f8701c645a406082cd0242049c030822920ae40a47fa81df019600bc855806f0e6a1cc439b810b26060424300816f021a05040bb851922f5068e11d824680c3030485580650076018c096806122f1038e0038f87000645b48b480e3210d066611686ff05ad038e0909057025a42ac139917925e21d5a003c0030122001c071819904ea066484882cd2102514c392932703460fdc0b7909883ab103412d4199830a07540cc81b9038207b487f4279872e0daa0f6c1ed012e0b3415b41ed859a08a411781df03a61e2c9a393ff26ce4b1c39c81ed004e536420a805683db402c33383f9201906660ea819883af0fdc9934199830a06640e9827903ae0a9c36d82910ede1cac3008727269e081c7fe90b9004e07940f6817700e21414766922484f306140cc81d303be0b349fd8229012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c1ba812b09b209441af8f9e91632c4c1ea47ff80ee110a3b7c00b0ede0ac23c1c4ff0ffd002e00586b705620dcc02787830a8a151c09584d906be2be20cec01b001e0dcc19c85670162013c026837f033a44da43bc01b001e0ce4318833490230dfc85b4783809e0dfc09591b286bf006c007833906be0cd235bc6b711d51dbe027804902563e821dfc76f077d1de6027804d140e45421dfc39122250ac635b83bf0562013c0248f29009a40943b7901e85630efc02780491e520e4481c80b5164a013481283730036003c26c83390562407a3b7c1b910f50efe1bf83be8563159c15843bf80920efc23b804d1e42012c78e809f07ea3c7c05c876f0f06535479243bf80923cb402583bf06e604c43bc85450a8e1364592887715ee1bd23c3c71f0d7d1de60248b4f1e591ade29b80e68bef155430c856c8b671a5c34584a68b5f248c7c144df8bfa17ec2ae857889b7025433585fd0c6608b2249c5b30d1616ba20cc50f0d0d0ac601582b081cf0dcc027804d0092006c007842709be039c7d0913707222be48d88419205e11a419c8567033b204487e802b28a606040ce441981ce04f6025804901ca04ba073c4df009e012c073841920e9039e07384df1162028404f804f027a14cc81d4263804e4d1209ec0e706e6136c21384df0ef2098c2738451018e1064026804f22a600a4074813d0e56514c88a441981ce2d3a131c3910142027c2998a5681cf11dc3bc838909be10642138373009e0134025801b001e22c424980e70672098a249c04b0092132409840e781ce11dc1c4804f009a012c131cb2520e24534063810d24961caca29910c81cf11dc1c98391009e013402580e722aa41dc81e80c7021a492c3959453222d039e23b86b7009e013402588b504c6414c8128029018e04343a9929d01cd12361f086f481cf012c027804d20a6031c07342638ade159c027804b04c61e1c8268029056306040dc9453033b1c9c2fb819c84c711dc02792e728a6445480f8493091a0ac434e90f1116e027c1318142916f1dbc88348b58096012409848b18ef20e4426f8419009e04ac867804f009a4544889888b83724baa3bcc4df0092013c4e58fc48aa718d404283ee89bf109447980a1013e137c2988a5e89bf0dfc20c84df0cca19b4050809f009a012400d80190a623e047ec8f990b1e301c7e6820b03ba3e2226fc37506fe012426f89cb1f75137e1bf841f084e0dcc2a9877909b6139c23b801b001e0cd426f86b7009601244e58fa51ede3d0c0958f2d006a031c0868753269e1bd402483e100e23c6a3bcc37b0ef1154e1bd86b70aa61de64e58a568edf095c3c146b78142027c02485310905154e1b988b109bf006c007862d0ae20cda26dc6b70aa61de4364876f1116137c26d48b188ce1bd226dc373012a013c02680490036003c4588fa1226e2be419c85ef149a08bc26d48b186e6025402680490036003c1bf83751eea3e7c19c85ef149a08bc463488b86e61b2402780490036003c26f84d511ae22c42f485ef111522c643d88b1012a013c02488e9045e08547c7837f22fd222e4738339068a222657c8fa090ef013c0248f2f06fa3ca23f8c5331eb91f56027804b00923d141be8f3c8f87013c0248f5f06fa3d5a3bcc76f14be1adc050809f09aa14ca3b7c8c309ca1ada2a9c2870d6e137c37d86b70aa61b3435989d114be1dbc4aa804d154244f23b7c4e511791a360168057062617fc39345538d6e139446185530bde17945b680e50d6e1354346876f119a1094469476f8d6e12b446e84250f851a361c48b268aa71adc27288f10036003c19c80a1013e013c02484d50aa617a445f88d311de0c2c2968fbb06fe47922a9c6b709aa2db407284e511e222e42568553117623b446c876f119d154e5b686b709aa039437d84e511e222e42db84ad0aa622d445f88b7117a140c472843708ba21cc44287f10c4e06543bc455396da1adc26a80e50df6139447888b90036003c19c85b7009e01242a988d11196234c1a288e510ee22240ca910d07123da22a9c6fb0d6e12b446e85030616118c3f887eb0d1a1c8c47287d50aa615ac313888b086e49ba3eac8db111a189c3ea48e584460b6a3eac6b7095a0c2c050809f009215ac3ea837f0a5a3eea45cc6b7095a22e446688e511d2135418585e90f87235c473843724de1f0c22f48f18036003c35b8b6d09ca0ce407285b7095a012447888b9119a239426a830b0c3e235c21b845f0fe21fac34687230ad61f541bf8f9e91e3139421288c291bb23a447888dd0edf140c21b926f0f861dba5b6c049009604ba5a7c0a1013e14ca593c04f00920dd47d04b25809e2c941bf8389206d2c9602780491e520dd47934af986fe0e248d24af78036003c2b88338954316148e34a5f809e012452f91f907263f1252fc37f06fa3f5a52dc6330de9295e02780491fa60dfc8fa4a4d8be617bc43984251101225e21b845a8d6f012c0248289026d0a0635b8281112d09ce16f8272915f22bc10a88dc9447013c02680491ef6282e87081c32255281e027804d00920dec1c88f7a93d306dc0dc8f9693a3028404f86b50a65272e050809f0a6126ce4d9916322a616048b249b3936647e42c191fa936716142c79202931746cc2c791c892ab013c8d94923836e3e6a480c257218d238628885130669231e7b381b71f1d) (ReplayFast.packedGroup 6 0x3d3439882e709e5042600580170e260c0416c84db0286039c08480af00da0fd4158837300921fdc09f84d909921d4c20181ef1ea104fe00d800f066a21dc1f5410986fa01243e18fcf07a60672073c01700160c0438982d90286136c1fa82b1009a012407387191e22031c997837304ba012402680a1013e11dc2428f810a8e14ca073c00b002e0c0438982d90286136c1588373018e012407384d9019221dc1a08f590f860d541738109068a3d347a88035030206dc09f434181ce14dc005801701720d02073c01700160b6426d83f5018e039c23b835501724cba1aac3f5018e02840248f5905ce3d3401a8181001a1f4c3e28355281a3d82073c01700160fd406381450fe2039c2138485265d1fc616c80170092028404f88d7090a1fc23a9c3730036003c1e6841f08420cdc46b88e90bc60d144734145828a23aa0cec02f018e02ac0ce80e88a8f13642a344db80360284603419da69e06720f7c02f0092069c0f78f4c8807002c01780ab028a07ca158c09f26fe00920cec75305624b1a0a1c04905b2050c00b819d118e02dc0058145068305dc063876d0ed24c0c99382b1868204320a1c2d90e260c041b988bb0d92136c26f801700920b6400583011176199c43184030562231c06388670172027c0248711049e095c0a18faa90cf0dd400b486386ea3efa158c04d00920ac23d2c7ed08b5084e1b982128a8f21dc2a386f48e27002c07288b487c300bc07480ab27dd0b661bf801684bb006c00783e104b90b2e8e491bb0c1645aa09ac04b026901be0f7806e83f7083c15282ca80ab0e241c991e6802f005c005804f009a015485b90a505b242bc38987a503f6218c1c990d1213e06e404a800f0112013c0248441021221d4286841f10f5218e3d281fb009e0124220839321a204241f088628f4b013c0248441012a003c043808b0a260e4c86881090cd608b2389c04f00523fa405487a50e6a01bc0ef80950e251e960278fe9015201343d290a490c70e2486447a5a6ce514c84f42d98016015400b804f0096411c063804d05b2429202ac7a5002e002c0588029028a05dc3b6936700a91e961808145002e0e4c1c8838910c6002c058802906e6219c06387a4828b14dc0a24867809e0124220804b0036003c838907320ee1b24470821290cb144419a4863801603940258049026212b400b83890726162c26c84cf09c6217c4308867086e1aa435f883d0fda116c27f88628fef1b241094713850a08a212ec4670669015612e80548b1705144324301827a002a12ec8bf009e288c0c3c1b921e1005e02780490016005c7ab81870a6e0124027804b1e7a031c08693030eda02e40bb41878092013c0258f3d0016005c7ab80c7021a4c0c3b680b902ee051629f80e681d302ac03840178092013c0258f3d08ee005c7e1847b1f8a028404f85348193006c0078509116d005e2568049009e232c00583730142027c04a801b002e003c26c814501d21514285850d1f8a052419a83c501123d247da8fc11e2e00dc06441458016012402788cb1eae02e40258f3d0a6e031c0268f7b02ee1db498181450b16093c4578fac81d3012402788cb1eae11041b9854d0dea145c43b8fb5001600dc024804f0172012c79e88cb0a6e031c0268f7b1ba637440bb876d0e264c0c0748145086e0c0412a825d09121fdc41981870a49233e34b8472919b187416a48cb8092013c7ab88cb0a7e23aa465c04f009211dc050809f0a663f12463c04f00923d541ba8f569177013c02488bb1f6a0e1c7e348bb86fa0a561ba8fbc833b0dd47c8400b833a002c0278049052a3e843b7c3751f3d1d1e025804906ea3cea14ac00b052a04ac59244299ef60ac61ba8f78833b0e240ce407383de01ca0cec37f00160a5402791a5025640da005c29506e6006c007819d066a11a445d800b0096012426c84c906fe3c741588f1e833b067414a812b08511c66026804901723d3a109c4db02130424109876e8853002c45d8401009601241bf8f1d090a231c02483cd08521adc05c8f1e8d6f1c64217442988521adc3a348c78a7e3c7a45dc00b1176013c0248f2907ee0134812901b1116407a45dc19d02560a5245cc1cd24191c7e38f86c484c702c413147798a32237a0cec295009e01240ce84691e460dfc817419d80160674024829500960dfc79c84851ea614fc47584cf11bd1ade32a8522833b01240278fa1033a42da1dfc6a90d850a560058517009e096435b82950ef20e44867853f077d1ade28b82590d6d22be04f87010571220605981bd264e4cbc392800100a91e9e45788788d6f0dfc1bd85170f4e012c0248f5b1e820ac629f848511ad0a5628b87a7009e012c0248f571f86150c79e847b11ad002e14a837f05621adc005829511720e440278373071222ec8f148719102083c43848bf840e06f451148b98e021bf445c837f009e1dbc1c8919091730dfc3bc81bd11050a5600586b705620dcc0278049052a3f0c3bc83851f6a3da445d87010dfa1dbc45f8f92852b01241b9837b06ea0fd47dc88b91eda154402680491efe06040258f41013e1c0437e876f1eb63e5c05c81b7118e3ec415c824f0529231e12b8294917f06dc44148bb8aa222e600d800f08d622de285833486bf18bc37a400b80160ac4024835f02563e923b7c095045d0d7e15886b700161dbc1b980490a8a)) (q (ReplayFast.packedGroup 6 0x18ac2ba4dd9881239fa226c44d0d39375e3f6845d01ca092a308c20f0c21200640084f69bab308c1528ad09ba704041254c1f8846107c60f4dd190a215ca27cc4f918b9198610786609b9f0ca42bb4dcd8a0e339a6e5c63b1af1372636b8da09b8f0c1c92f48d98aba23623c5c13b02b91d4631587508a4b0d841d741d1830614943c581d09ab715742bb48d986c22362448c6a911213416315857a95432a846824d498c56237268fcd1f0c52186c5744d1f999a187456944f9887213e2688c01300420cd2682cd05198b141427e8cc49a0b331c2808d10993331ec2828c9095fb1b5c6ad482f905e186c30e8ad6905f33943148afc85ef0bdc36040818a2618c4040882e992b34842608c968e3f2e0c25d8b4888bf1c7c22f44b5896a30f2433c209058d12d62608c1489632d7c25f8b42895f12c42578867096912c664c8c95096132666828d1f0972324264ac4b3097e3262258cca90962352225acd0d096a32526e2c6ab0d4e2e426e1c69f05a936fe0818dbe9b8302fc1164dbf8a2236f62398dbb8d36092a6dcc6970af136de04c852c9b6b14ec2a190c49b67430c29f91da818b019c0624db182c602f40984daf8d561aa45994dad813208b26d5c6d90dae316a6d4c50509fa2d426d3c32b0ce92b866d3861b0c3a2b826d3cb0f0c5233fa586cb0d0c36187430b8ade9b4b187430b8a949ad3144407c84dd08e93596315833c915f18c44574b7796ee14045a94d5b8db235a267ec4e524712c366ad8cfd0c522c326b1c2ed0791356e310862315b935566aa86230c3e2c0a6aacd8b0c4e2c3269fc041010d34f628284fd19b934ee27e89b499f72714313892899db14645ba4ceb8082336e05f808699a7258427e896286871a7c1a14cc985fe1efa651c5d51225327690b86be991b186430e8926949b18645264c71937614144c44c0f92c614144ad4c05938614144c94bf7841248924e3c62b138d2fbe68a850119a12f8e30d861919910676317819c9747265c27e89988f7f18643df886a971b189c2cf482b90d62056415881496f310dc69e4b6d835a16d25a7c5610af12c9e27f8503135d2c9627f850719bd2c4e186875495ef065490c4aa189fe141c2818cda94bf13fc2818d5e8da71bdc2fa86d294af12f45be4a4d8c3a2af2511c5f509ca1b4a505c2290cad281e281893a8a9315ec2ba832f0a9116a635185a88f8b174c3e249d18d5e1a842dd93bc938f1bdc2f7866e930b12cc25e8d4092ab18644aa495f92be189c3128adc92bf2c0c3148cec92ab187430d8ad8924710d423048f18af215d42f8833491d323a44c08505133123a62838503130d239e10381fe91cb06dc16348e18c36186467048df8c3618644c448dd8aba178c2ba48db881619ca46cc6b90b55235e1d4803f075d234e25989a48adb490c2b648d18bbe171c53548cb81460ae2461c00b11851f5635487d4871b12f41c686c4918f04ec0af45538646154a168c61905a122fe2ea8a8091770bfc2a948b78d561b021c6c513107a1fb41c6487b8dae155c353883310f506460c88574916b1a5c34584a0915f0c8c41c489189660b5243dc83d0d8121e62cf883d0d8921de856853f2305219e25b84c11919218e227869c90b71bf42a645478a8e04da00cc01903b90de61bc921090a70cbc2bc419d84460672417c32f07dd1fde41e86be895f12ec25e84af19391fc630b8619138d1f5625b82d48f2302d43c8434b816a0d2a158c0b5056101be05b806e82a302d40a847d3816205da06ac40f01a9119e354846685b3019416c4073806201ca3e2c6191121087e057821e8f871bf433b4265815e099239fc0b90e7d1e9601393dc8f0b05a40a440e9805e03a22a9c5130aa51dde37f88e48eeb185c4294599829e007c95b80a3180e059c01240e182d20382064c59901911d4e37c882e8e8f03dc42d4211807608420a5c16902951c66206849105891c4e26984a28d9316fc0ca86270eed177634c85b08b171c9402b4565818e00a408692a300ad151e14c813889e7252c150895c89b70a844af442789fe109a245c48b09b6188430f8cec89b7122c6c5862519f9122e30b861b0c3233ba233c4b3086e122a213c5071309100e284846e8603173c18043c186fe01521aaccb90c7632f21a0c0c1045d0ce635d849f04ed0c4e1808cb10bb6289a180c5dd0bb229c2178c30d0616287a16cc049017a48f2158c3910a8610c212ec91d124e0c3448f421382d21d8a0d3c0af07f2069a0f7c69d05e206962b28022833b1bfc339419b8b3a1e12070c0e124f1061e50581bd030d060601c83870ad20c4a0bec6f705121b320a2c50d0dfa0d7a073c16b0571032634586910d2e00d693981ae8037010c04340178c4a15aa005c01701ce002c1bf804b00920dec7a0400b80960124073801700160dfc798400f8a26058a005c1450016005c18080e7033a0b643ea86c906e6032429b804b00920f0400d800f09b2133c7988339066a159c1e68f33006a084c79b40358092012c0268f3503020fd40db81a50092012c0268f35036e060401a80b90ed21dd43ef819b085e083c0be41a5a5ae06941a28878833b0dfc3a341438a1e11ca09fc4ff0872116a084c83d09fe10e43d240e78e26002c063801706e60134024801b001e0b640a184db01ce00bc05781090192119c19a83cd0a26162c0388f4f1eb2) (q (ReplayFast.packedGroup 6 0x15e42b081dc889b1aec2264d138efa19ca686c1dd040507d60e681f499f3384c25984bf182d337e031813098cb0d146ac41e183c20b1a623c33119bd306e18f844908e52fbe314861d179d2376314861d1861221644288dc859b18ac1664109821201ec07b81628f4301ac3d04a019402141c5014bb9812608a246ec5750af61a646e9833490f318ac6038e7f063a0fba2e3c5df0b8e29ea0adc5e30ced04260ad87710c56237408485110a1a3082084c6f10a1a144c33b85b715fa144427d810882b701ec3b88229012e03dc0ad410982122b84710869f10f22ec615282a1155d056e0ad8797049523c63be822891630264114421f8066087a3d0c2ed00451dc6142871e88ff11fc5dc84bf17ad11fe25e8d66878f0f242af8bee859b004c01088f0823b031c086407b80f61bfc08e862b0a22040c9dc86f4843b1a546ee411d80f604740ac874e82f30684517411d8c56237437f82bd0422194c37a869104a20f2c2bc8759004a0b341eb83c726aa2ec40ae811d08fe14dc0bc87710f4222c40ef821c91634a64458447f8d121a4c095847f095e49dc2534bb18eb200949568bb119f202140ed88b09763008400e9279255a028c471cc07004912c625884c111c5219e152886696f3025c7004b49881a0daa332c66516292d0e60882a917312cf634f88788213306c084481190223d4a03dc07b0d32377a03dc62b00f615e2505cd0d16f2344a46dc8db1cfd238e59e8b43097a2d22442c55f0ae901ee31588dd00f5051e15182a5176101ee03d81df00ca010c0a3862b19a20254050865114151ede65c85c9145d051e03d81df27c601ec0ef862b110a1d643db850d0dfa051c3394885808601941958884919b0bac43947b780ca010c4618cdf184201ec3db8c4918f231bc5d88c6718e61a8c28186a70db60a8c46647b780ca010c4618cdf00f6238c62385b70c56319461081df0fb20afc3be8d150ce61bc47108c210d8a20f43d582a501ee1d1c125815d0f6e08cc09d8da7053d311e032804319be077c27380f70e3e092c092869b0d1e21cc175831d0956495c3ec47b78d3e077c5708c0d16562ffc36b8c470f6d369e15481cd1729238e03d81df03b608f46ef48c591c63d9c46290dc9acf13045da4d15a312442c0f0916e94bf345452f46659b420734608407b80f64f8c3324d5f86fa0e4c7d048638d76218a668c5750d32157c2b0824b01de008a442c7d9012a337a332c07b00860194315888519be1994632c31d1bbe21ce11e823f004519963ec80970efa19cc3788cf924f2380a16ac69f1b8a0b52120c24110e5051e33281470de92da60b6813690f71a7c43d48e391c6389a439c2430045051e93a802480f7010c032807b0eb20bb46d380a119a102462a190b280f7010c042809100f601943158c6503fe2da4288831f01f249946af86f50cda15d434b856108de153c1b68d67028e002c4394147828e14ac2094d6786da359c28b84130ef2051e01180a5028e05726b3c36d1186008c2958413238e02940a383469abf00949ea815c96d318ac63281ff0086021410883350042157c0d785750b6e1ffc2a7808505fe30845b44c658032010c0328c6519bf0c7c668c0f91929331630d8c2a992b03cc125823d004531960218085066a00840ee4c478a063312471c1c3036e3dd2432c10304990246315809103fe199c33485750d22157c43286f4812318ac32881dd0146102c0108191056e009419a8665012123062f885748ef323ac3bc88e2917b3e9c8c281bd227d21ce43988bd0b9223022a7c50d0a9d30867158e291929306e6118c37060e31225b4ce25107a1fb45b4813f192e334420f8d2096d3357c6b38cde8e3f03dc12644bb8e3e2da225ac4b51842311c25d8c64896b12d425f84bd183538ae6618d390976360a714c4bf097a32aa084cc7918de308c6248c5d021249c2713d127118a3e3a712c6c51c4338846c14e238a22058a70dce1b224e07047c742698a2609a2710cd03083e330a70fc0db094d387631083429c3706fc0e48f7490531a7c25988289c3302141014bef85da15e2592cb2517dd385e37e8e158a1a1542709cc15097230e2400c43909fe2002708c0d9026121662aa8858972f1aac5cb488580162212309c1cb0766184a707c0970571383687491050c1643fa705c2eb06d9381e20594ae9897174c2ea85cd14551cee21c843718951ce62708738885f1cec2174e05887213fc09d84f789ee145c12c4e0381ee0572400c8010b19173e18585cf1055380604c85349a1b10e421e8d0c9bff31ac1528b069bfb18745834d07896e341a3eac69f0fa937ee2808ce49bf31ae434e81a58ac606926fbc62d06420f9257bc6ab15ed37d62ea8a6886370c6c2394af78aaa186457b4ae3896e12f45714df185fe11d26f2c6191bc937be263868695ef175457b4ded8baa27926f5c361075120260ca88090d8937a605d93689bcf189c30c8ae89bcb1afc404d2171011378e03681f68a3f5024303851e94bf297c6904dcb9b96360268ac50309fa34526b3c41f194d13be35a84d109dd355626886d0960b355430b861d0c322c1255cc6d7248621aa357c6d90dae359a2c8c5570d5e18ec0d0859092bf0c846b446e7881214b2307c6e70c1d25564aa895e942b2ae40ca8a149bc3001c12d4ab1842a2ac26efc0f70495377614293a89bb7) (ReplayFast.packedGroup 6 0x3afe25e834290ab18bc42a4d478c5a1bf46a346778dfe18bc11186769d7b21cc1254ebb8ffa15da75cc30d002d050e19681429d6b1a0490c4dcf8aba179c6e74eb384fe068a44ac36111293ac61768c06929f0a844a74d578a32355a373c1690dcd1a1e223846c88d71324343431f863e0cc42358c9481df08fc077824a9d5f0c845354ead8c6615e2755c4b3086e0c34283845a9d530a945c64df59bea35d2082c1050495200637783e48ecf1b643518800877708b429c822883270f7c6b1414187ee02bc1e984f102821d9c97c81930e6e0eec0028070913713c444d41d78172075a291c53f0a453a9e25b84bd18713a961758368859b00b41c482cc80b30dfc02c4e719ce22a0274ac40b1d293a3e1758e8e9d470af49354ea187f24cc274fc0b100ad3a76320842a85d30dd41744e9b816650ea74cc6530c9d096e207825a9d2f05ac08c420b87fe082a1b5c3f728f905961cf85a302ca0daa74ac04901820292749c0990c9d016605a80589d2302ec32f843085f3102417c459b873239f22cac59b0b293a3e1cb819a90ab18b442a4e8398be12f461f4e33897a2bea637c4bd151d2e466378c0905522e4270dcb8b18d60aa46014901892e123c34e465b9892319c25e8c788677144c1f242cd816a196c45e418d80420634166833a8e230fd42a1837b0861031e0638710917b0f3c71947d1816a0e44218928300ad06260c48202838f4cbc3e881c180120d320ddc1bb220644fc0dc8fa68377071c0e081bb1ecd071e86e81c71ee916be70d88bc8393412c48090a8838b16bc0e281c91d0616bc0e281c91ec93a365b58be105523122742cbed16ea0aa462941c58b5e07140e381bb1ee53a0e0df8f62928f308c15089469d031b6c5e0491b854a246a14ac37d06fe0a5273ec03f00c539ee27184d50a5539e6286873890531aa44144819886e12cc22e43ed8c620fb23b2d21110324832307c6fd0ec90fb6287832b07d9135e28484d70e89086e03280690435106626480ff083113d61da861b0c1e13d273ac2891aa91ed631a92228707188c3da40558b6e0e0c02a41c9838207240e390da8bbb1a3c2ee45498c6215222b9c6310ae539ce317833c919f143c19588cf05b139be2e986a91cd9252e4a88503129539b664e85a49b33174c6cc4e6b8a06266a6fdc94f09fe252a6aecd3d1bf6357269dc0bf011126fe69d89be9cd31b5c30b8dc2888b0c342d2400d888a00326e3c0b51b8d2ae630c8ab888b308440984037806e116217bc5570c76170417b4e6785420aa490682c711cf072c4734e658552398e36d82a1244939860d68e5f8316091a72ec49109d10be617c8c0683eb0a8c0fa47558eaa1fda135c69d0b6a49cc13581ac9cb71b6c1a14e59847a091a72bc633103d3956319857488db143c195846c896312c4011425f8342097a2d7ce550b5e3dc272ace55037a06e487b4e55a1ce070c8984e5393be08545754e5187ea0fe488c41b58a1a052201dc03b0369393e47182ed004936663e284bf1939200e21e8802900f1aac4034d8f882219326c2c6310af529de288847294d7143c23a45b994d6363c5388a830b7229e2535cd8514ee29bc2e08a6a94ef16ec2e68a769b0b17242ea85db1b09363e6cc8d8f0b8a361a6ccc5bf0ba23662726c5d71b1d392e06581409c93102433a4e478d7a17f21dcc59907710d3e17383fb069d3916013805681bb037408c4e418022390214ec2350539390e31687929c83007c19b4db5a26e095c8cc4219817208626d9cdb51b6538fe49d8909034226f271ec55d0bca15d2203c40705e6096a71dc6490c9d0326064857886930dec1a44e398dde07fa08ac115026d38de07f824c9c6b20ec1df4e3387e610b2266c6f90999355635a8d549c6321cc01180eb0491158e2b183650b6138be20483c4894b1a6c34784a49c5b03dc6d8427d84fa068a715c58f0b0646d251bc621146d38a630b861b147101d61fd92c7269e01d2713d273036120161fa847d100938961fd82e70699388629e87d288b30b7c1bb8459062138768d1858f2331097e11a825e891310dc2444175816205d4709d36b00ad382619287509bef08cc29747958f2a016241cc2350552097a3e4c62b064a20e2146ce7f0c5a0a32037c7c903b900be017806e899b1ad42664269810a09a25d1c50f1bed2c9e380885c90d72c9c5d148538c6a214a2d2c61910d50b6631885a4815b05bc16c4073815a01ca1f4c6331c010f9e1f486f307cd371e1c48e0882a305441bf924b021a00240008eea971b1a845c643af86c2134c1d747db8d421f6a6d3c13b24cd345628085869933158c1b444cd899a1b2a442c5071b8d0cd6022833490f3136420148638b823872411c6510cdd15be051864c87db019403583ec8977045c13b44b18482218a0dac0bd011506462bd85750abe0cd2084cc990a06141c640407b896212ea00cc62b00f6042410282250032345419780630c56081428983cd0406077c0c8882310f219b41f8922307960ef401881b4803301ec31581090406207468a856f1b4e0064623456f80f6042468a862b0a2222142b782cd1a19380e30d87d58a0a1f521e4c3c9004938062b08574832306440ee4b43968631e26eed13303723e726d3c62b040634546d381911a19369e315820300d208142b7866d059a4f4437a4d678ac20b3268ac62b0406)))) (q (q (ReplayFast.packedGroup 6 0x1342998779227a06e4880404980961774475800b0142027c0248533050a3d4c29f8fa48097013c02587130bba272a275c4eb0495177642082850015173e21b85ce89d71a6c20140958b82025213fd1df229616148ea400d89d600320f0c2a50552078490640958d4e1772005c09504fe002a2eec6170c761eca005c00b11850de636c8d14827b3cb4836400b80162354025804909ba04f2159cdbb10f1097e26e81c5a4c61a6c1a9400b913221a42fa885f038a027c027804b01ee092c159869b0d1e002c25684b3094e1e9a005c6ab040e1b0c41e825f0ace002c1bc85b716250de6423870d107a1eac45985dd042a082445488c906f2223a2eec8470e1a20f43d588b310e221bc43a886d06f318d4733425f908e1c3441e87ab11660de4438886f10fa097c4364379908e1c3441e87ab1166085410488a911de223c12fc6331ccd071644c885f0d5617d410388691166027c73c88eb097a03dc12582b30d32230400585b70bd6071443e88ed04be228a0e2c6ab116612f436188470e1a20f43d585030eaa07141048379111a22943178e6686f31aac12f88aa838b1aac45986c3108e1c3441e87ab10de21fc43a86db054218b43138e6710d9002e35588b30d8620f43d5800b009e013402481c50bba21bc43e887f05420aa42dd8ef706f23ecc39e90348beb17d444c886911ea1aac45980f70096012409884ad0d86211c3868861058e0aa4455486191660a84455485f8bea23d23aac6250ea917d61448094827b03fc098413585423bda04ac095026a217c02580490be904d646184dd01fe04d204ac09511ea04f447588c31083012c02484e1026d04f609e88c31082012c02484d3026d2106025804910c217d607b812e827b10dc28184bd077e20f43f6813d08b90a067098176812b0a044618bbf0bea025411788b3013e013402582b911e62264441821510812efe4618d55013e0124272854694f336d48334a718dfa19ca2e5c1c31efd16fe796906a8b7b16f42df8d870bae32da2dfc5cb0b7e32c22deca2d14e216f453c43c18d321a3c34a869b0ce216c209ac04902690a561e082951f8d2c465888bb308462efa588c41f084a2f42577c0ff0e9d2b8e28884749507477c8ec860b22e51fce70081b084bf0aa412f87f31e0129be5718aef09662b92384c03d00c5174626782588627139c25791c283eb1c240fa43018602312c1898caf0bbe29ba180c301197e3934541430186020c4c2e88a2c889b1aec25385b30d261a6c22644b18412085458844738d421a8c69340fd8d5203f2225c44b08e5113622684b09e5b3cb4242847b239d3cb68e8847d23b530ee21e8c3a9e5711e482f4f278a1a0572792c4bd148d26464c089911306109c4484a4f896612f45274a1b850a0b4a4f1c3f507f20fcc8f9420f9506278c1078a1a9e47104429a4f2187f2197421842f78d4e0bda2d1c69f27790f1620583c482cb05942d18021035d3c7e0b381ec9deb3bd44ac4f1d8a32327a78dd1ef22ea182c8f54dd19ba248ea788c2f12355066604b816b03324aca786d24d290527e64f789f9097a27aa785c6330be215ec1f48850980f11e423d9066881305a42049279003e301a784c68f0d3216b200dc3eb00360f92236c46d0d2e0b62783c4dd1d5d3c1629d922095731a8455c4f03897a1e0a780c6a70b921b0277fc5e7103d3bf6698861b199d328e65189c89df7186c5e84dd1969216ca28fc3e91ba10ff627883fd0a3d3bd677a896c9df3368c543821518f10a7e3d5829e9def0aa414e4ef58552250a779d17d0cba468a778c95d0a06258a768cbc3097a2f226cfcccd0c2e333a5bacd9f0c323642330c68f0d2a1a6c037414f853a0a6ca4192a72641036e06d8e9681bf037c0a740fd8d562dd2076c0ed01fa008a311c6230cc12c4e3128b12851f1ae41474e95805a3b42388c0b90e2107d630e81f490071404401432789ba0c9a174c3f505d1230631588c09b8307e46e04e4580d63a5218dc50f06351d2e0548e448ac71ae42b144c7898e1d2a431c6a710c5224635188908ab31a8c2ac4eef8c5e34322e7c6190b9d37a61fc8de890571864415489f8a16227a468c5d311a12006055817682ab142c4008550829305a4069815502910db634586990d220db2776c50b0c623bae19183e4850f1bec14347558a0a0c3425e875488d703fc235474589ba1d12773c58d26b60a72772ce01035d189e2dd862706850c9e07e832708e116ae2ae8d8f0b550a66119883281bb037414c846e9dc31c0470a4edf89b2498a3d9c7b30d812c4e2838b1299fb1bf4285854c8bdb17b467e4edd8c32189c56045c58d421a8c649459186461d42048c091233909de2e28590806b00d413b47dd8dee1f72116d27d04590a1e1438edb848e1a3c3674ed98db608d441947dd89aa1f7276bccc3195612dc64f415187ea0542331c6690cc61bd2758c3231b09246675889190542245a758c2a50546251251ac4091d61233602788cc8faf0f4c7db42f185e21f5c51a4007800e0da23ebc7d705e20c1c51342f185e21f5a76acc0707cd3b4e1548c229da30e2c767ce2126d63a7a3cdc3fd0f351a062c386810ad53b3629382589d97189430d8d8c9d8f146c7564ec5808202221b6c00706d93b0e119824a9d8328bc2ea8cb2863f1bcc18f87578eae092a471c87311c61a72147c4d3051d) (q (ReplayFast.packedGroup 6 0x174e7598b870baa27d22e3c5d30b8d2c26314861b16112b6e67a8adb16ad2ea600f885e882b18e420a4adb95b630bc5a28bcc9593140c6e14abf98da187455f49b78a1211aa4c7c98f1592186c567498f8c3a18a4642437d931e14044db405580aa0df41c38fb495b326c4280898895572b642828afa8bb32fe42828bca8ba7174c2ec8cc10bb628ba2efc5df05420a9455545df95860a8c5d645d98ba617642ef8a8495ff15bc15d46839af6318c5c08aff168a2ff22d4c6830b512e6e283898e8d071a0c22d4b8d8a0624222e9cd490ba523e615188f8960f31ac6c68b0718062d160e687648b5b06942d64b0b8fce16dc1e0836510812b2e09582d694ef1b6c36b8aa894c70c742b945ab8b5617246964a4f9b3e188477e4a4b854a0a844ed85db1555286650c85c90b8238a453e4a199432365430d8cf6948712cc6a1433b875a101c6f0833b07ce02640434a198c2e188467a48d191a2338c2838d1894271b5c6cb481f903e34742828cce903f140c6e643a999e20ea22d5ca430b82291a2a6c81f0de61bbc6ad85510b561532481c5071205238e50c8a0f1422238c5094a3d8c660812459ca3d148217044598a6294833c945334a3d8bb617246bb84bd1a59289e3f385b70aee3aec475c55f11d528762e48d9a93a31b5c54049cf939e176c2e48d2d0a0635da4e7c9cf0b82298c2818a42939f299c2818a4693970a8c4ee48f39a16176c447ca4f111d16ae38c85aa8a4b244c2e489ce8997132c2924011802223ca0c8c62b0af615d40c88699008a092a078c0f114ed25fe25e84b319a925ee1928d6892eb35e42e48a6892e734bc2e48a4a92e32f5425b8bd692df3a9c62684b3187923d641784bd1a3d234e469899891e71f9c2db857b0aea0cc428d48ef81a2092a476c5191af123ae2b080ec8d0f132434347b78abe37422e3c5c70f6d238e36b882891ab0a9449348d18a06141466548c9957e0a8c5d448c3896e12f468448b3897a290a43ecb0b054630222ddc5bb14e617246c445bb8b76175453d466f91a219bc468887d144d22ae2818507146522a62808996914b025c6db48a39496175469448999a0e345a447ca3d096e28fa441cded160d1ed61528aa28f4f28742ea8c6a8ef339f40984493892616b42068c988ba73b042ef85d314e51c0e36b8890889b045c22646c98dae3632313ce6b1375171669285db1481152e3d3897488df0bfc6df43e3861a1efa19bc29d1985072e37e81ca853b00a44bf41cb8a161542014c29d15de00a414e81cb16961aac7408bc11966325c6108cab0a061b0c41e833715a2088c37f8a2f0baa005c64587b5010a4b4219bc2a31719072e14e802903961bfc2a541cb853a2d2c3558bc11966325c11a81cb0d3e3a045178cbd0baa155435f883d106610e4653429d90fe00a45a583e31782308c19b829d24ca3b5a14ec2a10a22484441e87ab1b4e0a721f1cb4b178232cc64b83e31845057e042851302bd0f8e150869f1d0232f430c83e3040227442e185d50e421c2c0a743e389fe329a19bc6fd0a9500a6661897f060200a45778b4b005217145e081030a2221fc31384ad08de2b8c19b8e230d260f8c44687032445189e35585110d7e20f43d5878b053917160148bc105422bbc61145658e020b6a0e5c4ad1dc100a64bf8771060200a44be8383128e17147408779107a189c2cf81cb0c3e25ea1c1c6c912e1072e43f85c5192632bc60e8bbb168a0e0c11a81ca805300a425680f7111a3082014c87f056a0c042fe802908ee47748d08125025a04ac863906f1f6640d405885648ef31b043558b4a8c4f20fc41e85c51d02189c2cf8779191e0de463d40298bfa0c044bf887f056a00a48ee84af01ee2232014c0f7005121ce439897090ff21fc4418b2c911b143413a815d04220a06947813080530ad4273853704ea08445a588831f6640d486380b100520a02441c87f1da62e6a43fcbc105522d2a005ce41001521f62e48cac8f4f14044b746278c4e1e9c64148799e263e140f48f6690eb21d41e983cf1ff521d68d383d91ff917762ee83cf07b23c6219bc51108de11d422483370086058a2a5c5111dbe03e426c854b01c20572439c97d096625ca225c0bf0119002e005844a889b002c22640ed801603b2438c00b1e15147e005851e90df002c75e486d80163b1a0d2c00b034921a60058df8863f002c18f48618016238a28dc00b0a35217e0058e3090a3002c66847a180161e82420c00b10e520ae0058c46902f002c64a4241801609022a4c00b0a9107be00581ee902b002c42847d780164c7231fc00b0c7d1c6e005871a8f67002c91f40a580160292011c00b00451e9e312861f190d1de627f850718fd1cf630d88288b5316a433e8dc28e2703dc3c040178a0e0c343aa867b0cfa205400b46f196261fda364c4ff12e90e0e7408ca1183a2b2c5a284ff05520e0a14dc6351c31053e150823505521aac41c8891029e0982100c6ab0b45072e150883d108e1eac386829b058e072c103820112f107d63648195041207d440b466f8baa16ec514463b886e20aa313c6210c4a32ba2fac6d9243d17ae37e866e8bbb1f5c78a45338c6620da050c2850e020b5a04fc6310525002e0058882809f46c489d858f2389013637882da8017002c461404b8d1e1ee2024c4371db1002e00582850092177402580a1013e) (ReplayFast.packedGroup 6 0x25d45208ac90fdd149608986ab0b8e3acc390825f0a4a373c1df8dde8a4b0cec00888910dae0df64e788b31b85044e355833b0022171c34f85250b761fc407f8f070d5e0df4245859f107a3acc36189f908d61bb408945bb8b76149619d88e303de149219dc33b136e0cec00885c71d6616dc35e88290b9216e41b083c11bbd1726008833b0a9a1722414c14f0022172650e8a8486770cec2d5c011141a2a1219dceb30b8e13842db872113a203dc28681c502ba09d408080d91b620cec4578e5701150cee2e384e1002216dc54485ab11221b5c41485c9064615cc77686310f0248a419d49d18022238c0a7890e921b05bc15d4415802216dc3908e570d5e370c00886af0b8e3acc2db869f0cf61aac4f28b93152a2ca420a88d882030ca40808eba8b9328e42e48cf691c7171c454c325144d22460088a7d0b923652390c0110b8e16dc3908eb114311c864578e571619175651c85d519dd171652985d51a99053e2be80110b8e3acc34f85b703de328c72b88af161a17142a688a90bb6274444a85c30e16238c0a789eb148a277c45c8a02829f1a7c2e1870b0e4222444f6814f140922a675985c7002207bc651854d0b8a16dc72b88af172e1abc51b8b0d0d3e170c6e1870b115115362db86b90a9922a645484b31a622d9c6228aeb11722f7a454cb731aa6314457988b917d517362ed85cd14e51fbe69285d5148d171627085b7050a02842e284cb0271171602f83bf0f7104e609b81391d2d0ebe1e082468243048412441ef8b8e3acc2db85c51b9e0efc0f782470496049c1d743bf8fce16dc55341ef8022171c2e288f303de176c45785b71cae2c34454869f077e161c36b890c877f3acc41f83bf242227b20f7c5c70b8a22bc2db8e571b9e004458688a91d661a7c3f389f10d72111c58581ad003a38046ad86eb05fe07bc125843501ca1abc2c387ef08c2267a4f8ceb30022279468585c70b8a22bc2db8e57161a22a43578dc28b8b22a40088eb30fe2176c2e68a6114da17144f884bd13ed1fc6454801114261aac56d86d71482370c56d80110fe129064ba8a41097a1754692497592ea35ca56dc0111b16175453e4aa787820d6c4204aa59c3e1a72487c90f0b82176c4854a899a9e1724529489f8e02227a43eca8910fa2d7a544c4bd096e2d724faca4f097a35ec30d8ce693232e0425e8b66915300442e388e9115227d445785cd0c4d22a64fa85c1133a140c4de46df8dbe1b9421388a9132128de5cd899e93ef1aac73449cd8c2e28da487c90f0b9227324c2ceb3130a27da521c61b19b1284e7598b890baa27da506c5d51b2127e64fc85d514ce12dc52949f99ae612dc6a649f5933e140c4e049e58d521aac5b949858b922e3a4bac5d514cd25ce1f488c9835a111a09cc13901a204da461c3251a091d4634d868f0ce23c22008c5c700221a2c2dd87510022171c75987e70b6e377c11e83c11dde0d6c03f88408283466c8cf908d02823fe244ccbf10a322f9a441c557009121f62598b6e8d171f9c34547a78c4a33323a8c0110b8e1f9c651868b90e20ea4075824a8b23232415282a1154d0b5650987a71b850a3e5ec85071795087662f8503187d03c65df899a81bb230c5218d188103261444c401181ba16dc441821d0c5616442e38883043a00440408ae115422bf406e8eb3051e0b5443e85c913ca0a8c50640118c561f9c704832500221a5c078851a8b231bf42f587c31046104459388f087531a6411e823f102a1d42040c21d110618ac06e85c70b6e144c191859101023bac348833b8d321a2c9d483a909a604b419d488381ba14923e6cb7f097a2d8a3e4c8b917fd1e9e5848ada8cff2c1c5c5428f92ea12f44b9421d8b7603762e38bbb1cf23acc2e38bbb043a499428885b70cfe12b414781031c461e9c01d809701ba04c23d3cae30fb2388a33fcbbb043a14442e387c91d662a240818def01fa19fc361883d0f56255457e87cd1bea220c4fa87a713f2370c45c8d3c95170a8c5d24a89977608744af85c6843b352410e49e79d1a141c5ad8c3705522f4a10ec5c7177639e410e48a391462d4c2838b5e914714142818b4c843b08746fa8503114522fe0cc82d702de12aa10ecbbb043a39e42e34147828e2b1a2e9cb85097a2daa190c247049a0404420421d843a35242e9421d8cfe08746a48afd12aa2e1c19086ab0f9a370a0b5c16f02d6128a3e6c883054627e233fc7711775174e5ab8df4864f0c9c15282a115110c9e58b82a31515087610e85c7115e174c33f8ae705460c9a33fc2a505422a922e9c21d0b8e22bc5c383210f4e2e9c6fa43218d3e174c19089e70f9a0a8c33f88be974f228c25e8ba6843b18b45dd86ff043a488a5fec4271341281e5038934977f141c4c44bbb9a92328a5d6c2a512552e9e3558afd1b86484441e8b071d5218645874ba39dba29346344b879d66386c2ea87a713f20aa44fd4ae793fa17545d349f9941a175460148bf917e3acc35e85d3064218745c58dc30baa27e255ecc8d19f52a964ed85d515492a4e07d884093cf3acc4f385d5164527d675989f493b324cc282893a9207379c573861d1a4522564818904888f1ae444a4327957a17544ee43219d662a4c2ea89d8851f0c841d48ba282271f9c2db844706c20c9c14783c1022621a25abc4bd114527d64fd85d5171522fe36b88bf0d91))) (q (ReplayFast.packedGroup 6 0x16a400886ab08de25bc35f883d0dae1a7c16a88af0a3e312447c85530c3a2afc55b88831531147e2d482d50aa6051a16ac5a900221aac23786d705aa03dc28f88f910e2261228fc6d71872380c61242d58b520044355846f12de1afc42186d501ee147c43889fd10e2004437286bf107a1fb444b843705fe00441258ebb0466179c43d82d490e32074077824b0d3208f440a8eac8a3f22ac077851f00fe017c19480468a3f18cc456851b10e2147c6228a110bce09dc62045a988de16a44fc4a0d984a216460a49f980221aac4b786bf107a1a7c61e8c4d18be10dc2aa892d9db22e922d4c0110d5611bc4b786d713f224b42d48c3f189e23e421b8615149a2816042838c8b53004435f883d10421b5c30c85a911f22ad440489dc925b00444b786bf107620f436b869f0dca24b46ff88ab112227f65d082a3156d24b637186bf107a208449680850c6a30fc6278437071927e6237896f0dae1aac00889f913fa30fc616861b11f127f635f883d0dae18644af88f90faa30924fcc01108de25bc3728c6b0d561afc41e869f0dae20ec4af88911891257e6138b13187111be415846e8fef1fdc6b482ff101e1ea42d2895f12f627de6168c5f189e209462b446f88de31aa4f9cc1f182511be355801108de1efa4f8cab91715268e4d18379020a260a4f0c61b0401219e4338ae883c327840f08a0890cf219c1548bdc8f4f1e9c69148098c3a20224f6c5530031232642082468317179c22388c90316377a4eeca17142227744fe82a311f11a0e62285df0d0525ce2f3897293cb2f0c2118bd693bf0a8439086f117a1234610e89688b27155c0d083450b250b562c888d105a9276e15082a513b527462f880189187230c00c49cf8c5e1bd415a8e1b1d91273636b8be317b20a8410049cb837a45f2006c6ab1cda484441e869f0dae155441982e31076186400686f108a62594100400d8d5639b46f280390aaa186436b88ab040200341be81951539239e4738195156a1bc455948e794221bc4507409591ce02524dacccd0a0a346a4c6c61d0c2e2b0a4c2c61d0c362aca3e4c7c916011a0e36b801115861a0c30e88f892ff185c30d8c3292eb2e7c0e68ab492d300446ff85a292cb0a841528a9a92bb2acc1518b9c839f08d422940cf8de23664609400da42220f43d586ab0d3e04d43b281cf1db2033c00645a98c3224b2183c6290a0e0c1c2d44255886e1aac12a495b886a117a4a4d211107a1fb435586d71cd2080444b8a4290a3207431985750d32214249cc61b16b124ce30e861b151924b62aa8e6d12530bfc13448eb8f7a2cf41508a9e91c714141004467854a247a12ac55710f60d142c9825508cd21466e98850919f24cc1bc893887db0a8449642d9854a2452082c2d907da04123dbcbef1551041647588ce81e703cc14d8ead0d320412076c69b01d919be2ae87b6853b1af414e4017897a005a2dec66f0b7919e605d8f208a9319e4471452387ee148a17bc61705ed0d2605c834882a302c40a8447388e61522415c82b1b7d23662f388d8918717c446144478bce111a487c5290ba111ce2af8a6288931a7c23940db84da036a18dc449063523f63758d0c871b140c1c646818d421a0247cc5031d7d238e36e8eb4831b02dc99340138026063227ac50109e921b625c8e6e86930fd41a44613903a0c7a14dc81d10d909a614d861304d1234e46984bd096e265226dc4db129922ae4548ab505462e7a454c2a505422a72448c555112120ae40d882a912310dc6fb8dd690af18ec56082a3175518ee15282a11551097642b825d1b5e1bc44ae425d8ace1b94152892104ba18ec48f485792b60a9448e482992d20a9449447f18b921bc427947ef97ba0a8462145c98b92256a390cbdf05423112361c2a117a51abe1508be086171afc41e880f0dca1b8c736885710b20c2c1508c248bab31ac2e6c2a11805172615089488b8f264c37889a08b571ae434c85ab108117160088afd15422cf22e0c3430402481a185c30b06122f0a229c69f0aaa1efc229852e8b7731145b38d3115d62d145ef45878b0e327c2598c968b570d942da4587897212fc687457b926a13fc49c414396c2140c5be40ed847a03b40a188408a9b26d4280898c8a4b03f42d1408b8d3e161c2d187330cf61aa4355856b16e1004604580110a4a1dc448745259d66171c2928dcf077e1ee4045410191f223f2045c5250022171c04586330fce16dc72b857b06520404487408b811600442ef85db1496272c4fe45258b9a16aa19dc0f90a2205720f7c9530546249a089c95305422592045c5250b8e044c2e085db067607bc759808b13e51496471833a83df07bc19dc5cd022507be0f785c7067616dc1928d5a882b141c4bf437d915628fc2828a3083df3acc2e3833b0117373c1df808b1bbe07ba19dc5c71152044c2ed80110b8e170419d808b14ea1b5c355837c8677185c53a88af1399053e6998be1189222e4576408b8b8e22a408985db0b8200442e38eb3029e022c53d410187d203bc40a886c8117143407b815d04ea16dc08084e1115e153472b808b01b238b20a7c1130bb617040a78a7a822700440898a131d66004419d81130b8e2614292897b13222e044578b590a0a1052292c33b11c607ba089c52502260cec00885c715b61b5c5ba89750d5616ec07c92651e0e17143ea85d48b77) (q (ReplayFast.packedGroup 6 0x1ce444b4049865a051c00886d7009204240b881c9954208020b8c6ab00221b0441e869f0c3a186c68f8ad5153610dc0abc7650c063b62084c0491762051a024c0f700720cb4355814700221b04423870d107a1eac35e88710c66092c73386990af20bfc00c804902ae042440f8b1108422f220abc6d70d5600442d18949149d0126360883d0fda1b945888bd7112e2f9201cc32d028e1b5c35580110072255400688e9102e09742d1400d92aa1b5c3558011001a1cf44b4400d81ee1aac360883d0dae1a7c2aa824b046600344198437115208041be8af715a61f5457240398072272419680390d5600442e34039865a1aac0a380110d8220f43d586d70d3e03dc01c815702e204d43b2813b02ba13ec10089cd0c36180c0248cd682e31b5c2ec89e11795055e30c85c480731aac0a380110d8220f43d482a100722fe45e58be717e222644014039828e0a8419686ab00221af41858337112600e444189de80731aac0a380110d8220f441081df05423794736803901ee092c11985550d3e1b5c41982e3065a0b040e883b3047a1a6434d871f05fe18bc777821b00fe21040e481570a560ad40ee81ff05fa0d6c1ab87d70ca205c408381250fea1ec422a8e8c83a3074416842c1887e10ec5ea41c981ee051c008824b047a08fc34a835f056a057431780d924f2028c33081ad1cfe07fc336866903920b04541489397ae1bc45e4488385421b94360883b107a1b5c34f89e5084622445e2432d865a0ace07f82b2902f00444aa88d50b45170626c81c489bb00ec708432d865a041426e45a985524eca26ec6ab00220cb4415833b01fe03cc36b84dd0b46187430d891c89bb0cb44158c048663306c6de8331102d0cee07f85c0865b00440a380ff0676137478385a9104a0cb443dc953168a249a405c13b026a300a196c63501fe0c6c287880b065a36f226ec33b01fe004426e86ab00221b5c4128c710b46212630d8cf2904b1b5c35586191cda080417f84fb1b79137607f86ab0d8220f43d485a909ba20644d38989137620944d848198d3e0a7a2d4c6ab0b511ff607f87808677051c00886ab0d8220f43d587fd026a04ec19d47fd8a2203fc3558dbd05fe1efc60147c58d7a265425c88728ef3004436b8bfd04010c962568379064a1de21bcc6ab0d8220fc36b869f0c360de41008505135d1de63bc84c1097233523bccc7d096e32023bac63109c222bc1918eed246a101c9c483aa8ecf3e8c7d4860b1f0916ee2dd850715be2d145e84757842206a410247458e8a35042608c9a8e8b12e4659473d8bb22d14555473b903a229c1238319065221020a3c14712d91ce640c82ff01ca183e3fe8eac845318ac2f8868b0f8608a45bc8266880703fc20186930c1d0cb6196886e8d070bfc14d461385fe03943ab45c1923203ce309881d01e6092c60d83311081154e0088cd324121a0c00886d70aa61702341c0ff0b53044c35f883d101e1efc17f8dbd0a1e251c42c85c888e324642d14325864a1d1423886f31b71154e30c8c6a871b1b0441e87a90d3e03fc26e8f0713ee0a7e761829e85ab23fc4b5827712cd0a7e2aa86d7101e20cc2d284351091051e16a850d0dae1aac00886bd028e0a7c2a980f702ba03640988019071a1e044c685a309fe3172228c31d10810e3600886ab05aa0a7c07b850d02ba036409886bd0032051c2a986d712fe30dc28385a2826303dc286815d02c61384438813100763bb4133816926490a7e3558011053e11441c68cf90d7e20f4407829d0f8a31aa204c62d19fa153c15a840900490e3616a8147053e03dc286815d02761aac00886c1107a203c1c6878104ce2e8c28b876718d628542fb438d80221aac14f86c1107620f436b838d0a0e30b40e78b9c853f051c16a850d0d56004407b815d0276036434185a90e7233e435f8b9f12ea20f411a829e8e73143426c8ae31b621de2341c4e109d631222d4c78108de33e464e845a88df14340b1807f0f023b7c26c889315c5116e5068c3e828f0b5428686ab00221b94360883d0fda1ea4410846f09ee154c2d48cf901ee058c22d814689bf18c426f8d8488b703bc03f829b05fe1cec22d45a98a1a1ce427080f702c6057406c813110e200ec77688af076631dc702877518b1154e62484f78a1a03e426c874502ba2b8c06c83311b62337a237c4f708de12cc629446f8d560044360883d10761b9436b869f18d62244629438d80220b5440787a908de1aac34f838d0966313c2228c26871b0e3436b889118d513de00882d50dca1aac360883d101e1ea42378c3f0d561b0441e855518721b5c34f80f7049608cc61d883288df143476f80f909b210d40ae8ae302760bfc2d284f718ad0e364af8c4e85ab319c16a85a900221aac237896f0dae1af41c685530a0623e473486830e7a0064628473d8c2a1af421b8a0500322632341c6ab0dae23e435e801912fd0e3616a85a900221aac237896f0d7a154c39e863100321a0c042838d086e305c2128c508d071a0c2128dd48e7b0044355846f12de16a416a85530e7a305c20f8c268e7b1afc41e87ed0d7a00644f98885084a30ca2a9c6bd182a00642128c4485ab16a400886ab08de25bc35f883d0d3e0b5461e8c4d086e154c61588af18c2155c49645538aa61b5c39e455380221aac35f883d0fda1b9440c80e510e2147e5458aba85ab) (ReplayFast.packedGroup 6 0x9a60a3803900920374078814e84ab00440a380390092020406e80f10a1612b435586c1107620f43d586d701ee05740e5813b160a04d412a82a50b46377c1198be108a6300a12acaed09662bd2078c713134212cc4d640dd810203fc25684ea810312b435580110d82211c38688430daa20f43d586d7010203742368a6f054a187445c888f04024f4c2a08bd709662f92040c0f101020a7c35580f10102155430c87bf05fe1b0441e882104d2234a078c4ad0d5603fc7578a6b19921d12024c039095a051c02480f104aa0d5c14783250c3a186c68f84b315a90c960a38039009212b412a835701e20a3c3bc8303854a119c2598920851f004407f84d706060a3c30e861b131e12e456a4303854a246c25c8920851f1aac360883f0dae1a7c100854b0972268a12ac04900721aac0a380110d8220f43d586d704aa29bc47a82a51172080420a897084ab03c401c84ad002203fc0e2833b064903c60248039095a1aac0a380110d8220f436b828f05660d5c1818255065e03c2181c80f06050d5e28680f704ea13740ae428f851e020414fca6f15ee223a147c4ad0d560044360883d0d3e03fc147829f0f3d0a3e25681c4809300e41ad84bf0966012425686ab00221b0442186d501ba0d5c14782390c661af44d58873120e3bfc13b89a886b700e402484ad0d56004436088430daa03741ab828f047218cc4cf87c5120a3bfc13b899c86af03dc793827510e2036422c428f8d56004436088430daa037411c84ad0d7a1a2c70b87c5097e21ca06ec2390c661af4257868b1dfe342c447827701b908e607f80f2809300e425686ab00221b0441e880f009208e414789a1060712cc1818982851f03fc2754239809200e4355814700221b0441e87ab01ee1704793813b026a065e5f084b317d9012601c84ad0d56004414784fb00920d6c3cf404980720a3c20a86e5032e12b4355814700221b04423870d01ee01243df82ff15c6223c68585a912e1065e0ef8039095a051c00886bd0c5e0d5c70b8403032e1b8436f41978dae065c1508238832f065c259894c860711144d341978d561b0441e882110761b5c34f8be3130226544cd8905132e15543df9219032e10f41da830302e214ba1abc039095a1aac008828f09f60d5c638835b91d21efc07f8df086af00e41478415095a1aac0a380110d82211c386883d0f5603dc02487bf05fe2b8c7338970851f00e425686ab00221b0441e828f0f3e234c196c69f01fe0a7a147c039095a1aac0a380110d8220f440786d701ee012430c85550f7e168c17f82a115c625c475c8ed080931d1412f8080807300e4024814712562d144ac414f8d560044360883d0f56053a12ac0111a3e119c2d1403980921aac0a380110d82211c386883d0f5600e43198e6712b100e6024832d0d56051c00886c1107a1a7c01c8255051e26b421b89c90aaa3b644ac428f8c6a097635586c1108e1c3441e87ab1cce2f8212ac049065a2ff201cc04900720cb4008825d04aa268414782d18c32185c6c8428f8d561b0441d883d0dae1a7c2d189ad1122044a12ac50b0dfa351c12a8e1b056a273c771812d076d0976024832d00221b5c12a81130473237c10041ff8c3233ca0b8c23903a1012601c87e90092086c01c80f70a1a057402484090f02051c008832d160a07fc0b88b0683ff1aac360883b107a1b5c34f88eb0b4622ac4488dfe8093051c35580110d8220f43d5803901ee14340ae813b026a036413a87e9065a211c38686d70d7a0124098801901de2c340ff86e5140216ec10a89e7058d07fe35586c1107a1fb447585a3115625944428dd481df0064077824b00fe2144437851b0d1e08f414d87970bf60bac2b78b6c8093051c35580110d8220f43d5803901ee14340ae813b026a0cb441d86d700920a3c6ef823308a62f82024c1470d560044360883d0f5600e407b850d02ba04ec09a825d065a1b5c02481ff0b45097630c861b179507fe00885d50de21b0a024c6ab0dae2f8c35785a280730cb40a380110072012412e81ff12320b444a58b45123e140c49242d18d561b0441e86d70b46187448f861d122e248421b815683ff18c435586c1108e1c3442186d5107a1fb43d58e67129607fc73482d102122fb2168cbdf17aa1a2c6a48bb51406164c5ed425d84ba0b44313832f171a140c57b8924865f241457b891e85a31aac00886d705a223546fe85a285a31aac360883b107a1b5c34f86191d520804233889112410976008863504ba1aac36088470e1a20f43d582c19cce252a12ec6ab00221b0441e86d704aa044c2d1899b134e10dc60181578d561a7c0ab42558d561b0441d883d0dae1a7c30c820109e6224426d40498072144c07b80c50092086e3188ddf0d3208fc11e8579063a0cbc01141718dca1aac36088470e1a20ec36b8ddf0466114c0b88b450552394c1634171953a2bdc5014049809200e4389867f00220cb401c87130d561b0441d883d0f561b5c6ef823308a6053a024c011028e0cb401c87130d561b5c02485a30c3219fa024c6ab00221b0441d883d0dae1a7c37188ab1bfe22444754039865a051c36b86ab002200e402488e9043624640b885a2843723a435580110d82211c386883b0e46210c36a883d0fda1eac36b86331cce07fc2d18e690c362f145e18bd10d1635245d98255179907fe27984db0213))))) (q (q (q (ReplayFast.packedGroup 6 0x1efa014c4cf0395003601c800d005200ec02480cf161a1b5c355801108e100ee267850d01ee09d40ae803b050101260068039136e00a40248919164a004436b8ae10401012637e84cf1c2900a6355802900221b0441e87ab0072012431988470e1a399c006804712b1012635580110d8220f44078039001a1b5c4db807f091602040678201009213ca067c9b717f902060068039136e1aac01480110d8220f43d5880f01ee3c9c09d813517c203c4067808081e31aac360883d0f5604ec09a8bd2819f11142ea407f802200e400684cf0dae385c03f8427019e080404081fe819f1aac360883d101e0126024899280ff00e400684cf1c2e26dc00886d717c613cc592820080cb39e400c4047899e03dc0234029805225b2024c4450225011e438888c805300340148011116e03dc793813b107a1ea461b84f9189100a600689b70071003601c86d70022003402380291232012447a88e9040101260088049098220bc10084fb08d5012600880ff08d613ec1008955098e263a014c047001a00e4355801124ca019401486c1107a1eac02480cf010201fc56b40cf95ca22e45eb40498d561b0441e87ab097a0124569807f91723b42014c0470022003401c926500ca1aac0144065915612f428f82a10f69011e00680390dae0044023806500fe23a410086190c2e186c4fa80cf19c2331c34584bf1901033e30d84c1097a31ec3458be280ff004425680ff047211ac3a484fb06f20bfc55c8cf280cb011c00680390d560044360883d1086203c36a806500fe26644c384bf088a25dc4dd89090d1625cc4e08277137901fe25e84f280cb004425680ff04721d2417f87bf0225011e01c800d0d56004493280f700ca1b0441e88470f561c34023807f0c6621c4733847e80ff1aac36088470e1a20ec3d1883d101e1b5c03f88e104020df4067828f01023382067cd1717ae17dc15488e5107101fe25e8146808f019407b803924ca0034150804710e211fa023c06505421aac00886c1107a203c01c807f008e2f242228bf8808f0044360883d101e499468b8cc710b2011c648407f80ca0a8401c9265001a11fc00684bd00ca0a84355803924ca34a4023c01124ca1efc17f889d008d0196006803924ca03dc35e84b510e23a0c355801100ca12f41f18c2a80cb00e493286ab002222b43df82ff008d012636b861b11c500a636b86c100ca20f425e8cc500fd003601c86d70d560044014800d123201244748ae10685012636b86ab002203fc23584fb06f2062c1a1861d110e0c7a006c029009200e436b801124ca003406781c900220124014803924ca0034067819708ee187454d823501e1065e36b861b010208042828ae5168a2f5a067c6bd05420a944b289db1546108c06785de81e3484441e87ab0c3a347c54d82a9026a055c3fa80dd8872085a014c0492422211c386883d0f561b5c3558011005203c431982391cce23a406e83430c36484441e87ab0c66211c3868e6717a503764a885c90846255c34580dc81e300a436b86ab002203c40c588e906861864424418b81fe20941bc8cf281e300a401c9211107a1aac00880f10fe2044a078c6e50dc6077c3948011099203fc3a4881905fe358c4c489bb13620ed490083dd083e1e944bc83a51f9500a601c80492422211c386883d0fda1eac35586bd24ca03dc014863310e2092c7338aa10d323ab417f801901e217147348efa81e303c409f8bb717ea10845e340f193ca1c82014c03924ca1b5c008802901e2122c0e440f1805200e493280490dae1aac008862f01e22a840ff8342828f1b5c5f181c881e34844423870d107a1eac36b86ab0c36020410085051a2e399c44940298072012435580290b99020636b861b0a0e0802024c6d70d56004404089850092303c48c8342809302044c280390dae1aac00892650d7e20f4024834300fe30942828c3c8093004435580810dae00e493289850092277435f88430daa1af44ae80cf0bbe09dc2c8818b08423752067c0190c56134c0c585f10b2206843f991608103020460786d70d56004406783430c3630da067c0810092004401c80cf0b92258c06ec41f128d033e35586bf10861b54345897305a9020601c80490d56004493280f7049621c434c86bf1d5a20f417f87ed010204fc6148c55083e3062040cc3d184a107c60a407f8d3e167c47c85071855019636b8c3d184a186c28285a2809300e436b86ab002201945d1804918be30b42828dff06850126355801100fe303c48c804880ff1aac008926511ce3792032c6ab00220194607804900ca00e40088c6b0d561afc41e87f109920cb2032c0390dae1aac008926500ca01fc10e8c2d0c360d0a03fc0650c3200e493280f70dae1aac00886bf068639b441e84fb05fe203c0628047019e116a032c6ab007200a4635404789a603dc6ef80470d361a3c34c808110dd00a600886bf107a203c371926501ee1af42aa856b05fe377c34d868f0d320c2c01484d30102011c437806900ca024c38a81fc808f01fc02f804681030d642508dd905f9012636b88df068500e63558011028e1b0441e88470f561c3401c84ad0092020428580dd08da03c409887750b0d04c607b827502ba0364098845881e312b423686311cce065a06ec14700720124355801101ba03c412a830304d212cc4d3828f8dae18643df84570b45) (q (ReplayFast.packedGroup 6 0xa400886c1107a1eac006850d01ee057409d8135180200a435580110d8220f43d580f701da14340ae813b026a09d40368717007200340cb40ed805200e400680ed138a2af44df88290d56004436088470e1a20f43d587db0b4629dc0ca81e081db1aac01480110d82211c386883d0f5600e400680f70c7603b460086c916060aa409a920d058e04ec0f385a309f60572076c039001a00a407b86ab00221b0441e87ab029e144c07681610392140c5fd81cf8f1604d20e4c6ab00221b04423870d10ce29120b0c00d007200a431d86ab03921b740b041c980221b0441e87db0b461b6c53b8195141103b607b814f018b144c062831b01da0d4a0cbcaa903ee28220b0c6ab00221b0441e8ea9161d055e4da85070a0633920a7c9550c763574084c011021104fe2a485a2807300e4089c00d13a5042657e820081bb1b6c100408189661e1c084407f901e1fb42b5868508c100e607b87810072003401486ab00221b0441e80f70f563c9c09d8135181900e600686ab00221b0441e87ed0072499403f808119ca333425e9265199a18cc0678cdc810301fc00680290d560044360883d01ee211c38687ab0d7a0204310863310e2399c00c8c0a810301fc31986ab0052004436088470e1a20f43d5800d0102399c5fd408180fe18cc01c9265001a00a435580110d8220f4423870d0fda1eac2828081097a399c0678bf281030044040407f801a33fc01c9265001a00a435580110d8220f4407883f01ba35c468d8625061a141c03f40dd801a03743128d8c81bb141401c9265001a1aac00880dd097a020206ec50500720034355801101ba4994355801117ba1fbc72d4039801a00a401c8113029e3394281813e829f00e428381130d560044360883d0fda00340a78d45096604220a7c5070052003409fc4bd0c661aac00886c1108e1c3441e87ed0f5604247338be88227003467f86ab00221b0441e87ed007200340898d451d5635c2089c6ab002203763aa8d8c8073003401c82391a6500e63558011001a00e468d8ccd0f4e1414040cbdd0fde1b6c2d1407f9ae21a041508bfa8073144407c8029001a33fc7658dbd05fe00e42828d7c80731aac00886c1107a203c41f8d8d0d020a84606402998e6003600886d70072003403f808101ba1a1c089814f0052185c5d6820109fe26e2014c02913aa044e006818b01bb020401486ab00fe0044360883b0dae2c1406e8113175a08044e481cf12b1044e006803901ba10644d040dd801a00e428980f702e200e403f86ab00221b0441e80290102499458287ab0dae053c5d888f90f91020601486ab00fe004436088470e1a20f43f687ab001a00e435e863501021a1c06e80f1103a039407d80eb1cce146c239829b05fe0c741918841048e17ec09586b902263b3415a8be11bf6248c4304113929611fc09f84f31cd22f7a06ec081001a021607b80f08103003401c802900fe004404082d10d561b0441d8419010a268436b85a31392114c11a8dfa810b0a844ac4081801a1aac03f8011010900a603f8011001a00e423b80810d0e044c0ab89190052058448f8b010d561b0441d87a3107a1b5c25e88f901ba245a0b0c6ab0d8220f43d586d70c3a22e44a5820082af00340c5808081bb0aa406e41138072003404086870c5a1aac03f80110d82211c386883d0fda1eac35e89ed02261a2c078881d01f603ac733829b063a2104123812b039611fc4a5813e81bb1eac3558235026a055c06e826082271a1c316825c810301fc00680390dae1aac0088081022600a448c841902c2168c30c861d120638cc43d41618d561b0441e87ab10761b5c313894b046a22e4229891e8227020408980f700720034014851300fe020435580110d8220f43d586d702c207246ff88f9032d072631686ab0d8220ec41e8821101e1b5c34f85550f7e17dc17f830f060a092c11983e508a620cc1d985a31d5210ec15081d0832f2fe445c8afa82c300e49328081029d044e30c8dfc8103003401c8029002200e4006807f02c218b435586c1108e1c3441e87ab08320b0408980810c322722040c6ab0d8220f43d588470e1a18b420c82c10101044e00886d709e6065c2d140818d561b5c10082a10226253c4a88439097a02020cbc6191a51058635580858d8220f43d58513010a012407b880b02c101fe4b6807f001a062e289814781ee031410d407f80fe00e40068419028e24645d186d70d56004436085a3107631ac6248453046a25120a3c00d0072144c07b814702e3057448787971bbd051e03f8ba30072003420c86d70d5600440a389dd15ee2b1a0a3cba311a101fe01c800d08321aac00886bd0e2601fc40e80f101ca03ec07584730a360a6c17f831d1082091c191812b028e3b340e585fb056a1b0435c883d10c21fb421a8c4908be118425f8382828f1aac35e8ef1096a1afc41e87ed027e3122078c635049603c434c93f8827f039407d80eb0d06118a078c81d049621bc34c8852819f1e0c309813e80ff00e4006807f002231ac35586c1107a208440784190c6a312428581df0dae1a7c2aa87bf0bee0bfc187830507ca0ecc06788331db205c2067c43918b901fe01c800d0e2601fa040c69f0d7e020441e407f802201fc63586ab0d8220f420c86bd0d3e196c20c8ef1010210e44b040818aaa1b5c14c8dd680ff106462440499176) (ReplayFast.packedGroup 6 0x3482037c2850df6025414286b3121a4d5c326806f0f721a6c34a86990cc209ac27482cb1e3a329a037d3570c9a243414286b30e9e03ac07d812904a20aec04d81a5018a13a41b482f500de0b2c2128d571ad50316913826a812b2b2c126404b850a0254025884a812b17e437d828505b600a412688a70c6601ec1108ec501173444686408395f21dba040cd8f04d501261c490b4808f46dc8a08585239500ee5b28a45034234aa01cc28502720282014c2db045a0b5a007c0f908dd0036007800d1729003e0068049001e00e42bd400f801a031401480810092003c36b8011007200ec041804702ae36940674047899e1b5c35e881d01e201ec07280eb01f6091408982b508e60a6c76680cf0bf60bfc727861710d22d9c023895a810700a401d800f0c6200e400680c50dae004445783231b8a48d404181570129020e078808301d60a6a023cb67097e2d1a01dc03b001a0314045803900921b5c0088113019d00ee00680c5011600e4040800f0dae004434f803b02ae168c5cb8dc516722a5c46c86390c2100ee00680c5011600e4040800f0dae00444b98dc501e500e60148081001e011c01c803a819f2cf45b584bf1695031635e8029001e0194006894281030314024800d0af60202062c081001a031427f8b7a818b004404084fb001e00a409884ad09c203dc0b1815d0d8a211c38688430e3a1af43f480ef018a012429b800d16622d9c0678a8e818b0204024800f0052003435e8229003215ea040c0ed0092003c36b800d002202040ab80c51b4a1492062c011001a00a4007804901da02041148935018a187448a40c582ae1b5c08280c5167d04160ab8702810324d449b86a9010103ce08985a281db003c01486d7001a004435e850d01ee04c40ae81630fd212b4270801901de36941938b3c819f188c0fd863d01721eb2062c4bf1679022e30b8938801f0034014800f011603142bd84fb01ee05c2062c00d0052003c045857b001a2e2c0078029001a022c00880f70dae03f4360883b049608cc2298b6a811713ec37086e500221a7c26c89b701fe11d417f85c1127a169439988cf1e0e24c44368936801f01240068011011603145c586d7001a1a7c30c85890462250c38980f7001e2a5c4fd8de316710316008800d00920314045c0cf01162daa067cb3905422caa062c1130e260c9a045c9f117160c345ad4049856600a6045804909f600a40068105028e281a045c029001a033c008800d0052012404580c5028603b42818a91101227ba076ca8f101227aa062c011001a00a4024808b018a24f448a880911f5031607f80c48117022c067c5d3083203fc7839206811713ec362808b107a03fc3fe880f127a169417f8dbc81171b1441e8821101e1b8450381430aaa24a42d2407b81e22074453824701f61142024c029001a1b5c00886bd009204140458327019e01ec45787cd0d4e168c30e80ec819f003400880290092022c19386d7167a18740c589148117041435e80f101ca03dc07580fb05360bfc191807b0d8a20f43f68463126901260678049001a1b5c008808b029e1864084408b8092003436b80110115033e0248029001a1b5c008841901fe3c1c903808b967a18645c54049805200340088327011605cc06781130c6a281433e8049166e0a8459140cf96620a8458e408b805210643fe808a812b36942d14029801a00a404a88a31056276204ac0f3012a00342e940958022003401480f3012a1b5c59e86c50c2a186c41e8b4d0fda033c5a8409581e600a400686bd02c221f403d818502ae18cc345897313221f3404a82f6830b0c9c07b887082c30044362800d02c205ce59a82a1164105860068113107a1fb40798029001a0c9c319816105422c740678b1e82c300a4006832701ee1af44388b2f0032307a079c0f30052003436b801102c203fc11c89330b462cf433e8525098e05cc59d84c116a505ce49d869f09823c145a041618dae1af44bd9265240e2cf430b861b11862d62079c029001a03cc11c815681e7003407c80f3064d00a600680291b522dda076cc6f152100a636b800d01da00440148b3d0ba6004400680290dae03b459e84ad01fe14943a482ff13e1055e16c892e805300a4006811387da2ce2045c00d07da00446d7838d0aa500a60148011001a03dc07686d7167a174c59e84ad24ca2b8c17f808a8053004400680290542044c58e8b211646005c58d414f94ae2d82089c0f70a2236f417f9265001a004407e87bf171500a65978029166d04262e98b3c81db186430d8b5480532cd400b8b3124ca2ccc6d784b70fee39b41848b2c801b00344e980ed031600a408980ed001a1aac00881090d8220f43d5854d09f603dc0e7814f179e141c5ee41099862140462d40398a16051a014c0ed005200340c589d2805300e45708039001a00a4414810880531aac01480110d8220f43f687ab022603b401c800d0d7a143407b803b029e05741ab813b095a138409a8019161a055c15287bd1d022f741838bce82af2b745748af1110a2b3a0a7c81309ed044e00689d3001a03b4089818b1056055a089c039001a215c076811303161aac00886c1108e1c3441d87a3107a1eac57e82010f6e20bc154920d10720b24163818502e6079c9c1841715b9044e01c800d10ae03b43558011158236ac2d1818b11b903b608980ed0d56))) (q (ReplayFast.packedGroup 6 0x93402682850446020402a8ceb00060d941b387e7048e073c76a404d8102015414280c5013e09342fd875d0fce0a141238699039e15cc07d804d01d9027e3f38285013e0932062c285049a015404087e7013e17ec3ae82850006091c0e8823f047a073c23980fb10be0c0406d836307ce37043278a811e360e24082409f8102000c1b282851526091a040c285013e1bfc16d809f0dfe0a141118003049a091c34d868f01020b5c45f80f2813f1f9c04f85fb00aa0a14001824d048e1a6c347823f1c4e11cc062808081e74d5c29840c5866e0c042fd81bb03c603145428a81084a372a062d1fd06fe3f6a04fc285013e091c00186b907821a6437f82db05ae199c062409f80aa0a1412383c1013e17f2076c3e50dde18d407982da80ab09f4001926100a902060e484aa80ab020402a8aef0bf60a1412381d10fce1a640a785330aee040408488cd01d90206142824d03a62bbc1428003048e02046ad8185066902060018285048e03ec04083650fce2102040c15700060a1402a86b903a6091c34d867101f634ec11e855d0b6a02042b88d0d1b5a1932040c2470d36157445086ef01020b5a0e9c055050a17f40a781d1848e06ec11e81ac82af0a140ab824c820323a47408a21145a289425e810082af01540ab85fb050a091c34d868f1c4e16bc0a788370dde0b6a0a7c14f066d055e02a828501f6091c11e8157048e1a6434d80030d720d94169826b01031ae46c780810393047c250418586ca0f0202ac00324c209f402a4075894a091a02ac285049a01540e482230fce2bbc22586ff050a000c15e8515104e14e43318337066619ac03a8497091e03ec07586710b5a16f40dd818480ab072457786ff0a2a209c29c8337066619ac02a41cf821223320e4c6ff06a106d612586991ca9069629485270e35033e0678a7e832f165c4804075832e0e3c03a4101945a28a450f8a2b0202218a0ccc38906fe4632040c6b9010212aa0cbc075070a0e447de4173863e0cc20a7c14f083e109451c414f94ce108451940db853a28b2001c7710005025613e82ba80eb01d41c383891fa9022e65f8c89084632a2001caef000502263158b4e810f3dd41bf913680eb47b41c98fb8807300e44f48f6d037a43d201cd12f0b964392001c2850112000c142803900ea03ec13e82470d1e08f40be86991bb61a5437f82bd0eee0b6c0a78227035a139c04381bb1a8e0ccc17881730b7a2eec48840758dfe0a1406d82d6809313a43ff4003850a022414280390dfe0b6c142803904fa0934123823f0d2a19ac29c8095026e0a141268247047e09f434a80390cd614e404a80fb044e088c0439299047a06b433387e710be000c37f8653057a139c56585450a6e351c03a9357051a012419b8a2f0bc60dbc0cb808b03723ce47d28fa11e8e3c4c7d183d31135022e70690fd220a163c65a404980920bac0cb808b034a0664408408b81162a020d2c1b906fe43f20cbd0a32282065c7f84075850a1bfc16b813700ea139a04ace970ff1012609b84e70a6e01242ee809503333ea4789819787f200ea04acf0f1ec20fe405786b680930254024838910ea469c8d683ff04c502561c48ffa80eb16640b381b50a7100ee05592b880070a1401c86ff012a17a42f7827d048e0934143869b0d2a1a3c11f823d0fce039407d84ad1596047c71380230eee0b6c3308f1f044e19ac33380870a7213ec0d28197197a0b7404182ff06660bb41e6800300ea00ec23187eb0e46066440881c91e723e147898f471ece032c0e941c9837239441318fec833329445328a7514b210dc28c926e80eb43748518ff11eea448489b80b103d201d20cbc1a503322b44517890d03920bb40cb41c9839221e40dc90fb213a39447f683d904c5072686e8ff103d244820d2d35706dd066604182ed109e383440880b90ece514c1bf8725236e0b3c8d74197825e0b2a0c5d19f20c6095c89e41718e1209320a3c147085105863808028807300e44e9413987de39fa03dc5a1000d00e601c804b850a022201cc07b050a091c11e81a30096004435e81ad03760c4c01c84ad027214cc04f81708273012c14281a300f60a74142824d01f6091c11e81a300221af415e8139035a05840dd83331a7606161788173a196400c0f28fbc82730a142b28a1b09ce04e20b0c285048e1a540d180110d7a0c4c38080a10526484c28581f10132390c3a8836f01d9027e142824d01f6091c11e816081171d9c70688110172278c01592e880f70a14123824d01f6068c0258e4700f6159434a8701013e022c0144171912a05c447d407b850a068c35e84e702720b4c16b86ef00f5053e09c814f05a505c63558b0d00221b5c08083428113068c126803d00c6025c06082bb143501ee12680fb048e08f40d18547029e025c03d80891a19058626f831d02af1f9c42f414f826e06642a3412f994e3c7465540db8492036c097414787120dfc8a641439f220dd47c9413186aa3302089c0b102f5015602a82948213011412641059f9e3e2c3058fda81e718dc66d83e681df106c1ba844081db357c076408381062222076cfa706fe46d2067ca3b076a2972025c04b012a275a045cd3b050a229c319808a812b0a1438084e31db5012e0258cc31b0610946d1406f883e3402025c28704fa012c0378285109a1794256886b1b0232ac6a58d750b9e) (q (ReplayFast.packedGroup 6 0x66c0cf91410cba00a20cfd13d227202fc05e8f75033e01667ba88c500b243720cfc3f7023a029c392872f259e1904a6484310afa194c749419b87ee04740538099033610ac1e68e7e832f001474f4193a27a0fdc0c98ff1017e449c0cb819ba146075c3ef4197823a029c21886791d22194c8a0913f0b3a3a4a0c9d13d07ee047405393270fbe065c215411d823a44ec1bd9137071e44fc1c291351d1e45041fc90a30a86029c3d6411d8326047489f8393070e3dd489a80c1017a1c648938ff1214644f432f853f07ee029c35b8197879a0f4c0bcc3c3227104760c98099023a1674328411d8326029c04c80931d1645040cd913d02f244d413c82c5032e11dc24c9051214614fc08e9023008a16aa08ec1eb023905e60cd913d07f2029c1c48f75018202f48938ff1214619741ec81790a7e10ba0cdc3f903260dcc05387191cba44d489c8389079e3dd405e90a31fe24fbc0bc4193810e00be0179136830702641e683d30cea44e20bcc0e90252408a017c0bd1fe2428c060912707ea04a4811802f031a1cc2017c02f21b901ce03990dc82231f7c3b480b30a8605ec10a82b0811f0a248be407d8dee20c2034c3910f2100c63488e55011e4f9404286950d221a2434983cd0c66077c0988323063a1d5c1dc83cb00d208141de87ff006252fc0d384a880d34f941e88069079a077c0c9807d03f2009422183d707e602ec0db8de90952066c31f844109060b9c73b879a811f1a4442980850c66077c101808f055e064c0d480250ffe0f5422183cb04de0a9c088818307e63ba43059382827b3adc73141318af21bac34e40efa33e466423c919c81bb23145434077a6ce1d2a024c13d0b7d008632c842c803f1db4981948308ee14aa00ac0150442012400f82290049007e00a801f004233c43d080ee809300541108021009206b403b8aff0ade1e4c703802480ef0f443488689004212a4098857d0b6a0cfc17984ed0ffe07741eb820b07a9012600a822104a2037400a8221004206b41e8807713fe01241134077802a088401080dd0b6e06b41e886910d1205e49d381dd0ffe01dc1db83d519e213b443f82970b621614111828b039a2b320bcc0dd002a08841eb81bf145d01262db86910d12067c0df85630b6201241eb40dd81ba0054110821d066e0dc42f48b4b002a088401081b107a205e465c422980060ad2113cb1913fe06845de42218422018c04c927d00a9087610e801912f9087634486e90bde1b2c1b8812d0d9907c626a81f083571acc0d5421b8d6605f62f4817c842f1a6c934420f8162016a100c62b0af206a433941ff87f64cc20fec2a517ed07ee7d284f11e8d07de24d874283e31ad436841ef8b3a1f020f4c3f3079e1d020e0d2f1259e121420081c11ac104f6603813c83cf025c11741e58df2484a0d5c5e50d99022e0458814806b1a5c348855f0d76090401a8022811706bc04541878c662d3a045c6bb0115050695988b10a69032622381ab0bce0d846f588d7089a2052009c62b1dca032400981ae822f155c27a40fd89ca000a045c243097501be0458d7f00de32fa050c1411b3902560518650802300343b88011001901fe8e9858f229100460088017000601fc33e86ab01fa0e9c2bd8b6b113e174c362883d0fda025422e407f95de01fc360883d13861fb44d089b91e060256072874e80ff005c44f8002802f3acc00b800c809b08ec1df402981720daa00bc0110ee22bbc01480a1012a301413e874f01ca26844c98625022e005c186804d0ba629a403f883d100d028604f89c8805300a41428776812b000c05084e1012a05bc12c40fb80061d3c3dc80fb077d00a613e8028822f005c37886ab170900a63f3874f01ee00a201ac117006906160c381851ed107867058d630825074e2f38d5a827f43e489981b722f90376001800c813f027c06e8003050a1cea06eceb30019027e04f87470e3e0a14006409f9d661f9c0148631001a000c1918285114100a6014800d0022074c4aa891301ba04fc04f41d383a6256209fcaef17f9027e09f86db0b4619ec355809f032a2a5a09fcb2b155e1aac0ca813e81bb25540f78ad9180603745c54029801a000c3dc8285047a08fc1d48815005222820e9c2a3125500a6377802883a3377487c41cfa24a43b40dc8f8c839317c4682415782ae083a0ccc62b0be21f0a0c2c1871ef606dc7c94157896231d4258815682d703ac07d802282c31f646df4157841a2b120a7ce590361050e0cc81428283319466140598056016209cc77d14e1045665d8c89076a3292080c2a10b3e170c3dd870b1ccd03ce08080f282132da42a34105a0ba4234065814082030a8c1528bae81e72ab41508ac481db160c2c0914281b72ffc63382a9170903161bd83911f91022e902808a813f1a842b6404d9a6e12f46c0404b8c5615e2001c04b0ee20a140018695048d000e04f804d050a000c2678114813f01341428565013e1f9c113804d0e020a1400182d7099e04dc76682aa813f013438080c524260a1412380030ea6027c04080db114e207426781cf02d6025206dc2850bfa0c0419981d11e21031614281610099027e050804c810313143bd404d850a094402640558dda1bac0128e4f02710136001926104fa013437f828505b60a14126804d044633ac04f80810eba1f9c02a8285048e073c1f3409f850a) (ReplayFast.packedGroup 6 0x4bc49ec879b0d621222037c04302523dd40749135005a02c402b872500520704089403b808604a47ba802901d244d401d82651fe100ee01d80051d16054c0ac806f198204a405c8f751b8e1c94395860102ee1074993406f90aa0cf2014c04301d244d407f84e70252428c7ba806f0ca6063401680b100ae1cbc32080290e7e44f2037c0e9226a010c07f81291eea00b485180b1023e41442738477095a297c072818d00ae1c9439392f10bfe043c0868009019a04742b3868d062a0f3422e8705108a4844037418d808603a401d9134823b17f4180913e808703fc0218c212275010e08e852b0d7a44ec074913508ee0e140218f751b8e1cac30284c30307150c851411d8d7a001489e811d03061c247ba4183a27644f423b80e9226a00b41c590a30a7a1ebc74f411da27603a489a811d1eea0e2c097411d81d244d408d905108f60e1464f40e981d244ec039913706f6428c2a18caa81d303fc07490a3023e41440948f7509ce01cc89b8151090a044e73d913c822318ac2f789c70dee10440d5882281d301cc89b847701d204a47ba811f0336428a074c47700e644dc89d80e91eea04441e690a307ea0e041a487e326524d9c0cb834c822301cc89b838101fe0cd417691391c4a1f3c3008219214503a6022800500c501ce3f3804500e502f63958513000a3a2c86e8e9b0776449a039c2eb1191016673e813680870014384403fa26e0b84274913880770e24010c1291ee900160108ff1017a3dd405f8005227a428c1fb811d014e2314973820e8043001489e90a30a7e0fdc08e80a7004210ac01b87e480430f640c19134800b2de423b8005226a00847ba8dc70e4a1cac967860105d244dc248913b2146150c3e94021800a44d405380bd00423fc48519137092244ec2a1821f0e6e00de3008176805f084c8414021800a44d405e8ff100660f6423b82e90f964d3c02c4005805e0fe41fa9141226e3a3c38c849f22760014138802122660474060839905a621fa010d0a31eea150c010872b0c021f4a010cf75023a1d2c1078ff1017e16ba002c02f07ea44dc24f90510e3244ec05380051eea008485193030a861db40bd8eb31d4500be01b913b092200bc7ba8029214500de01b803b000b12b4002868f0d36024c01f8043094e0bac120927c8087010c002403b806e00147ba803b20a2010e136927c8077428c01093030eda0862010d0a308ee0474053810f021a093c00082b5057a008201bd0a3226611dc08e80a7006e44ec2488495226e071c828403780863dd40609127058600dc7f885430075010e01b8ff1023a029c01392e71d3d00de05e80bf1eea449c85182c3005244ec088834a805312440cf91368043150ca348e9e800b00a401b8ff100e644d407480051d160fe41fa83f3228244dc89c849b093a0f7c17d400581d200dc7f88073226a010c010913b000a3dd48518543017e449c014811d014e3a2c0898e9f0fa21cbc329865d0cbe19048a0913f0856078c1e682ef0b29044e0028f7500564372088c18d022103a65bc802880e7008489d80051eea00dc7f890a30a8602fc8938029023a0bfc0398dc70e561cbc30086410cf207a48a0913905e6044c15e82c32266383c19c84e903aa16741d84037806e428a03dc3f3227100de0028f75004e00a408e8e9f0e4e4d3c01b9135034e01ea01bc0051eea009c08e8e9f0e4e4d3c10f4005817a3fc40029135004244ec851821f0e6e180410c4005800a44dc06091270052047404c8e8b05d60e645a4836903ee126c89f80e30cbe195c6604005817a3fc4010913b005200dc89a81a707ea428c05e8ff1004244ec08e83490fc61f84994934f01d2408c02c8005069a030e23e80778236414202cc0bd00f63fc201bd0a3017a3fc41ec83490fc64ca43e38805006e414408d902280430164010802e80b3016401091370052428c7f88f7507ea04740538077033e1f8c1329135018610ac0d3c3cd07a6064e724913880f7029c0384059804244dc05e80bf00b200a4010913700e644d41fa811d014e1c94397864100f610b421883cd0325067e23b84950337054482841938a6e4b3c08e80990cea44e445284771c4901ee9678029004202f40399135017e449c7ba91371d16194c32e865f228244fc1d081e30afa1654a6484650eb244e2039c0bd1eea44dc08e80a7005a015c9b383f5014e4cc2010c029023a02647458719092244d4039913f00423fc405e80bf1eea16bc893827b0cbe1cb416686092272101c2be85e10ad24372010ce8b013200a4039913f0e3244d4248811d014e0f6403d912701823dd40d380212282064c20391391d3222f2010c3f90041064e89a83d9005204740538e8b01c60be489c83f30856030e29b88a480f700a40368e8b013201cc89f8491023a081c32f807b073a030a03dc789000e33042d3865680e712441cd807b0f1100a689e80290a7e428a014d13d032644dc0cd8ff100520fdc08e81ad1eea0304893819f0fc61f8499486ad269e01cc89c82e707a638943cd848521064a3c828407380e60f341ec83c505da44d20cfc11d014e02640cf41ad87ee0474053809900ee1f8c0cfc42b079a0f4c1ec91390cea44d2014d1410052449c060819e834f1f8c03bc11d00ed067e7ba90a3023a075c392874a8053047432e80292145066e0c99137227a047405f91272146)))) (q (q (ReplayFast.packedGroup 6 0x1d2c7ba811b20a211f4004401f87be3b1200bc027226e007c010913b06f60fd40008537006e3dd405a8029008a10ac7f89139079a1d2c3958605002e130c23c8e2f227900de0138036803f008489d837b07ea008c00282ed227200ec3f180451eea39f418b90a30522007c1a44045800214dc05a8029003e10aa01dc02122760dec01180010a6e4ca49b38e2501863dd43a590a300ae3fc2013c02700763dd2013c0451fe2008489d83910e961cac30080010a6e009a022c021227600ec7ba80b5072201ac014403b808a00141cc80628053008c0028ec5004244ec0008537016a0e440144021807600840399134807700040948f750a6e44dc028808707ea02d4017913508d201641e6803a80b300bc89a80b50046000429b800505220cd47f882ed0e9644e439783d31d3901462708000805f008c0008537007e371c94187408047000429b90a3004644d405c81770eda4d9c6e38f75005e04a489d402f800200bc0119135214614dc05c81770eda4d9c6e38f750ee61904994838500a244dc06182e880a301441e1842b079e44e2028c3f302f100be01190a3000214dc05c81770ee619041e6802f227605541a48cf1226d00be01191350043428c0008537017205dc3b693671b8e0082011d0a3000214dc05c81770eda4d9c01180511eea021c0174051804600de89b83f52146000429b80b9025244ec1bd805a80470014011859b1ee9008e85180010a6e02e40bb876d26ce008c0174029879a0f7c03d842a8047014417580231fe2428c0a980010a6e02e40bb860106e601641c886ef227611a419a815f0179008e0008537004644d40148f75214601b48418067006e021c1758320806f02a43a580370e5501b603680010a1a231a02cc50d0aa2217438c80868053428c0008023226a00a40028129227614dc12c8059226e0dec1fa805b80ee05dc23e80090ed101661cc814d00b1008e01180298156428a013c8012145008e0118737043d008e00085370c0205dc8514001804644ec0c18000803f0f4c7f84001803e44d4011913b00520dcc85180b900020e641d2811b226e44fc828847d07ea00243b487df02f61c4474882bd0ca60d048934009a59e4bc41a68009021900068518001227a007c89a802906e63dd407b8057004e3fc202bc0b9000a3b141e683df22720fcc01dc06b0855009e05c80270e961c9c9a780710f3a0f340c94001804644ec01483730002414408d8f75016a428c71080570ed90006011913b003e44d4014837308f600ec7ba805b25e2043485180011d9d00ee00f913500520dcc1cc91370076428a02dc47b06e601bc02d9137072e44fa02dc0b507ee14ec39287df0ff6016c21885db098501be05a924f0382162a035c7e300af4d9c017d4ad21b9007e011913b003e44f4851802f20a2046c74a8f74805f14ec23d8523017219543b98176803f428c17f80230052007c828816d02360eac2069250803f007c017801f007e00a402b8f75004644ec2a180b906e603fc03584772906010c3ad91370c82191c1cf83610866130c89f8653116501ae03580232276150c4008ff1017205ec00f803f0052015c7ba810706e603fc06687e3069210ac219913707f20fcc329839f228244e489f80ad080e23cc138806f0bda2e0a066c01f00d6008c89d854310023fc405c817b00ae3dd40149329260620149ec9137081a0e7c085806fa27e001476282ff22660aa486e8d850ad22fe2035c01f007e00a402b8f75020e008c89d854301720dcc002876d0ee64ca49818641100a10ac219913707f20fcc329839f228244e489f806b05e6197c31f912704e239140b481e72106520c23b80fb04b5007e011913b04321dac9a7821f1fe2054c00f908280af041c011802b80a204da011c029095a134c094811f21463dd4828802b226e0e541cd9135227e01bc89e80570046420a037cdc70e56180405c853f02ed015e20681690a59008e6e387270bfe1c9497887e7005a44dc05c80051d0e3a2474580cb29064f6435881d7264e44f41fc83f3228244e431f80d505e644cc12980570a3a05fc01180f521ba00fc0c0405785c60b94383402ba146047c82881291eea02e401484d306e603fc52f8e8702a21214240913d00ae0e84066908300de1cd43b0802b1fe2009c3d2807107b605d4725879d054a17d2015c1291eea428c08f9051017200a42698151090a44f402b83a1019a420c1b980cb227e0bfc240848709ca12b407f8e871d1206ec1078725259e4bc49ec90dd0056037c89c83df1c91037e52f82e7069e1e542bf82370ab214bc71a8a4880df01bc7ba40cd9eea00a41b986e7227207fc037d3670376016a02bc11f20a2428c0948f7502a2121489e83f5067e02e401484d3000a3a1c7449135075a00b46e382df04e616dc392872726ce4bc41328ff100ae420c0a981490dce34fc1418ec480af054424084870172032c9ec851d046e156c75082ac80873c34174403b817214fc0e092c28053428c01d8043031a00a2021c0e9226a00fe00283cd1d8a0f647f840298086047c828802909aa327c074913508ee015c16f803e80af03fc021847702523dd40749135005a02c402b87270bfe1c9401d84ad14be0394188843708ba1fac391806f226e13a489c80cd2106037c097913708ee12b4745913d09121e340a586a501c6491c24940cd8e1e) (q (ReplayFast.packedGroup 6 0xd6022802a804b000c012402f80061bcc375802b1aca009611580351d66000c015887f004900ae0158cc31d660a72006c00d005d00c654381951b2500be1f481b50aea157c0b540198092354402a827e801b0064319800d0062080c0c7802f01e204ac123402f806218cc00680890bc6006410281a9031200bc04285f10bde015c009809f1d662d0c15a8c2122163ec48a381b9122100c60068eee805f0064319850f06560fba006ceb30be2084400c80310c660034336848d009500362f181b30bde015c0068019002617c401780dd025603c2017c00d08da308401c8a8680333acc11c8d67003219b40ee8e388033004c2f785f1003208e46b3804b005e089414888fd0a2a0d7a017c6330096015c2f7802f0bc6027c2f88019036628f41488e0f16862a1c02c90df00a244a202ccd9d03422502025c04b0abe061c40e816b0c1d015e00185f10ced0156076807e80a70afc02a405183863dda026c8cb0215011e37b8a22808b0a2471b4043808600844dc401f8512007a021c0111ad901066b78a6103422df2013c6f909c6009a01fc1db047a092a01dc0fd050d00467598010806f113c5524035945e33041068ab0802f005c428403382c20232017c3a50ead00a626a919c802b00541e4402785123b6a012c2b5011d0086144871e803717cc73a4013813e004a00bc5ef13a1004e01385ef0026178c01080170ba20282009c017004e004c12c801b0bc60094010862b099e00d2012c021004e005c2e881ee8027005c00d801307e239fc1f980d68027009c2f785e3013e367401480250042005c00d802f0cce00cc12c8037022a033c01d81430026020c0a38125025606f40d08f3d018e3ca2009c5e3002500ee68881af030900de0128027005e199c01986fd003618ac46d918f006e3f02017c029004e178c00d862b0ca614dc009803b007e01048a780b5005e358c8a640418082358c888888b2199010629b8041219202d40174041816214dc01783c723c100fe01d801b0c5600941e38fc08077006c37e862b0ce6005c42e80250ca614dc01d8f5701721adc1e983cf1e2e3ed405f82908077006c01385ef013e033c01485e30026005c01d91530372445201dc027003600a42f18013004217bc04f80cf007e14dc01d403fa2ae06e488c403b8bde033c08a80530ca64ebca04860d0c0e148432283b51a0500de99893671d364442019c0331eae02dc7c94033816602c4857402f9b8e0e240ec4029802e142442d40278042009c26c801b0321009e00b8258804b005c12c8129025a0932010c267002f006c6ec86fd004e00cc0b78025002e151452d4017802e00bc01985e3012a05b40b480210be21e2401d801b1bb2145c37e809f1b3a15445438d590a12004c5058029068a434c8ab909720f2278c05c81a11be500ce01080170bc617c43c4802f0076145c00d8b791e46027c6ce8d59006e14242a28a0b00520d148fb8033070a39f48f4403780423c8c013819d0dfa006c6ec82b7004a296a014cd9d1976322408b8ca4802f008400b862b0dfa00a4013862b0dfa028c72b8822805f17bc01080170c561bf40148d49012a271a013c02f004218ac37e8141004e178c01b80950ce500de7918672804f00840178141004d00be01b8021002e2de431f86fd274900a65bc87b28043005c01081a50051008601f8017005e1bf401d85270c56352441188f1013e010437e80810036359c0ed88f10042004c5438665039d01062f886fd0182080403184cf007a1a64090866e807f1bf431586731a92149c328402f8a4e14a431586fd0fae00bc0ad8138805f149c29480a4802f207401f8017000618ac37e8bb91a9200bc33940178c5617c42f58017099600ba01fc09d013614d201dc639013e00ec4e3862b0a9e275a01bc037000500ee31c803700363764012816f00060ada01bc62b0be217aa00dccfd00360a24088401b80ca33f4285862b0dfa352437a875f0d261a4434a8031026228d400d403586de0f1c20981e106da15e2019c0c523ed00be04e86508057027c66140298332000a013c62b0f85008e4e58f9c804317bc266401b8c5a0fac00d80bf1a25007e0a78000802f1f9c00b801f06520c64093886e803f005c0938eba802f005c4168576802f39d404f8021088e3674000801f0732192c00b402180be134c0108399004603241d7402380be008472f808b036100862bb81d30ac200d40d8401f839223041cc832907461a642d987e711de146a00bce2b008d00261c580b125ce007a002c5e900f900061268021001244d400b91370002414408d8f75005e0fdc89e849f1d660422000c0eb020e009c7ba803d2146005c89b8009226a008401180010a6e0014031839f227e00fc05c80291fe200cc0f94029807a018c1cf925d1a7e3b1414d81cb0b7201341234027804200aa00fc02d1d3d005e19f80090042008c00080051d16007c00b8ff1008234fc013905101a2046c0e5829b03ca0eac08e402780460004010913b001244d41bb847d004e327c021908301a61e141334027804244ec23e8107002e3fc419f8009226a000425185290c86010c841401f800a008c7628ff1002f008489d8009226a0ddc01180010a6e0fd401f80af005e10ac7ba87e302364ca440290508013009c89b80212276008c00283f506f6005c3f187df26ce00ec89c801f1fe2) (ReplayFast.packedGroup 6 0x355400d804503660004009800f2346467470e919f06ba0e7c13c84051f3a465c016853b1a42010418681d100d1003600588350dd213bc26892610d6a11dc0098e3b0c9e028c465835d081646748cd919f22fa22d429d80bb006e0ff493c908c8013002c2be8013004e00bc14386d30012193c4658411081e03ba004c00b005e0a1c013857d03660004009800f004a101c006804d081a468c8ce919b0f1e42cc2c183ff232e00248d0839f1f390036005857d004e00bc0128407050e004c00680d901ce42348cd919f09e2010a006c027005e00942be81b30002004c0188583001a467482e847b233d003600581b30002101c143800f11960ae43c78167008600ac00691c1238e46ec85d839f07fe00240fd400d801a0052018d065239211ec8e2402580160a1c2be81b30002004c0078e1d01ce01340124027801615f401384e50016004c00782870da6193c6a588cb082200ca013c00b0026003c013802f050e00c407380331a95009e005802709ca00c60058013001e0a1c02680911a95009e0078027005e352c018853f0a864702018d0bf00161b4c2be81b30002004c2c190bd073e0fe40188033a33e14ec8ce403180160a1c707822f10ee41144408f52805f13940054027801615f40d98001001e262c6a584e50002013c29e90b70b1e42fa012c001009e262c23d8f2a8043007c8cc401d800e027c7ce400d801a068404d4019856a005e01d800a8027002c01d8012802b33b45c240139d661c7c77a40119ce229ea007c0270015003652a851914d1001e006800b004205c400582110006024c017805d000e13540088013001e046c03a400f801613543a986b51d66085c1248671094221041b2800e8023002c04b875324a9003e7598e3f0001001e04c80970a6a001c04b82111d66000c15a8259001e046c3b1801301b60044274810480273acc00182b51dea36ca008ceb300060ad406d80491349003e003805d012e024c7598133023200745d4400780160844001802f014e025c00786c70252138c452800704923acc0918003056a1a6c0f686710022004c0c58a790802423485992af20b9004e75989428023000c7598ef4800f002c4528eb302461b1c0608211000600bc04c8097056a0594274800706de0b140f685e90086004c77a801080273acc00182b5031601841fb84f1101a21d480b83e120f9003e007824c8023022447d892f042a24fa007c00b03e21dfc0018eb3023600f409480630e9a48e404c88a51d26053c1b7801900850036144800b801a020c02a800d04be004402f800d0016010c0098071002e004402a8dbf00ca00e417f82a11571002e005800d001e0152005c01300160152009c055004a00c40218015001a011402d852b0026040c759803f056a01fc8b840318ffa0032007c0f91dbe3c9c00780e104cd00962e0800c801700344328103103614440e2834702c600cc04b8079001649e200bc01300d9005604580138ee20152006c0550ee201543a3806500da0164009801514be0a84040800d01ee3c9c09d81350f561eec16380530a0e012c0478050802b0ad4040800d00ee01ac033801501ee01ac00b86a30892012c4388024802f0a843c5808c80270ad4040800d00d6004c3898015810a08ac09e401380e6015a006c065001a1d1c02a400d80aa004c0068449002a01b452f806b002e01f4150858d26b603dc0ae813b026a016200ac2b5028a1c4c73c8014801b18bc006401380da021c03d8013089200d403780310412015c03e806b00e601fc90a407b806a01f40368a5f00d6015c03786a3011607f2039c4ff0085003603d800c80d701ac039801080d7185401c861d00d601ec006803480d701ac30b8038813723b46a84045808a499402a408381fe01ec0b94077802e01dc312809b002101de2898066802f13ec021851100ca01b400b86d900ae01bc01a86a300ee07f200bc01700ef1d1c040401780ee010c36c851109f6005c02b80830f31005e27d80430db2144400b84490de61d1c0808058813718a43108035002e01aa03bc065054201b2039c6190071014e0398077042a014a02fc09b00dd016e02d851900bd01c627e850100e1007e1bf801e813f0e2400f409d8726007a04dc5d7003d02561c8801e811f0a842d4408d8db63b9a045ceb3010102268c3908909e2462a008c0111b2500c60088030810f004407940858022055a041c0111df102060088b4280ff0044332407d8022372203dc01111ed01de0088c3480e700446804071802233a2037c011150d01b60088c7880d700446d140678022340a032c0111821017e0088d5880b700446c1405980222e6202bc0111a71015600889d680a7004451d405180222922025c0111a6900e60088da0806b004458a402f8132014a005c01d001500ae8d491a709e2423a00cc2b500323a1406d8b910a3226ca012c421003f007c01580250df20a2427186cf0d6632e2012ceb30006308c017802b0d6605f401a802519661a845178b4b1982085430f8e651781009601780251c7a00aa01ac03514bd00be65c801f8afa3acc5178b4b03423acc00f802a804b28bc012802b0dd61bcc7398cc1000600bc10a8c22805f009431980031d6621fc65986a10c6a18540178c8b1782398c2808042805f000c6114025804a000c6118ad1197a28bc0178cb3178200ac0fa821b1971))) (q (ReplayFast.packedGroup 3 0x460058005150a004c0038f9d0006025404e801f233a46848cc81ef058a1924779400f801608a40098007001e3e72006c00b002608a40038f9d001a4664008800f812a00a2006c2290026001c00f8f9c8013004c2be8009000e08a47ce800f001a0046705809f232d003e0048229000e15f40d98013001e468c00a81d1002100563ee800a801f002c2be800d081e1f74327400d8026001c0108f9c8013002c2be81b30002004c007800908ee4984277800d24d600540f18e1d06ba14c200ac57d0026028c0b4816d03ce193c846905d216645f48d180cb016e0fe4997400d8016002493082b5001615f4004800d09a2) (q (ReplayFast.packedGroup 1 0xd040e840018016011c0004003801617b4000ce610016003c00680050452004c0038f9d0006000400a91970022008c3248ea50041005611480130039) (ReplayFast.packedGroup 0 0x160a240d180190012004c00181b30002005c38f890b027e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39898 : (runProg 6 (evenMask 217) (s39898,get4 s39898 0) p39898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h14 h15 h23 h28 h40 h63 h64 h76 h80 h82 h84 h87 h90 h93 h94 h104 h109 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s39898 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7010,(R u1 Z5 1)⟩,⟨(R Z1126 u94 94),(R (R Z5104 u84 84) u93 93),Z7838,(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2723,Z6104,Z2723,Z2723⟩⟩,⟨⟨Z291,(R Z4178 u84 84),(R Z7314 u82 82),Z291⟩,⟨(R u90 Z1424 90),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2204,Z5656,Z2204,Z2204⟩,⟨(R u57 Z2942 57),(R Z6400 u82 82),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4909 u14 14) u84 84),(R (R Z7528 u28 28) u82 82),(R u90 Z483 90)⟩,⟨Z1714,(R (R Z5297 u63 63) u127 127),Z1714,Z1714⟩,⟨(R u62 Z2356 62),Z5750,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3306 126),Z6668,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5002 u14 14),(R Z7691 u28 28),(R u1 Z814 1)⟩,⟨Z1827,Z5491,Z1827,Z1827⟩,⟨Z2619,(R (R Z5851 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3503,Z6815,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z7089 u82 82),(R u65 Z33 65)⟩,⟨Z1222,(R Z5128 u84 84),Z1222,Z1222⟩,⟨(R u40 Z2042 40),Z5596,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u62 Z2786 62),Z6184,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4396 u93 93),(R (R Z7405 u80 80) u82 82),(R u71 Z329 71)⟩,⟨(R u62 Z1504 62),(R (R Z5227 u93 93) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2236,(R Z5681 u109 109),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6460,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4928 u14 14),(R Z7568 u28 28),(R u76 Z580 76)⟩,⟨Z1749,(R Z5424 u93 93),Z1749,Z1749⟩,⟨(R (R Z2425 u15 15) u63 63),(R (R Z5773 u63 63) u127 127),(R (R Z2425 u15 15) u63 63),(R (R Z2425 u15 15) u63 63)⟩,⟨Z3339,Z6735,Z3339,Z3339⟩⟩,⟨⟨Z926,(R (R (R Z5020 u14 14) u63 63) u127 127),(R Z7739 u28 28),Z926⟩,⟨Z1858,(R Z5512 u93 93),Z1858,Z1858⟩,⟨Z2647,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2647,Z2647⟩,⟨Z3550,(R Z6841 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7169,(R u65 Z66 65)⟩,⟨(R u121 Z1276 121),(R Z5151 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),Z5612,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2837,Z6252,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z366 71),Z4506,(R Z7455 u80 80),(R u71 Z366 71)⟩,⟨Z1609,(R Z5243 u117 117),Z1609,Z1609⟩,⟨Z2259,(R (R Z5706 u63 63) u127 127),Z2259,Z2259⟩,⟨(R (R Z3093 u28 28) u64 64),Z6520,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),(R Z4964 u14 14),(R Z7596 u28 28),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1770,(R Z5446 u109 109),Z1770,Z1770⟩,⟨Z2467,Z5796,Z2467,Z2467⟩,⟨Z3385,Z6760,Z3385,Z3385⟩⟩,⟨⟨Z980,(R Z5039 u14 14),(R Z7763 u28 28),Z980⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R (R Z5531 u63 63) u93 93) u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2671,(R Z5972 u80 80),Z2671,Z2671⟩,⟨Z3620,Z6863,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4086 u14 14),(R Z7251 u28 28),(R u76 Z185 76)⟩,⟨(R Z1364 u28 28),(R Z5172 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2161,Z5633,Z2161,Z2161⟩,⟨(R Z2900 u64 64),(R Z6324 u80 80),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4624 u109 109),(R Z7494 u82 82),(R u65 Z431 65)⟩,⟨(R u1 Z1666 1),(R (R Z5267 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u76 Z2286 76),Z5732,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3191 62),Z6580,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4983 u14 14) u109 109),Z7628,(R Z703 u94 94)⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R u121 Z2542 121),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3445,(R Z6792 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z1077,(R (R Z5069 u84 84) u117 117),Z7797,Z1077⟩,⟨Z1968,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1968,Z1968⟩,⟨Z2689,Z6024,Z2689,Z2689⟩,⟨Z3690,Z6911,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,Z7024,(R u1 Z16 1)⟩,⟨Z1193,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1193,Z1193⟩,⟨(R u71 Z2018 71),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2732,Z6120,Z2732,Z2732⟩⟩,⟨⟨Z295,Z4214,Z7344,Z295⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5208 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2210,Z5661,Z2210,Z2210⟩,⟨(R u121 Z2954 121),(R Z6411 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z509,(R (R Z4914 u14 14) u84 84),(R Z7533 u82 82),Z509⟩,⟨Z1724,(R Z5303 u117 117),Z1724,Z1724⟩,⟨(R u126 Z2386 126),Z5756,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z6704,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z849 65),(R Z5006 u14 14),Z7701,(R u65 Z849 65)⟩,⟨(R u40 Z1831 40),Z5496,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2626,(R (R Z5856 u63 63) u127 127),Z2626,Z2626⟩,⟨Z3519,Z6826,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,Z7112,(R u1 Z37 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5133 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u40 Z2049 40),(R Z5600 u109 109),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u62 Z2792 62),Z6200,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4410 u93 93),(R Z7421 u80 80),(R u7 Z335 7)⟩,⟨Z1554,(R (R Z5231 u93 93) u117 117),Z1554,Z1554⟩,⟨Z2240,Z5691,Z2240,Z2240⟩,⟨(R u57 Z3021 57),Z6471,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4933 u14 14) u117 117),Z7579,(R u76 Z587 76)⟩,⟨Z1754,(R Z5428 u93 93),Z1754,Z1754⟩,⟨Z2434,(R (R Z5778 u63 63) u127 127),Z2434,Z2434⟩,⟨Z3353,Z6741,Z3353,Z3353⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5024 u14 14),(R Z7745 u28 28),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1865 u104 104),(R Z5516 u93 93),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2658,(R Z5894 u80 80),Z2658,Z2658⟩,⟨Z3589,(R Z6847 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R Z7196 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5155 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),(R (R Z5616 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2851 u23 23) u63 63),Z6268,(R (R Z2851 u23 23) u63 63),(R (R Z2851 u23 23) u63 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4542,(R Z7461 u80 80),(R u1 Z392 1)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5247,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u76 Z2272 76),Z5711,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3117,(R Z6536 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4968 u14 14) u93 93),Z7603,(R Z646 u93 93)⟩,⟨Z1779,Z5452,Z1779,Z1779⟩,⟨(R (R Z2502 u80 80) u104 104),Z5800,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3412,Z6772,Z3412,Z3412⟩⟩,⟨⟨Z989,(R (R (R Z5046 u14 14) u63 63) u127 127),(R Z7767 u28 28),Z989⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5535 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2675,Z5988,Z2675,Z2675⟩,⟨Z3642,Z6868,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4118 u14 14) u63 63) u127 127),Z7259,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1375,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1375,Z1375⟩,⟨Z2177,(R Z5639 u117 117),Z2177,Z2177⟩,⟨Z2913,(R Z6344 u80 80),Z2913,Z2913⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4662,(R (R Z7502 u28 28) u82 82),(R (R Z462 u12 12) u14 14)⟩,⟨(R u1 Z1675 1),(R Z5273 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2299,Z5736,Z2299,Z2299⟩,⟨(R u126 Z3195 126),Z6600,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4987 u14 14) u117 117),(R Z7646 u28 28),(R u71 Z746 71)⟩,⟨Z1813,Z5471,Z1813,Z1813⟩,⟨Z2576,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2576,Z2576⟩,⟨Z3469,(R Z6799 u82 82),Z3469,Z3469⟩⟩,⟨⟨Z1082,(R Z5089 u84 84),Z7802,Z1082⟩,⟨(R Z1973 u104 104),(R (R Z5555 u93 93) u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2697,(R Z6044 u80 80),Z2697,Z2697⟩,⟨Z3706,(R Z6939 u80 80),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7047,(R u65 Z21 65)⟩,⟨Z1198,(R Z5117 u84 84),Z1198,Z1198⟩,⟨(R u71 Z2023 71),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2741,Z6144,Z2741,Z2741⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R Z4316 u93 93),(R Z7356 u28 28),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨Z1455,Z5215,Z1455,Z1455⟩,⟨Z2220,Z5665,Z2220,Z2220⟩,⟨(R u121 Z2958 121),Z6424,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4919 u14 14) u84 84),(R Z7546 u82 82),(R (R Z519 u3 3) u15 15)⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨(R u126 Z2393 126),(R Z5761 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3324,Z6718,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z856 65),(R Z5010 u14 14),Z7714,(R u65 Z856 65)⟩,⟨(R u40 Z1836 40),(R (R Z5502 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2635,(R (R Z5861 u63 63) u127 127),Z2635,Z2635⟩,⟨Z3525,Z6831,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R Z7131 u28 28),(R u1 Z41 1)⟩,⟨(R Z1234 u84 84),(R Z5138 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u40 Z2055 40),(R Z5604 u117 117),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u126 Z2815 126),Z6220,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4442,(R Z7438 u80 80),(R u7 Z339 7)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u63 63),Z5235,(R (R (R Z1579 u15 15) u23 23) u63 63),(R (R (R Z1579 u15 15) u23 23) u63 63)⟩,⟨Z2244,Z5696,Z2244,Z2244⟩,⟨(R u57 Z3034 57),Z6488,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4954 u14 14),Z7586,(R (R u76 Z594 76) u80 80)⟩,⟨Z1758,Z5433,Z1758,Z1758⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5783 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3372,(R Z6749 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5030 u14 14) u109 109),(R Z7750 u28 28),(R Z967 u84 84)⟩,⟨(R Z1870 u104 104),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2663,Z5918,Z2663,Z2663⟩,⟨Z3608,Z6852,Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7217 u28 28),Z141⟩,⟨Z1352,(R (R Z5161 u84 84) u117 117),Z1352,Z1352⟩,⟨Z2136,Z5622,Z2136,Z2136⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6288,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4570,(R Z7472 u80 80),(R u65 Z415 65)⟩,⟨Z1650,(R (R Z5257 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2276,(R (R Z5716 u63 63) u127 127),Z2276,Z2276⟩,⟨(R Z3121 u122 122),(R Z6548 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4972 u14 14) u93 93),Z7614,(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1789 u3 3),(R Z5456 u109 109),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z5810 u63 63) u127 127),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3422,(R Z6782 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),(R (R Z5051 u14 14) u117 117),Z7779,(R (R Z1044 u5 5) u23 23)⟩,⟨(R u40 Z1926 40),(R Z5539 u93 93),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2679,Z6001,Z2679,Z2679⟩,⟨Z3649,Z6873,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z4138 u84 84),Z7265,(R (R Z269 u5 5) u14 14)⟩,⟨Z1388,(R Z5181 u84 84),Z1388,Z1388⟩,⟨(R Z2186 u122 122),(R Z5647 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2927 u104 104),(R Z6360 u82 82),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z473,Z4698,(R Z7515 u82 82),Z473⟩,⟨(R u65 Z1695 65),(R Z5281 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2310,Z5741,Z2310,Z2310⟩,⟨(R u126 Z3202 126),Z6628,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z754 u80 80),(R Z4992 u14 14),Z7657,(R Z754 u80 80)⟩,⟨Z1817,Z5475,Z1817,Z1817⟩,⟨Z2598,(R Z5839 u117 117),Z2598,Z2598⟩,⟨Z3473,(R Z6804 u82 82),Z3473,Z3473⟩⟩,⟨⟨Z1089,(R Z5096 u84 84),Z7820,Z1089⟩,⟨Z1977,(R (R Z5560 u93 93) u109 109),Z1977,Z1977⟩,⟨Z2704,Z6060,Z2704,Z2704⟩,⟨Z3712,(R Z6961 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3784,Z7062,(R u65 Z26 65)⟩,⟨(R Z1203 u23 23),(R (R Z5123 u84 84) u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u40 Z2035 40),(R Z5590 u109 109),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u62 Z2777 62),Z6168,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4366 u63 63) u127 127),Z7385,(R u71 Z322 71)⟩,⟨Z1464,(R Z5222 u93 93),Z1464,Z1464⟩,⟨Z2224,Z5673,Z2224,Z2224⟩,⟨(R u121 Z2962 121),Z6444,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z545,(R Z4924 u14 14),(R Z7551 u82 82),Z545⟩,⟨Z1741,(R Z5419 u93 93),Z1741,Z1741⟩,⟨Z2402,Z5769,Z2402,Z2402⟩,⟨Z3328,Z6725,Z3328,Z3328⟩⟩,⟨⟨(R Z885 u26 26),(R Z5014 u14 14),(R Z7734 u28 28),(R Z885 u26 26)⟩,⟨Z1848,(R (R Z5508 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2643,Z5866,Z2643,Z2643⟩,⟨Z3545,Z6836,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7154,(R u1 Z45 1)⟩,⟨(R u57 Z1251 57),(R Z5145 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z5608,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2825,(R Z6236 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4486,(R (R Z7447 u28 28) u80 80),(R u40 (R u7 Z343 7) 40)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5239 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2250,(R (R Z5701 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u121 Z3058 121),Z6500,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4958 u14 14) u109 109),(R Z7591 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨Z1762,(R (R Z5442 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u40 Z2456 40),(R (R Z5788 u63 63) u127 127),(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3378,(R Z6754 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z973,(R (R (R (R Z5035 u14 14) u63 63) u109 109) u127 127),(R Z7755 u28 28),Z973⟩,⟨Z1888,(R Z5525 u93 93),Z1888,Z1888⟩,⟨Z2667,Z5956,Z2667,Z2667⟩,⟨Z3614,Z6859,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3879,(R Z7238 u28 28),(R Z164 u3 3)⟩,⟨Z1359,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1359,Z1359⟩,⟨Z2151,(R Z5627 u109 109),Z2151,Z2151⟩,⟨(R u40 Z2884 40),(R Z6304 u80 80),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u65 Z424 65),Z4598,(R Z7477 u80 80),(R u65 Z424 65)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5262,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u76 Z2281 76),Z5722,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6572,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z696,(R (R (R (R Z4978 u14 14) u63 63) u93 93) u127 127),Z7619,Z696⟩,⟨Z1793,Z5461,Z1793,Z1793⟩,⟨(R u57 Z2521 57),(R (R Z5816 u63 63) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3428,(R Z6787 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5058 u84 84),Z7785,(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u40 Z1937 40),(R Z5545 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2683,Z6007,Z2683,Z2683⟩,⟨Z3666,Z6882,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z284,(R Z4154 u84 84),Z7277,Z284⟩,⟨Z1392,(R Z5185 u84 84),Z1392,Z1392⟩,⟨Z2194,(R (R Z5652 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z2938 57),(R Z6376 u82 82),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4904 u14 14) u84 84),(R (R Z7522 u28 28) u82 82),(R u76 Z479 76)⟩,⟨(R u65 Z1703 65),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2320,Z5745,Z2320,Z2320⟩,⟨(R u126 Z3302 126),Z6648,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z782 u14 14) u15 15),(R Z4996 u14 14),Z7674,(R (R Z782 u14 14) u15 15)⟩,⟨Z1822,(R Z5483 u109 109),Z1822,Z1822⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z5846 u63 63) u127 127),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3491,Z6810,Z3491,Z3491⟩⟩,⟨⟨Z1105,(R Z5100 u84 84),Z7830,Z1105⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5566 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2715 u84 84),Z6080,(R Z2715 u84 84),(R Z2715 u84 84)⟩,⟨Z3722,(R Z6992 u28 28),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7014,(R u1 Z6 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5105 u84 84) u93 93),Z7852,(R (R Z1127 u82 82) u94 94)⟩,⟨(R u7 Z1996 7),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2726,Z6108,Z2726,Z2726⟩⟩,⟨⟨Z292,(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7322 u28 28),Z292⟩,⟨(R u76 Z1426 76),(R Z5190 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2206,Z5657,Z2206,Z2206⟩,⟨(R u57 Z2943 57),Z6404,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4910 u14 14) u84 84),(R (R Z7529 u28 28) u82 82),(R u90 Z485 90)⟩,⟨Z1718,(R Z5299 u117 117),Z1718,Z1718⟩,⟨(R u62 Z2360 62),(R (R Z5752 u63 63) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3315 u127 127),Z6672,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5003 u14 14),(R Z7694 u28 28),(R u1 Z817 1)⟩,⟨Z1828,Z5492,Z1828,Z1828⟩,⟨Z2620,(R (R Z5852 u63 63) u127 127),Z2620,Z2620⟩,⟨Z3505,Z6816,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R Z7097 u28 28),(R u65 Z34 65)⟩,⟨Z1223,(R (R Z5130 u84 84) u109 109),Z1223,Z1223⟩,⟨(R u40 Z2044 40),(R (R Z5597 u63 63) u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u62 Z2787 62),Z6188,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4398 u93 93),(R (R Z7413 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R u62 Z1509 62),(R Z5228 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2237,(R (R Z5683 u109 109) u117 117),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6464,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4929 u14 14) u109 109),Z7572,(R u76 Z581 76)⟩,⟨Z1750,(R Z5425 u93 93),Z1750,Z1750⟩,⟨(R (R Z2426 u15 15) u63 63),(R Z5775 u117 117),(R (R Z2426 u15 15) u63 63),(R (R Z2426 u15 15) u63 63)⟩,⟨Z3341,(R Z6738 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R (R Z5021 u14 14) u109 109),(R Z7740 u28 28),(R (R Z938 u3 3) u23 23)⟩,⟨Z1859,(R (R Z5513 u93 93) u109 109),Z1859,Z1859⟩,⟨Z2649,(R (R Z5872 u63 63) u127 127),Z2649,Z2649⟩,⟨Z3572,(R Z6842 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,Z7182,(R u65 Z68 65)⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R Z5613 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2848 u23 23),(R Z6256 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4510 u63 63) u127 127),(R Z7457 u80 80),(R (R Z386 u80 80) u104 104)⟩,⟨Z1614,Z5244,Z1614,Z1614⟩,⟨(R Z2267 u12 12),(R (R Z5707 u63 63) u127 127),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6524,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u15 15),(R (R (R Z4965 u14 14) u63 63) u127 127),Z7598,(R (R (R Z623 u5 5) u14 14) u15 15)⟩,⟨Z1771,Z5447,Z1771,Z1771⟩,⟨(R u40 Z2472 40),Z5797,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3386,Z6761,Z3386,Z3386⟩⟩,⟨⟨Z982,(R (R (R Z5041 u14 14) u63 63) u127 127),(R Z7764 u28 28),Z982⟩,⟨(R Z1919 u109 109),(R Z5532 u93 93),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2672,(R Z5976 u82 82),Z2672,Z2672⟩,⟨Z3632,Z6865,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4090 u14 14) u109 109),(R Z7254 u28 28),(R Z190 u84 84)⟩,⟨Z1368,(R Z5173 u84 84),Z1368,Z1368⟩,⟨Z2162,Z5635,Z2162,Z2162⟩,⟨Z2908,(R Z6328 u80 80),Z2908,Z2908⟩⟩,⟨⟨Z436,(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z7495 u82 82),Z436⟩,⟨(R u1 Z1668 1),Z5268,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u76 Z2287 76),Z5733,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3192 62),Z6588,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4984 u14 14),Z7630,(R (R Z704 u80 80) u94 94)⟩,⟨Z1802,Z5468,Z1802,Z1802⟩,⟨(R u121 Z2547 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3446,(R Z6793 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z1078,(R Z5071 u84 84),Z7799,Z1078⟩,⟨Z1969,(R (R Z5551 u93 93) u109 109),Z1969,Z1969⟩,⟨Z2693,Z6028,Z2693,Z2693⟩,⟨Z3691,Z6919,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,Z7025,(R u1 Z17 1)⟩,⟨Z1194,(R (R Z5112 u84 84) u93 93),Z1194,Z1194⟩,⟨(R u71 Z2019 71),(R (R Z5581 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2735,Z6124,Z2735,Z2735⟩⟩,⟨⟨Z296,Z4218,Z7347,Z296⟩,⟨(R u76 Z1439 76),Z5209,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2213,(R (R Z5662 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u121 Z2955 121),(R Z6412 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4916 u14 14) u84 84),(R Z7535 u82 82),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1726,(R (R Z5306 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u126 Z2388 126),Z5758,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z851 65),(R Z5007 u14 14),Z7702,(R u65 Z851 65)⟩,⟨Z1833,(R (R Z5498 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2630,(R Z5857 u117 117),Z2630,Z2630⟩,⟨Z3521,Z6827,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7114,(R u1 Z38 1)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5135 u84 84),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u40 Z2052 40),Z5601,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z2809 126),Z6204,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7428 u80 80),(R u7 Z336 7)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z5232 u93 93),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2241,(R (R Z5692 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u57 Z3022 57),Z6472,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4936 u14 14) u63 63) u127 127),Z7581,(R u76 Z588 76)⟩,⟨Z1755,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1755,Z1755⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5779 u117 117),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3355,Z6742,Z3355,Z3355⟩⟩,⟨⟨Z958,(R Z5026 u14 14),(R Z7746 u28 28),Z958⟩,⟨(R Z1866 u104 104),(R (R Z5517 u93 93) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2660,Z5902,Z2660,Z2660⟩,⟨Z3591,Z6848,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R Z7200 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R Z5156 u63 63) u84 84) u127 127),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),(R Z5617 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6272,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4554,(R Z7466 u80 80),(R u1 Z398 1)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5252,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2273,Z5712,Z2273,Z2273⟩,⟨(R Z3118 u122 122),(R Z6544 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4969 u14 14) u93 93),Z7604,(R Z647 u109 109)⟩,⟨Z1782,(R (R Z5453 u63 63) u127 127),Z1782,Z1782⟩,⟨(R Z2503 u80 80),(R (R Z5801 u63 63) u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3413,Z6773,Z3413,Z3413⟩⟩,⟨⟨Z1023,(R (R Z5047 u14 14) u117 117),(R Z7768 u28 28),Z1023⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5536 u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2676,(R Z5992 u28 28),Z2676,Z2676⟩,⟨Z3644,Z6870,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4120 u14 14) u63 63) u127 127),Z7261,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R Z5178 u84 84),Z1378,Z1378⟩,⟨Z2180,(R (R Z5642 u63 63) u127 127),Z2180,Z2180⟩,⟨Z2917,(R Z6348 u80 80),Z2917,Z2917⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4670 u63 63) u127 127),(R Z7506 u82 82),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u65 Z1689 65),Z5274,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2302,Z5738,Z2302,Z2302⟩,⟨(R u126 Z3197 126),Z6604,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4988 u14 14),(R Z7649 u28 28),(R u71 Z748 71)⟩,⟨Z1814,(R (R Z5472 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2581,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2581,Z2581⟩,⟨Z3470,(R Z6800 u82 82),Z3470,Z3470⟩⟩,⟨⟨Z1084,(R Z5092 u84 84),Z7806,Z1084⟩,⟨(R Z1974 u104 104),(R Z5556 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2698,(R Z6048 u82 82),Z2698,Z2698⟩,⟨Z3707,(R Z6940 u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7049,(R u65 Z22 65)⟩,⟨Z1199,(R Z5118 u84 84),Z1199,Z1199⟩,⟨(R Z2024 u104 104),Z5587,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2744,Z6148,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z318 71),Z4328,Z7364,(R u71 Z318 71)⟩,⟨Z1458,Z5216,Z1458,Z1458⟩,⟨Z2221,Z5666,Z2221,Z2221⟩,⟨(R u121 Z2959 121),Z6428,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R (R Z4920 u14 14) u63 63) u84 84) u127 127),(R Z7548 u82 82),(R u76 Z523 76)⟩,⟨Z1735,(R (R Z5311 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u126 Z2394 126),(R Z5766 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3325,(R Z6721 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z5011 u14 14) u63 63) u127 127),Z7719,(R Z859 u82 82)⟩,⟨(R u40 Z1837 40),(R Z5503 u117 117),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2637,(R (R Z5862 u63 63) u127 127),Z2637,Z2637⟩,⟨Z3528,Z6832,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,Z7139,(R u1 Z42 1)⟩,⟨Z1235,(R Z5141 u84 84),Z1235,Z1235⟩,⟨(R u40 Z2056 40),Z5605,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u126 Z2816 126),Z6224,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4466 u63 63) u127 127),(R (R Z7444 u28 28) u80 80),(R u7 Z340 7)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5236,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2245,(R (R Z5697 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z6492,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4955 u14 14),(R Z7588 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨Z1759,Z5434,Z1759,Z1759⟩,⟨(R Z2452 u127 127),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3373,(R Z6750 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5031 u14 14) u109 109),(R Z7751 u28 28),(R (R Z968 u84 84) u87 87)⟩,⟨Z1871,(R Z5521 u93 93),Z1871,Z1871⟩,⟨Z2664,Z5926,Z2664,Z2664⟩,⟨Z3609,Z6854,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z160,Z3876,Z7220,Z160⟩,⟨Z1353,(R Z5162 u84 84),Z1353,Z1353⟩,⟨Z2141,(R (R Z5624 u63 63) u127 127),Z2141,Z2141⟩,⟨Z2878,Z6292,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4578,(R Z7473 u80 80),(R u65 Z418 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5258,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u76 Z2277 76),(R Z5717 u109 109),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z3123 u122 122),(R Z6556 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z683,(R (R Z4973 u14 14) u93 93),Z7615,Z683⟩,⟨(R Z1790 u3 3),Z5457,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u57 Z2509 57),(R Z5811 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3424,(R (R Z6783 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R (R (R (R Z5053 u14 14) u63 63) u117 117) u127 127),Z7780,(R (R Z1046 u5 5) u23 23)⟩,⟨(R u40 Z1928 40),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2680,Z6003,Z2680,Z2680⟩,⟨Z3651,Z6878,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4142 u84 84),Z7274,(R Z270 u5 5)⟩,⟨Z1389,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1389,Z1389⟩,⟨(R Z2187 u122 122),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2928 u104 104),(R (R Z6364 u28 28) u82 82),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4726 u63 63) u127 127),(R Z7516 u82 82),(R u90 Z476 90)⟩,⟨(R u65 Z1698 65),Z5282,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2313,(R (R Z5742 u63 63) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3207 126),Z6632,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z778,(R Z4993 u14 14),Z7658,Z778⟩,⟨Z1818,Z5478,Z1818,Z1818⟩,⟨(R Z2607 u122 122),Z5840,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3475,Z6807,Z3475,Z3475⟩⟩,⟨⟨Z1092,(R Z5097 u84 84),Z7822,Z1092⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2706,(R Z6064 u28 28),Z2706,Z2706⟩,⟨Z3713,Z6965,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R Z7075 u80 80),(R u65 Z27 65)⟩,⟨(R Z1205 u23 23),(R Z5125 u84 84),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u40 Z2036 40),Z5591,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u62 Z2780 62),Z6172,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4380 u93 93),Z7386,(R u71 Z324 71)⟩,⟨Z1469,(R Z5224 u93 93),Z1469,Z1469⟩,⟨Z2226,Z5674,Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z6448,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4925 u14 14),(R Z7553 u82 82),(R u76 Z574 76)⟩,⟨Z1743,(R Z5420 u93 93),Z1743,Z1743⟩,⟨Z2403,(R Z5770 u117 117),Z2403,Z2403⟩,⟨Z3333,Z6728,Z3333,Z3333⟩⟩,⟨⟨Z887,(R Z5015 u14 14),(R Z7735 u28 28),Z887⟩,⟨Z1852,(R Z5509 u93 93),Z1852,Z1852⟩,⟨Z2644,(R (R Z5867 u63 63) u127 127),Z2644,Z2644⟩,⟨Z3546,Z6837,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,Z7155,(R u65 Z62 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5146 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2093 57),(R Z5609 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2826,(R Z6240 u82 82),Z2826,Z2826⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4490,(R (R Z7450 u28 28) u80 80),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5240,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2253,(R Z5703 u117 117),Z2253,Z2253⟩,⟨(R u121 Z3060 121),Z6504,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R Z4959 u14 14),(R Z7593 u28 28),Z599⟩,⟨Z1763,Z5443,Z1763,Z1763⟩,⟨(R u40 Z2459 40),(R Z5789 u109 109),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3380,Z6756,Z3380,Z3380⟩⟩,⟨⟨Z974,(R Z5036 u14 14),(R Z7756 u28 28),Z974⟩,⟨(R Z1893 u5 5),(R Z5526 u93 93),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2668,Z5960,Z2668,Z2668⟩,⟨Z3615,Z6860,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),Z3881,Z7242,(R (R Z166 u3 3) u12 12)⟩,⟨Z1360,(R (R Z5169 u84 84) u109 109),Z1360,Z1360⟩,⟨Z2157,(R (R Z5628 u109 109) u117 117),Z2157,Z2157⟩,⟨Z2885,(R Z6308 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),Z4602,(R Z7490 u82 82),(R u65 Z427 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5263,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2282,(R Z5725 u109 109),Z2282,Z2282⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6576,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4980 u14 14),Z7620,(R (R Z699 u80 80) u94 94)⟩,⟨Z1794,(R (R Z5463 u63 63) u127 127),Z1794,Z1794⟩,⟨(R u57 Z2522 57),(R Z5817 u109 109),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3430,(R Z6789 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5059 u84 84) u93 93),Z7791,(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 Z1940 40),(R Z5546 u93 93),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2684,Z6008,Z2684,Z2684⟩,⟨Z3670,Z6883,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z287,(R Z4162 u84 84),Z7279,Z287⟩,⟨Z1393,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1393,Z1393⟩,⟨Z2196,Z5653,Z2196,Z2196⟩,⟨(R u57 Z2939 57),(R Z6380 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R (R Z4906 u14 14) u84 84),(R (R Z7523 u28 28) u82 82),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u65 Z1704 65),Z5292,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,(R (R Z5746 u63 63) u127 127),Z2348,Z2348⟩,⟨(R u126 Z3303 126),Z6652,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z4999 u14 14),Z7675,(R (R Z783 u12 12) u15 15)⟩,⟨(R u40 Z1823 40),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2612 u82 82) u122 122),(R Z5847 u117 117),(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3498,Z6811,Z3498,Z3498⟩⟩,⟨⟨Z1118,(R (R (R Z5101 u63 63) u84 84) u127 127),Z7831,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2717 u84 84),Z6092,(R Z2717 u84 84),(R Z2717 u84 84)⟩,⟨Z3725,(R Z6993 u28 28),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3738,Z7016,(R u1 Z7 1)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5106 u84 84) u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2729,(R Z6112 u80 80),Z2729,Z2729⟩⟩,⟨⟨Z293,Z4206,Z7326,Z293⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2207,(R Z5659 u117 117),Z2207,Z2207⟩,⟨(R u57 Z2945 57),Z6408,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4911 u14 14) u84 84),(R (R Z7530 u28 28) u82 82),(R u90 Z486 90)⟩,⟨Z1720,Z5300,Z1720,Z1720⟩,⟨(R u62 Z2362 62),Z5754,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,Z6692,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5004 u14 14) u109 109),(R Z7695 u28 28),(R u1 Z823 1)⟩,⟨(R u40 Z1829 40),(R (R Z5493 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2623,Z5854,Z2623,Z2623⟩,⟨Z3506,(R Z6819 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7100,Z35⟩,⟨Z1224,(R Z5131 u84 84),Z1224,Z1224⟩,⟨(R u40 Z2047 40),Z5598,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u62 Z2789 62),Z6192,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4402 u93 93),(R Z7416 u80 80),(R (R u71 Z333 71) u87 87)⟩,⟨(R u62 Z1515 62),(R Z5229 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2238,(R Z5685 u109 109),Z2238,Z2238⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z582 76),(R Z4930 u14 14),Z7577,(R u76 Z582 76)⟩,⟨Z1752,(R Z5426 u93 93),Z1752,Z1752⟩,⟨(R (R Z2427 u15 15) u63 63),Z5776,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,⟨Z3351,Z6739,Z3351,Z3351⟩⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5022 u14 14),(R Z7741 u28 28),(R (R Z940 u3 3) u23 23)⟩,⟨Z1860,(R Z5514 u93 93),Z1860,Z1860⟩,⟨Z2651,Z5886,Z2651,Z2651⟩,⟨Z3575,(R Z6845 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R (R Z7192 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R u90 Z1317 90),(R (R Z5153 u84 84) u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2105,Z5614,Z2105,Z2105⟩,⟨(R (R Z2849 u23 23) u63 63),Z6260,(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩⟩,⟨⟨Z387,(R Z4524 u109 109),(R Z7458 u80 80),Z387⟩,⟨Z1620,Z5245,Z1620,Z1620⟩,⟨Z2269,(R Z5709 u109 109),Z2269,Z2269⟩,⟨(R (R Z3097 u28 28) u64 64),Z6528,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R (R Z4966 u14 14) u93 93),Z7599,(R (R Z625 u5 5) u15 15)⟩,⟨Z1773,Z5448,Z1773,Z1773⟩,⟨Z2481,(R Z5798 u117 117),Z2481,Z2481⟩,⟨Z3388,Z6762,Z3388,Z3388⟩⟩,⟨⟨Z983,(R (R Z5043 u14 14) u117 117),(R Z7765 u28 28),Z983⟩,⟨(R Z1920 u117 117),(R Z5533 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2673,Z5980,Z2673,Z2673⟩,⟨Z3633,Z6866,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4094 u14 14),(R Z7256 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R (R Z5174 u84 84) u117 117),Z1372,Z1372⟩,⟨Z2164,Z5636,Z2164,Z2164⟩,⟨Z2909,(R Z6336 u80 80),Z2909,Z2909⟩⟩,⟨⟨Z440,Z4650,(R Z7497 u82 82),Z440⟩,⟨(R u1 Z1669 1),Z5270,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u76 Z2288 76),(R Z5734 u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3193 62),Z6592,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4985 u14 14),Z7631,(R u71 Z742 71)⟩,⟨Z1805,(R Z5469 u117 117),Z1805,Z1805⟩,⟨(R u121 Z2548 121),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3447,(R Z6795 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z1079,(R (R (R Z5072 u63 63) u84 84) u127 127),Z7800,Z1079⟩,⟨(R Z1971 u104 104),(R Z5552 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2694,Z6036,Z2694,Z2694⟩,⟨Z3692,Z6923,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3763,Z7026,(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1195,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1195,Z1195⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2738,Z6128,Z2738,Z2738⟩⟩,⟨⟨Z297,Z4234,(R Z7353 u28 28),Z297⟩,⟨Z1449,Z5211,Z1449,Z1449⟩,⟨Z2216,Z5663,Z2216,Z2216⟩,⟨(R u121 Z2956 121),Z6416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z4917 u14 14) u84 84) u117 117),(R Z7539 u82 82),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1729,(R Z5307 u117 117),Z1729,Z1729⟩,⟨(R u126 Z2390 126),Z5759,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,Z6712,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5008 u14 14) u117 117),Z7705,(R u65 Z853 65)⟩,⟨Z1834,(R Z5499 u117 117),Z1834,Z1834⟩,⟨Z2631,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2631,Z2631⟩,⟨Z3522,Z6828,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7122,(R u1 Z39 1)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5136 u84 84),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u40 Z2053 40),Z5602,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u126 Z2812 126),Z6208,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4432,(R (R Z7434 u28 28) u80 80),(R u7 Z337 7)⟩,⟨(R (R (R Z1577 u15 15) u23 23) u63 63),(R Z5233 u93 93),(R (R (R Z1577 u15 15) u23 23) u63 63),(R (R (R Z1577 u15 15) u23 23) u63 63)⟩,⟨Z2242,Z5693,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z6480,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4952 u14 14) u93 93),Z7582,(R u76 Z592 76)⟩,⟨Z1756,Z5431,Z1756,Z1756⟩,⟨(R Z2449 u109 109),Z5780,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3357,Z6745,Z3357,Z3357⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5028 u14 14) u63 63) u127 127),(R Z7747 u28 28),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1867 u104 104),(R Z5518 u93 93),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2661,Z5906,Z2661,Z2661⟩,⟨Z3593,Z6849,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R Z7208 u82 82),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R Z5157 u84 84) u109 109),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5618,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6280,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4562,(R Z7468 u80 80),(R u1 Z402 1)⟩,⟨Z1637,Z5253,Z1637,Z1637⟩,⟨Z2274,(R Z5713 u117 117),Z2274,Z2274⟩,⟨(R Z3119 u122 122),(R Z6545 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4970 u14 14) u93 93),Z7605,(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1787 u3 3),Z5454,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2504 u80 80) u104 104),Z5804,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3415,(R (R Z6779 u80 80) u82 82),Z3415,Z3415⟩⟩,⟨⟨Z1032,(R Z5048 u14 14),Z7776,Z1032⟩,⟨Z1924,(R Z5537 u93 93),Z1924,Z1924⟩,⟨Z2677,Z5996,Z2677,Z2677⟩,⟨Z3645,Z6871,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,(R Z4122 u84 84),Z7262,Z247⟩,⟨Z1379,(R (R Z5179 u84 84) u117 117),Z1379,Z1379⟩,⟨(R Z2183 u122 122),(R Z5643 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2922,(R Z6352 u82 82),Z2922,Z2922⟩⟩,⟨⟨(R u76 Z470 76),Z4674,(R Z7511 u82 82),(R u76 Z470 76)⟩,⟨(R u65 Z1692 65),(R (R Z5276 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2304,(R Z5739 u117 117),Z2304,Z2304⟩,⟨(R u126 Z3198 126),Z6608,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4990 u14 14) u63 63) u127 127),Z7654,(R u71 Z749 71)⟩,⟨Z1815,(R Z5473 u109 109),Z1815,Z1815⟩,⟨Z2582,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2582,Z2582⟩,⟨Z3471,(R Z6802 u82 82),Z3471,Z3471⟩⟩,⟨⟨Z1086,(R Z5093 u84 84),Z7813,Z1086⟩,⟨Z1975,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1975,Z1975⟩,⟨Z2700,Z6052,Z2700,Z2700⟩,⟨Z3708,(R (R Z6949 u28 28) u82 82),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,Z7050,(R u65 Z23 65)⟩,⟨Z1200,(R (R Z5119 u84 84) u109 109),Z1200,Z1200⟩,⟨(R u40 Z2031 40),Z5588,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2772,Z6156,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z319 71),(R Z4340 u109 109),Z7377,(R u71 Z319 71)⟩,⟨Z1459,Z5219,Z1459,Z1459⟩,⟨Z2222,Z5670,Z2222,Z2222⟩,⟨(R u121 Z2960 121),Z6436,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4922 u14 14),(R Z7549 u82 82),(R u76 Z529 76)⟩,⟨Z1736,(R (R Z5312 u63 63) u127 127),Z1736,Z1736⟩,⟨(R Z2396 u109 109),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3326,Z6723,Z3326,Z3326⟩⟩,⟨⟨Z877,(R Z5012 u14 14),Z7720,Z877⟩,⟨Z1846,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1846,Z1846⟩,⟨Z2640,(R Z5863 u117 117),Z2640,Z2640⟩,⟨Z3531,Z6833,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,Z7143,(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),(R Z5142 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u126 Z2818 126),Z6228,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4474,(R (R Z7445 u28 28) u80 80),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5237,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2247,(R Z5698 u117 117),Z2247,Z2247⟩,⟨(R u121 Z3047 121),(R Z6496 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4956 u14 14),(R Z7589 u28 28),(R u76 Z596 76)⟩,⟨Z1760,Z5436,Z1760,Z1760⟩,⟨(R (R Z2453 u109 109) u127 127),Z5786,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3375,Z6751,Z3375,Z3375⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z5032 u14 14) u109 109) u117 117),(R Z7752 u28 28),(R Z969 u87 87)⟩,⟨Z1879,(R Z5522 u93 93),Z1879,Z1879⟩,⟨Z2665,Z5930,Z2665,Z2665⟩,⟨Z3610,Z6856,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z3877,Z7221,(R (R Z162 u3 3) u12 12)⟩,⟨Z1355,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1355,Z1355⟩,⟨Z2145,(R Z5625 u109 109),Z2145,Z2145⟩,⟨(R u40 Z2881 40),(R (R Z6296 u80 80) u82 82),(R u40 Z2881 40),(R u40 Z2881 40)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4586 u63 63) u127 127),(R Z7475 u80 80),(R u65 Z421 65)⟩,⟨(R Z1654 u94 94),Z5259,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u76 Z2278 76),Z5718,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3124,(R Z6560 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z685,(R (R (R Z4975 u14 14) u93 93) u117 117),Z7616,Z685⟩,⟨(R Z1791 u3 3),Z5458,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2512 57),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3425,(R Z6785 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R (R (R Z5055 u14 14) u63 63) u127 127),Z7781,(R (R Z1047 u5 5) u23 23)⟩,⟨Z1933,(R Z5542 u93 93),Z1933,Z1933⟩,⟨Z2681,Z6004,Z2681,Z2681⟩,⟨Z3661,Z6879,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z4146 u84 84),Z7275,(R (R Z271 u5 5) u14 14)⟩,⟨Z1390,(R (R Z5183 u84 84) u117 117),Z1390,Z1390⟩,⟨(R Z2188 u122 122),Z5650,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2929 u104 104),(R Z6368 u82 82),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4730 u63 63) u127 127),(R Z7518 u82 82),(R u76 Z477 76)⟩,⟨(R u65 Z1700 65),(R (R Z5284 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2316,(R Z5743 u117 117),Z2316,Z2316⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6640,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u15 15),(R (R Z4994 u14 14) u109 109),Z7665,(R (R (R Z779 u12 12) u14 14) u15 15)⟩,⟨(R u40 Z1819 40),(R (R Z5480 u63 63) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R Z2608 u82 82) u122 122),(R (R Z5842 u63 63) u127 127),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3488,(R Z6808 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z1098,(R (R Z5098 u84 84) u117 117),Z7827,Z1098⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5563 u93 93) u109 109),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2709,Z6068,Z2709,Z2709⟩,⟨Z3716,Z6976,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R Z7076 u80 80),(R u65 Z31 65)⟩,⟨(R Z1206 u23 23),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u40 Z2038 40),Z5592,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u62 Z2781 62),(R Z6176 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4384 u93 93),(R (R (R Z7401 u28 28) u80 80) u82 82),(R u71 Z326 71)⟩,⟨Z1470,(R Z5225 u93 93),Z1470,Z1470⟩,⟨Z2232,Z5678,Z2232,Z2232⟩,⟨(R (R u121 Z2964 121) u122 122),Z6452,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4926 u14 14),(R Z7555 u82 82),(R u76 Z575 76)⟩,⟨Z1744,(R Z5421 u93 93),Z1744,Z1744⟩,⟨Z2412,Z5771,Z2412,Z2412⟩,⟨Z3335,Z6731,Z3335,Z3335⟩⟩,⟨⟨(R Z888 u26 26),(R Z5016 u14 14),(R Z7737 u28 28),(R Z888 u26 26)⟩,⟨Z1853,(R Z5510 u93 93),Z1853,Z1853⟩,⟨Z2645,(R (R Z5868 u63 63) u127 127),Z2645,Z2645⟩,⟨Z3547,(R Z6839 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,Z7156,(R u65 Z63 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5148 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),Z5610,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2828,Z6244,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z361 71),Z4494,(R (R Z7451 u28 28) u80 80),(R u71 Z361 71)⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨Z2254,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2254,Z2254⟩,⟨Z3071,Z6508,Z3071,Z3071⟩⟩,⟨⟨Z618,(R Z4960 u14 14),(R Z7594 u28 28),Z618⟩,⟨Z1764,Z5444,Z1764,Z1764⟩,⟨Z2461,(R Z5794 u109 109),Z2461,Z2461⟩,⟨Z3382,Z6757,Z3382,Z3382⟩⟩,⟨⟨Z976,(R Z5037 u14 14),(R Z7757 u28 28),Z976⟩,⟨(R Z1895 u5 5),(R Z5527 u93 93),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2669,Z5964,Z2669,Z2669⟩,⟨Z3616,Z6861,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4052 u14 14) u84 84),(R Z7248 u28 28),(R u76 Z178 76)⟩,⟨Z1361,(R (R Z5170 u84 84) u109 109),Z1361,Z1361⟩,⟨Z2159,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2159,Z2159⟩,⟨(R u40 Z2888 40),(R (R Z6312 u28 28) u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u65 Z428 65),Z4610,(R (R Z7491 u28 28) u82 82),(R u65 Z428 65)⟩,⟨Z1659,(R Z5264 u117 117),Z1659,Z1659⟩,⟨(R u76 Z2283 76),(R (R Z5728 u109 109) u117 117),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3181 62),Z6577,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4981 u14 14),Z7621,(R (R Z701 u80 80) u94 94)⟩,⟨Z1796,Z5464,Z1796,Z1796⟩,⟨(R u121 Z2535 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3441,(R Z6790 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5060 u84 84),Z7792,(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1949,(R (R Z5547 u93 93) u117 117),Z1949,Z1949⟩,⟨Z2685,Z6016,Z2685,Z2685⟩,⟨Z3672,Z6895,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z289,(R Z4166 u84 84),(R (R Z7297 u28 28) u80 80),Z289⟩,⟨(R u90 Z1421 90),(R (R Z5187 u84 84) u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2198,Z5654,Z2198,Z2198⟩,⟨(R u57 Z2940 57),(R Z6392 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z4907 u14 14) u84 84) u93 93),(R (R Z7524 u28 28) u82 82),(R u76 Z481 76)⟩,⟨Z1706,(R Z5294 u117 117),Z1706,Z1706⟩,⟨(R u62 Z2351 62),(R Z5747 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3304 126),Z6660,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z784 u12 12) u14 14),(R Z5000 u14 14),(R Z7688 u28 28),(R (R Z784 u12 12) u14 14)⟩,⟨(R u40 Z1824 40),Z5488,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2613,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2613,Z2613⟩,⟨Z3500,Z6812,Z3500,Z3500⟩⟩,⟨⟨(R (R Z1123 u82 82) u94 94),(R (R Z5102 u84 84) u93 93),Z7832,(R (R Z1123 u82 82) u94 94)⟩,⟨(R u7 Z1992 7),(R Z5569 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2718 u84 84),Z6096,(R Z2718 u84 84),(R Z2718 u84 84)⟩,⟨Z3729,(R Z6995 u28 28),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7023,(R u1 Z15 1)⟩,⟨Z1182,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5578 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2731,(R Z6116 u82 82),Z2731,Z2731⟩⟩,⟨⟨Z294,Z4212,Z7337,Z294⟩,⟨(R u90 Z1433 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2209,Z5660,Z2209,Z2209⟩,⟨(R u57 Z2948 57),(R Z6409 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,(R (R Z4912 u14 14) u84 84),(R Z7532 u82 82),Z493⟩,⟨Z1723,(R (R Z5302 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u62 Z2365 62),Z5755,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3318,Z6700,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z827 1),(R Z5005 u14 14),Z7699,(R u1 Z827 1)⟩,⟨(R u40 Z1830 40),(R Z5495 u117 117),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2625,Z5855,Z2625,Z2625⟩,⟨Z3517,Z6823,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7101,(R u1 Z36 1)⟩,⟨Z1228,(R Z5132 u84 84),Z1228,Z1228⟩,⟨(R u40 Z2048 40),Z5599,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u62 Z2790 62),(R Z6196 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z334,(R (R Z4408 u93 93) u117 117),(R Z7417 u80 80),Z334⟩,⟨Z1553,(R Z5230 u93 93),Z1553,Z1553⟩,⟨Z2239,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2239,Z2239⟩,⟨(R u57 Z3020 57),Z6469,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4931 u14 14),(R Z7578 u28 28),(R u76 Z586 76)⟩,⟨Z1753,(R (R Z5427 u93 93) u117 117),Z1753,Z1753⟩,⟨Z2432,Z5777,Z2432,Z2432⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩,⟨⟨(R (R Z942 u3 3) u23 23),(R Z5023 u14 14),(R Z7742 u28 28),(R (R Z942 u3 3) u23 23)⟩,⟨Z1864,(R Z5515 u93 93),Z1864,Z1864⟩,⟨Z2656,Z5890,Z2656,Z2656⟩,⟨Z3579,(R Z6846 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3864,(R Z7195 u80 80),(R Z87 u82 82)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5154 u84 84),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z5615,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2850 u23 23) u63 63),Z6264,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4528,(R Z7459 u80 80),(R u1 Z389 1)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5246 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2270,Z5710,Z2270,Z2270⟩,⟨Z3105,Z6532,Z3105,Z3105⟩⟩,⟨⟨Z626,(R (R Z4967 u14 14) u93 93),Z7601,Z626⟩,⟨Z1776,Z5451,Z1776,Z1776⟩,⟨Z2486,Z5799,Z2486,Z2486⟩,⟨Z3390,(R Z6769 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z986,(R Z5044 u14 14),(R Z7766 u28 28),Z986⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5534 u93 93) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2674,Z5984,Z2674,Z2674⟩,⟨Z3635,Z6867,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4114 u14 14),Z7258,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1373,(R Z5175 u84 84),Z1373,Z1373⟩,⟨Z2173,(R (R Z5637 u63 63) u127 127),Z2173,Z2173⟩,⟨Z2911,(R Z6340 u80 80),Z2911,Z2911⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z4654,(R Z7499 u82 82),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u1 Z1672 1),Z5271,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2289,Z5735,Z2289,Z2289⟩,⟨(R (R u62 Z3194 62) u64 64),Z6596,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4986 u14 14),Z7637,(R u71 Z745 71)⟩,⟨Z1808,Z5470,Z1808,Z1808⟩,⟨Z2560,(R (R Z5832 u109 109) u117 117),Z2560,Z2560⟩,⟨Z3449,(R (R Z6796 u28 28) u82 82),Z3449,Z3449⟩⟩,⟨⟨Z1080,(R (R Z5088 u84 84) u93 93),Z7801,Z1080⟩,⟨(R Z1972 u104 104),(R Z5553 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2695,Z6040,Z2695,Z2695⟩,⟨Z3696,Z6926,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,Z7046,(R u65 Z19 65)⟩,⟨Z1197,(R Z5116 u84 84),Z1197,Z1197⟩,⟨(R u71 Z2022 71),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2740,Z6136,Z2740,Z2740⟩⟩,⟨⟨Z298,Z4242,(R Z7354 u28 28),Z298⟩,⟨Z1450,Z5212,Z1450,Z1450⟩,⟨Z2217,(R Z5664 u109 109),Z2217,Z2217⟩,⟨(R u121 Z2957 121),Z6420,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4918 u14 14) u84 84),(R Z7540 u82 82),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1732,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1732,Z1732⟩,⟨(R u126 Z2391 126),(R (R Z5760 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3322,(R Z6716 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z854 65),(R Z5009 u14 14),Z7712,(R u65 Z854 65)⟩,⟨(R u40 Z1835 40),Z5500,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2632,Z5860,Z2632,Z2632⟩,⟨Z3524,(R Z6829 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R Z7130 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u40 Z2054 40),Z5603,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u126 Z2813 126),Z6212,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4434,(R Z7437 u80 80),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R (R Z1578 u15 15) u23 23) u63 63),(R (R (R Z1578 u15 15) u23 23) u63 63)⟩,⟨Z2243,Z5695,Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z6484,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4953 u14 14),Z7584,(R (R u76 Z593 76) u80 80)⟩,⟨Z1757,Z5432,Z1757,Z1757⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3359,Z6746,Z3359,Z3359⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5029 u14 14) u109 109),(R Z7748 u28 28),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1869 u104 104),(R Z5519 u93 93),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2662,Z5910,Z2662,Z2662⟩,⟨Z3596,Z6850,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R Z7209 u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1341,(R Z5158 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z5619,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6284,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4566,(R Z7470 u80 80),(R u1 Z405 1)⟩,⟨Z1641,(R Z5254 u117 117),Z1641,Z1641⟩,⟨(R u76 Z2275 76),Z5714,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3120 u122 122),(R Z6547 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4971 u14 14) u93 93) u109 109),Z7612,(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1788 u3 3),Z5455,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2505 u80 80) u104 104),Z5808,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3417,(R Z6780 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z1041,(R (R (R Z5050 u14 14) u63 63) u127 127),Z7778,Z1041⟩,⟨(R u40 Z1925 40),(R (R Z5538 u93 93) u117 117),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2678,Z6000,Z2678,Z2678⟩,⟨Z3647,Z6872,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),(R (R Z4134 u84 84) u93 93),Z7263,(R (R Z268 u5 5) u14 14)⟩,⟨Z1384,(R Z5180 u84 84),Z1384,Z1384⟩,⟨(R Z2185 u122 122),(R (R Z5646 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2925 u104 104),(R Z6356 u82 82),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u90 Z472 90),Z4682,(R (R Z7512 u28 28) u82 82),(R u90 Z472 90)⟩,⟨(R u65 Z1694 65),Z5278,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2308,Z5740,Z2308,Z2308⟩,⟨(R u126 Z3201 126),Z6620,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4991 u14 14),Z7656,(R u71 Z751 71)⟩,⟨Z1816,Z5474,Z1816,Z1816⟩,⟨Z2589,Z5838,Z2589,Z2589⟩,⟨Z3472,(R Z6803 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z1088,(R Z5095 u84 84),Z7817,Z1088⟩,⟨(R Z1976 u104 104),(R (R Z5559 u93 93) u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2703,Z6056,Z2703,Z2703⟩,⟨Z3710,(R Z6953 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z7058 u28 28),(R u65 Z25 65)⟩,⟨Z1201,(R Z5120 u84 84),Z1201,Z1201⟩,⟨(R u40 Z2032 40),Z5589,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u62 Z2774 62),Z6160,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4356 u117 117),Z7382,(R u71 Z320 71)⟩,⟨Z1461,(R (R Z5221 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2223,(R (R Z5671 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u121 Z2961 121),Z6440,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z535,(R (R Z4923 u14 14) u93 93),(R Z7550 u82 82),Z535⟩,⟨Z1739,(R Z5418 u93 93),Z1739,Z1739⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3327,Z6724,Z3327,Z3327⟩⟩,⟨⟨Z880,(R (R Z5013 u14 14) u109 109),(R Z7733 u28 28),Z880⟩,⟨Z1847,(R (R Z5507 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2642,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2642,Z2642⟩,⟨Z3534,Z6835,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,Z7145,(R u1 Z44 1)⟩,⟨(R u57 Z1250 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),(R (R Z5607 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2821 u117 117),Z6232,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4478,(R (R Z7446 u28 28) u80 80),(R u7 Z342 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5238,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2248,Z5700,Z2248,Z2248⟩,⟨(R u121 Z3048 121),Z6497,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4957 u14 14),(R Z7590 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨Z1761,Z5437,Z1761,Z1761⟩,⟨Z2454,(R (R Z5787 u63 63) u127 127),Z2454,Z2454⟩,⟨Z3376,Z6753,Z3376,Z3376⟩⟩,⟨⟨Z971,(R (R Z5033 u14 14) u109 109),(R Z7753 u28 28),Z971⟩,⟨Z1885,(R (R Z5524 u93 93) u109 109),Z1885,Z1885⟩,⟨Z2666,Z5942,Z2666,Z2666⟩,⟨Z3613,Z6857,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z3878,Z7232,(R (R Z163 u3 3) u12 12)⟩,⟨Z1358,(R (R Z5165 u84 84) u109 109),Z1358,Z1358⟩,⟨Z2147,(R Z5626 u109 109),Z2147,Z2147⟩,⟨Z2882,(R Z6300 u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),Z4594,(R Z7476 u80 80),(R u65 Z422 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5261,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2279,Z5719,Z2279,Z2279⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z687,(R (R Z4976 u14 14) u93 93),Z7617,Z687⟩,⟨Z1792,Z5459,Z1792,Z1792⟩,⟨(R u57 Z2518 57),(R (R Z5815 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3427,(R Z6786 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R (R (R Z5056 u14 14) u63 63) u127 127),Z7783,(R (R Z1049 u5 5) u23 23)⟩,⟨Z1934,(R Z5544 u93 93),Z1934,Z1934⟩,⟨Z2682,Z6005,Z2682,Z2682⟩,⟨Z3663,Z6881,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z273 u14 14),(R Z4150 u84 84),Z7276,(R Z273 u14 14)⟩,⟨Z1391,(R Z5184 u84 84),Z1391,Z1391⟩,⟨Z2189,(R (R Z5651 u63 63) u127 127),Z2189,Z2189⟩,⟨(R Z2930 u104 104),(R Z6372 u82 82),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4732 u63 63) u127 127),(R Z7520 u82 82),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u65 Z1701 65),(R (R Z5288 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2318,Z5744,Z2318,Z2318⟩,⟨(R u126 Z3301 126),Z6644,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u15 15),(R Z4995 u14 14),Z7667,(R (R (R Z780 u12 12) u14 14) u15 15)⟩,⟨Z1820,(R Z5481 u109 109),Z1820,Z1820⟩,⟨(R (R Z2610 u82 82) u122 122),Z5844,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3489,Z6809,Z3489,Z3489⟩⟩,⟨⟨Z1102,(R Z5099 u84 84),Z7829,Z1102⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2714 u84 84),Z6076,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3718,Z6986,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3801,(R Z7088 u82 82),(R u65 Z32 65)⟩,⟨(R Z1207 u23 23),(R Z5127 u84 84),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u40 Z2041 40),Z5595,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u62 Z2783 62),(R Z6180 u82 82),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4392 u93 93) u109 109),(R (R Z7404 u80 80) u82 82),(R u71 Z327 71)⟩,⟨Z1472,(R Z5226 u93 93),Z1472,Z1472⟩,⟨Z2233,(R (R Z5679 u63 63) u127 127),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6456 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4927 u14 14),(R Z7556 u82 82),(R u76 Z576 76)⟩,⟨Z1746,(R (R Z5423 u93 93) u109 109),Z1746,Z1746⟩,⟨(R Z2423 u15 15),Z5772,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3337,(R Z6733 u80 80),Z3337,Z3337⟩⟩,⟨⟨Z917,(R Z5018 u14 14),(R Z7738 u28 28),Z917⟩,⟨Z1854,(R Z5511 u93 93),Z1854,Z1854⟩,⟨Z2646,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2646,Z2646⟩,⟨Z3548,(R Z6840 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,Z7160,(R u65 Z65 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5150 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2099 57),Z5611,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2831,Z6248,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z363 71),Z4502,(R (R Z7452 u28 28) u80 80),(R u71 Z363 71)⟩,⟨Z1608,Z5242,Z1608,Z1608⟩,⟨Z2256,Z5705,Z2256,Z2256⟩,⟨(R Z3092 u64 64),Z6512,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z4963 u14 14),(R Z7595 u28 28),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1765,Z5445,Z1765,Z1765⟩,⟨(R u40 Z2463 40),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3384,Z6758,Z3384,Z3384⟩⟩,⟨⟨Z977,(R (R Z5038 u14 14) u117 117),(R Z7758 u28 28),Z977⟩,⟨(R Z1897 u5 5),(R Z5529 u93 93),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2670,Z5968,Z2670,Z2670⟩,⟨Z3619,Z6862,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4082 u14 14),(R Z7250 u28 28),(R u76 Z182 76)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2160,Z5632,Z2160,Z2160⟩,⟨(R u40 Z2897 40),(R Z6316 u80 80),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4618 u63 63) u127 127),(R Z7492 u82 82),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z5265,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u76 Z2284 76),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3182 62),Z6579,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4982 u14 14),Z7622,(R (R Z702 u80 80) u94 94)⟩,⟨Z1797,Z5466,Z1797,Z1797⟩,⟨(R u121 Z2541 121),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3443,(R Z6791 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z1076,(R Z5063 u84 84),Z7796,Z1076⟩,⟨Z1957,(R Z5548 u93 93),Z1957,Z1957⟩,⟨Z2686,Z6020,Z2686,Z2686⟩,⟨Z3689,Z6901,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z290,(R Z4170 u84 84),(R Z7301 u80 80),Z290⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5188 u84 84) u117 117),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2200,(R Z5655 u109 109),Z2200,Z2200⟩,⟨(R u57 Z2941 57),(R Z6396 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4908 u14 14) u84 84),(R (R Z7525 u28 28) u82 82),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1712,Z5295,Z1712,Z1712⟩,⟨(R u62 Z2354 62),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3305 126),Z6664,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z811,(R (R (R Z5001 u14 14) u63 63) u127 127),(R Z7690 u28 28),Z811⟩,⟨(R u40 Z1825 40),Z5489,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2616,Z5850,Z2616,Z2616⟩,⟨Z3501,Z6814,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1124 u82 82) u94 94),(R (R Z5103 u84 84) u93 93),Z7837,(R (R Z1124 u82 82) u94 94)⟩,⟨(R u7 Z1993 7),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2722,Z6100,Z2722,Z2722⟩,⟨Z3732,Z7003,Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39898 ok39898)
