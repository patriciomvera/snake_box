import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s30417 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785690750451723) (lf 891803991053746214) (lf 57349)) (node (lf 15369281699) (lf 123157382692916) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 1103478676735262756) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454063665) (lf 891789699013197836) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1155211) (lf 954873081225707592) (lf 1071978769453793374) (lf 1155211)) (node (lf 95119232770189) (lf 8412670162993851039802) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 630578716770140168) (lf 14966972615) (lf 14966972615)) (node (lf 3326211) (lf 891813891221798932) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 8264952078723155656732) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 8191120055436793167880) (lf 8120901717) (lf 8120901717)) (node (lf 3260721) (lf 1071957876451164182) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 1026915279751790636) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 1103475376321282056) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 675616915288408076) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 1071953475719790624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 900818890580885556) (lf 1071957877793341482) (lf 1335431)) (node (lf 10846928735012479320070) (lf 1116994970222805046) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135754527527676485877828) (lf 134701315325990) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13651122103079349665842) (lf 675621313334919188) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552966797) (lf 116555346771979) (lf 972881979022901310) (lf 112711552966797)) (node (lf 7449485359) (lf 8855392024062220468288) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 8191020976244990836744) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 1071938082557263892) (lf 3260685) (lf 3260685))) (node (node (lf 29139004465157) (lf 7379562406379015110684) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296204436) (lf 123159530176596) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14899888330) (lf 855758701360300040) (lf 14899888330) (lf 14899888330)) (node (lf 3473723) (lf 8781541974282720559126) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 8855392013067104190508) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1103473177566429196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 76971182915596) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 107757508788256) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 109960223064118) (lf 855780693203468336) (lf 4630618117)) (node (lf 12416589961) (lf 954875276826345526) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 134701986414640) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 855765297221861396) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 15301640203) (lf 1071964470836527172) (lf 1187975)) (node (lf 16040583343) (lf 8265060189303468556360) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530389) (lf 675614717875765256) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277083) (lf 82470351667222) (lf 3277083) (lf 3277083))) (node (node (lf 3691241495) (lf 954848890023739420) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 1035951066711900256) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315872) (lf 999873890375827464) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3342661) (lf 7231889373497756303386) (lf 3342661) (lf 3342661))) (node (node (lf 2214846493) (lf 11543593004) (lf 2214846493) (lf 2214846493)) (node (lf 125908377182403) (lf 134700107169812) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196222757368004680) (lf 7453232280287582666764) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3539315) (lf 765702101975515172) (lf 3539315) (lf 3539315)))) (node (node (node (lf 581639) (lf 1080966172666970123) (lf 909834889216999492) (lf 581639)) (node (lf 783720904639398026) (lf 1080990361923141686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131049612) (lf 134703462613062) (lf 129756131049612) (lf 129756131049612)) (node (lf 1693419988264583256) (lf 828753600833699860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731789) (lf 16643981323) (lf 1071975465952804952) (lf 2214731789)) (node (lf 16174686381) (lf 125357748158536) (lf 16174686381) (lf 16174686381)) (node (lf 12618104419557378146326) (lf 74773770272776) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3227943) (lf 6494019608349008805910) (lf 3227943) (lf 3227943))) (node (node (lf 1261056275651919880) (lf 8855473069064303984668) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691405471) (lf 1080990361923174502) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 855775192826560544) (lf 3211601) (lf 3211601))) (node (node (lf 11208532131) (lf 109963242962996) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 134701180551200) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 792710507210866700) (lf 62129856929895) (lf 62129856929895)) (node (lf 3539325) (lf 828759099599880230) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548869) (lf 1008900880973791243) (lf 8781559997477323096102) (lf 548869)) (node (lf 11611185285) (lf 9150611980239078457396) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745223) (lf 134701180911652) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192107185) (lf 1071933684510752780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1155085) (lf 1080973869248479243) (lf 7969876249829001691198) (lf 1155085)) (node (lf 130304007577765) (lf 123157785346106) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843434569) (lf 7010393326728413020168) (lf 62127843434569) (lf 62127843434569)) (node (lf 3482023) (lf 1071957876316946452) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 8855247889082935050268) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9150611993433217990732) (lf 1482805) (lf 1482805)) (node (lf 136903762026697) (lf 792708308187611144) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391797) (lf 7969849206241004863510) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 9150422824656682041388) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1103489669972656136) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 6272586616372495335436) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 12348686368) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597579) (lf 1008905281906409524) (lf 7969849217236121141290) (lf 1597579)) (node (lf 15503515811) (lf 954868679756480566) (lf 15503515811) (lf 15503515811)) (node (lf 119310502109321) (lf 1103489672254357546) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 693635708623208468) (lf 2007219) (lf 2007219))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 8191327250706466537534) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 1008911876761583680) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 7010456384819777716246) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283283) (lf 8855301932278463594524) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512780695877238806) (lf 125358553464916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 999881586957221910) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 1008900881645305900) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1103490769752735756) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 6125057699778824273932) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 108857020432416) (lf 3162479) (lf 3162479)))) (node (node (node (lf 10000343173) (lf 126452897726518) (lf 891809488611885104) (lf 10000343173)) (node (lf 101166211170440) (lf 1026937269984591926) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 12348989520) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 81369229426708) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 15436144742) (lf 108858631127110) (lf 1302667)) (node (lf 62126769446929) (lf 112163608428616) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098997070630109332) (lf 7231817306008113594376) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3490077) (lf 7305649325995941199894) (lf 3490077) (lf 3490077))) (node (node (lf 10604437638) (lf 8412724189696705167388) (lf 10604437638) (lf 10604437638)) (node (lf 104466155454618) (lf 9150666047623862812768) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843422) (lf 999873891047030792) (lf 1843422) (lf 1843422)) (node (lf 3293511) (lf 792718203792261146) (lf 3293511) (lf 3293511))) (node (node (lf 6509830173) (lf 954862082686631988) (lf 6509830173) (lf 6509830173)) (node (lf 117111478853765) (lf 1103466581167652886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098570) (lf 7231889365801174908940) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3449251) (lf 7305703376888051138596) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 12483387450) (lf 108863999836230) (lf 1630343)) (node (lf 1417261) (lf 1117024657037197366) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 134703731048522) (lf 5436465227) (lf 5436465227)) (node (lf 136905708437688) (lf 8781397857995132813332) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 6862963500321660567580) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 1080973869248757832) (lf 16174817457) (lf 16174817457)) (node (lf 8120901717) (lf 8191093033839028895752) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 7231916392896497319958) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 10469851164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299262110) (lf 136354877866086) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375445) (lf 91266444738592) (lf 3375445) (lf 3375445))) (node (node (lf 11476983971) (lf 8855355988668131672116) (lf 11476983971) (lf 11476983971)) (node (lf 113812943986883) (lf 104461456883744) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192058063) (lf 909828289194442764) (lf 132507192058063) (lf 132507192058063)) (node (lf 85770967105564) (lf 909828290939273254) (lf 85770967105564) (lf 85770967105564))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958476085461003) (lf 8781650069469870669862) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 126455917625396) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874309) (lf 1103478676869480486) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175186096) (lf 6051207677487115059220) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000833945388945089052676) (lf 1026932874555457612) (lf 891817185193279550) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 126456320278586) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 5682263782215928414216) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 882786897804951572) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 918820090991263772) (lf 14161240211) (lf 14161240211)) (node (lf 1387172460461588500) (lf 9150621000632472748108) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007636) (lf 101164197216264) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522869) (lf 7453367393773962166294) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305586188) (lf 105564659515436) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 1103500665089097736) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 7453178237092054122508) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 882809985133166624) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 1116991672963498036) (lf 909820588586516522) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 918844280247222326) (lf 12416508069) (lf 12416508069)) (node (lf 118760746303624) (lf 134702523875376) (lf 118760746303624) (lf 118760746303624)) (node (lf 1859795) (lf 7010456383720266088468) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 1080987065200279648) (lf 1071961172301643838) (lf 253963)) (node (lf 11879702695) (lf 9150611986836148224064) (lf 11879702695) (lf 11879702695)) (node (lf 46734814781461) (lf 828744803935240200) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 765694402843901974) (lf 3326223) (lf 3326223))) (node (node (lf 117110136283269) (lf 9150485866255372320796) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 1117009263874359380) (lf 16711688377) (lf 16711688377)) (node (lf 15101321375) (lf 8781532959386884407304) (lf 15101321375) (lf 15101321375)) (node (lf 3440961) (lf 1071939182069088278) (lf 3440961) (lf 3440961))) (node (node (lf 6375596055) (lf 8486529189186280128556) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 1103464382010146836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642343) (lf 7453223273088327909388) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342703) (lf 130849266335776) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074117765) (lf 136348770959414) (lf 8781623053369664536624) (lf 11074117765)) (node (lf 58827831877675) (lf 14227767350) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 134706147819630) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974951) (lf 6272631656766815633428) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 131950724382826) (lf 8781623065464292442182) (lf 1433735)) (node (lf 11216124835161333678096) (lf 9150539933640156676168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973368903) (lf 792708304429383688) (lf 5973368903) (lf 5973368903)) (node (lf 3244321) (lf 6494001593950499291158) (lf 3244321) (lf 3244321))) (node (node (lf 2214780937) (lf 9150593952646429409308) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 9150621013826612281444) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 666609712812425228) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 765702099425329184) (lf 3195211) (lf 3195211))) (node (node (lf 6510092321) (lf 102266661453876) (lf 6510092321) (lf 6510092321)) (node (lf 125907840311429) (lf 1103478675795738646) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 7969759128750899150860) (lf 16175177957) (lf 16175177957)) (node (lf 3187075) (lf 7969849213937586257956) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490004101) (lf 954868683179196480) (lf 111063023091786) (lf 13490004101)) (node (lf 26941055082509) (lf 9150449853951027707962) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 134706147213392) (lf 5302214727) (lf 5302214727)) (node (lf 3113076) (lf 765693305882492948) (lf 3113076) (lf 3113076))) (node (node (lf 5436219409) (lf 8264916049926136627228) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 7305658325498614562824) (lf 8120901705) (lf 8120901705)) (node (lf 3375405) (lf 8781442895090918227990) (lf 3375405) (lf 3375405))) (node (node (lf 102815008792731) (lf 7527082324569524437036) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356162593) (lf 136355548954736) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604255219358924836) (lf 675616912067182604) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3490133) (lf 999892582073188384) (lf 3490133) (lf 3490133))) (node (node (lf 15235113123) (lf 8412670159695316156468) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 7852392480) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080995317645164718) (lf 7305766414088694906892) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 954848892238331932) (lf 101166210678822) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1335429) (lf 11543863340) (lf 7969786166841337839658) (lf 1335429)) (node (lf 125906229436549) (lf 131953475846196) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333810761) (lf 1103490771497566246) (lf 57730333810761) (lf 57730333810761)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899))) (node (node (lf 112710479126669) (lf 1008922873824018516) (lf 8781541996272953114686) (lf 112710479126669)) (node (lf 1433647) (lf 109964048269376) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 7231790284410349322248) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 909808493958610964) (lf 3293449) (lf 3293449))) (node (node (lf 29139004465171) (lf 1080949679992520732) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 9150666036628746534988) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967005387) (lf 1071957875511640072) (lf 14967005387) (lf 14967005387)) (node (lf 3522871) (lf 8781532967083465801750) (lf 3522871) (lf 3522871))) (node (node (lf 10537353356) (lf 9150503889449974857772) (lf 10537353356) (lf 10537353356)) (node (lf 14161600707) (lf 1103463281961631756) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 101164465258508) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309929) (lf 999903577189629984) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483101701) (lf 12080734260) (lf 891813893100847152) (lf 2483101701)) (node (lf 12416508041) (lf 109958276907062) (lf 12416508041) (lf 12416508041)) (node (lf 12175328513094792527882) (lf 1103492971191943216) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 991349) (lf 747678904554356756) (lf 991349) (lf 991349))) (node (node (lf 647199) (lf 125351439925259) (lf 7969903274725300846660) (lf 647199)) (node (lf 12819226795) (lf 12885770304) (lf 12819226795) (lf 12819226795)) (node (lf 102762974708232082422267924) (lf 7453160220494521352200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3522841) (lf 882787994900365334) (lf 3522841) (lf 3522841))) (node (node (lf 954862087049461892) (lf 9150503880653881835548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439015923739) (lf 136353669906516) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 891787499989942280) (lf 53332690018337) (lf 53332690018337)) (node (lf 3547567) (lf 855768595756744730) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 8855473077860397006892) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 1103478675661520916) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454227529) (lf 6272640659568023879692) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539313) (lf 747687703466000420) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221798021) (lf 900822189384204346) (lf 972881985465417790) (lf 13221798021)) (node (lf 102816082665643) (lf 1080989262411497526) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 1103490773510832196) (lf 130305886871693) (lf 130305886871693)) (node (lf 16645021926) (lf 738671708118220820) (lf 16645021926) (lf 16645021926))) (node (node (lf 1695919) (lf 1117024657037197323) (lf 1071967769371410506) (lf 1695919)) (node (lf 16174686383) (lf 8486529204579442917448) (lf 16174686383) (lf 16174686383)) (node (lf 6376022087) (lf 891787497707929608) (lf 6376022087) (lf 6376022087)) (node (lf 3227941) (lf 7969741119849947774998) (lf 3227941) (lf 3227941))) (node (node (lf 5972959253) (lf 8855464061865049227292) (lf 5972959253) (lf 5972959253)) (node (lf 35738356211743) (lf 15301689444) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 6493920523659648335884) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 90165322481696) (lf 3457357) (lf 3457357))) (node (node (lf 2885984291) (lf 7822320306140008218676) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 134700241387542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 7305703363693911605260) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 90166933454884) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 1116998270033264704) (lf 999917876880851032) (lf 106507)) (node (lf 1351106279510409228) (lf 109963645616186) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 134706147213416) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 792714905257377812) (lf 3187075) (lf 3187075))) (node (node (lf 96766755176584) (lf 9150359765465805717532) (lf 96766755176584) (lf 96766755176584)) (node (lf 3959873587) (lf 9150539935839179931724) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 6494019600652427411464) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522861) (lf 101165136740374) (lf 3522861) (lf 3522861))) (node (node (lf 12550643867) (lf 9150395803058917769260) (lf 12550643867) (lf 12550643867)) (node (lf 106115691389105) (lf 1103466580228128776) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 6493929530858903093260) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3318163) (lf 891809487940616224) (lf 3318163) (lf 3318163))) (node (node (lf 10773132750418740527108) (lf 9150539922645040398388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 16442523680) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 855760901994168332) (lf 1974385) (lf 1974385)) (node (lf 10470121500) (lf 7969849215037097885734) (lf 10470121500) (lf 10470121500)))))) (node (node (node (node (node (lf 90117) (lf 900814488306286603) (lf 7969885243834116915238) (lf 90117)) (node (lf 125905692565667) (lf 8486529193584326639668) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 134702523777060) (lf 48933703852103) (lf 48933703852103)) (node (lf 1657386792662138960) (lf 909804095912099852) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1269899) (lf 1008916276754251848) (lf 130854232637544) (lf 1269899)) (node (lf 130303739125925) (lf 8855392020763685584954) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 6051162634893771505672) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 101165002522644) (lf 3350935) (lf 3350935))) (node (node (lf 10403094675) (lf 8412526031313100505116) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 8486529206778466173004) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 7231916385199915925512) (lf 8120967257) (lf 8120967257)) (node (lf 3309873) (lf 7231979443291280621590) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 1080958476085542956) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953518256) (lf 1103478674856214536) (lf 12953518256) (lf 12953518256)) (node (lf 61029942616135) (lf 675616916899020812) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375461) (lf 104465953177632) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597575) (lf 954862086109429812) (lf 7231979454286396899370) (lf 1597575)) (node (lf 10847144907794593103878) (lf 12482723894) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 1103512761730449446) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 7969669061156398088212) (lf 2023669) (lf 2023669))) (node (node (lf 6346382602072256233604) (lf 1080980466318344203) (lf 999903577189777470) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (node (lf 696403) (lf 666607518621007880) (lf 696403) (lf 696403)) (node (lf 3293453) (lf 1071938082557460500) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 8412580074508629049372) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 1026937270387376212) (lf 34638307581975) (lf 34638307581975)) (node (lf 14899888282) (lf 7969849198544423469064) (lf 14899888282) (lf 14899888282)) (node (lf 3522875) (lf 909809593470238742) (lf 3522875) (lf 3522875))) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1103475376589717516) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 972854491231813644) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 107759119400992) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 116557292929078) (lf 8781505959779352690736) (lf 4630683653)) (node (lf 828759099600830600) (lf 112157300195382) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 1103512762401538096) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 882786895388737556) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 15301959780) (lf 909835983359918150) (lf 1302673)) (node (lf 1450033) (lf 918844282260521032) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 8781325793804024987656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326235) (lf 6272631657866327261206) (lf 3326235) (lf 3326235))) (node (node (lf 86871553228934) (lf 8855392004271011168284) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 8855473106447699329120) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401054597152) (lf 74773770665992) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162439) (lf 7305676349792728727578) (lf 3162439) (lf 3162439))) (node (node (lf 4362346527) (lf 9150666019036560490540) (lf 4362346527) (lf 4362346527)) (node (lf 117111747322053) (lf 1103500665894404116) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196226605860044872) (lf 6494019602851450667020) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3252619) (lf 7969759141945038684196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 1080966174479351866) (lf 107764488208452) (lf 1122439)) (node (lf 837765199746654346) (lf 15435874358) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062962225558880396) (lf 1103500669249847366) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1693419988130267224) (lf 7305658332095684329492) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3288473613) (lf 16644137080) (lf 1071978764487688286) (lf 3288473613)) (node (lf 132504104607917) (lf 8855473093253559795784) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 6272631650169745866760) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 828755799991205910) (lf 3260711) (lf 3260711))) (node (node (lf 1261056276323024904) (lf 9150620974244193681436) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 864796144299262110) (lf 1117019159479009382) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 891803990382395424) (lf 3244369) (lf 3244369))) (node (node (lf 11476967587) (lf 7822338320538517733428) (lf 11476967587) (lf 11476967587)) (node (lf 6912811079) (lf 134701314785312) (lf 6912811079) (lf 6912811079)) (node (lf 61030076833839) (lf 8781442889593360089100) (lf 61030076833839) (lf 61030076833839)) (node (lf 3383707) (lf 855785095410728998) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 1026915279751708683) (lf 91266445082662) (lf 286731)) (node (lf 15369347237) (lf 125356405981236) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 1103500666968145956) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186156) (lf 1071933684510949388) (lf 16175186156) (lf 16175186156))) (node (node (lf 42333143932933) (lf 1080973871060746312) (lf 882809987549134910) (lf 42333143932933)) (node (lf 130304007577741) (lf 9150611983537613340730) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 7305541231908302716936) (lf 62128917192783) (lf 62128917192783)) (node (lf 3514795) (lf 855765298430066708) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 9150395794262824747036) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703204) (lf 125358016593996) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930377) (lf 855785093397463048) (lf 136904298930377) (lf 136904298930377)) (node (lf 3424565) (lf 8191210135125922136086) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305635348) (lf 102266124582956) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033746499) (lf 1103490769484300296) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 828747003226963980) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 118759604551712) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 1026919680415924276) (lf 855777394668585002) (lf 1335443)) (node (lf 15503581351) (lf 1080969471201902646) (lf 15503581351) (lf 15503581351)) (node (lf 118760746303684) (lf 1103490771766001706) (lf 118760746303684) (lf 118760746303684)) (node (lf 2023651) (lf 6125012668180596998164) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 14228217940) (lf 972881980096708670) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 8855446067257749012544) (lf 7449468967) (lf 7449468967)) (node (lf 1728707) (lf 6124994647185017716744) (lf 1728707) (lf 1728707)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 9150449837458353291292) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 1035944469642133588) (lf 12953526453) (lf 12953526453)) (node (lf 6510338127) (lf 882780299124572168) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 82470352060438) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8855446056262632734764) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 134699570298892) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 6272631652368769122316) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244399) (lf 108858631045152) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 126453166161974) (lf 891809490222497840) (lf 11074084997)) (node (lf 101166882275464) (lf 116555346772022) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104516) (lf 16443179088) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8121147495) (lf 972858889278324756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 15435874315) (lf 1071965570347958342) (lf 1433739)) (node (lf 11215908654132681342992) (lf 8265096218100487585864) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 7305604282303086018568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3522845) (lf 738672807629848598) (lf 3522845) (lf 3522845))) (node (node (lf 2214780949) (lf 8486511165991677591580) (lf 2214780949) (lf 2214780949)) (node (lf 104466155389082) (lf 131956428636256) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101313240) (lf 1071931485487693832) (lf 15101313240) (lf 15101313240)) (node (lf 3342663) (lf 101165405175834) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 1080962874132054068) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 134700240994326) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 7305676342096147333132) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3473785) (lf 7969786163542802956324) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122313) (lf 900825487650652224) (lf 999907981276201030) (lf 1122313)) (node (lf 26941055131685) (lf 16107044918) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 134703731245130) (lf 5436465223) (lf 5436465223)) (node (lf 1121531563521802424) (lf 6494019607249497178132) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957257) (lf 7084324429206577840156) (lf 5435957257) (lf 5435957257)) (node (lf 16174686353) (lf 1117002666804592712) (lf 16174686353) (lf 16174686353)) (node (lf 729173) (lf 738665112659066888) (lf 729173) (lf 729173)) (node (lf 3195179) (lf 7305703369191469744150) (lf 3195179) (lf 3195179))) (node (node (lf 10404098780955983101962) (lf 9150666010240467468316) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105565935485086) (lf 1117024657037197418) (lf 105565935485086) (lf 105565935485086)) (node (lf 13134604255219359170628) (lf 666609717644263436) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391829) (lf 855777391849848864) (lf 3391829) (lf 3391829))) (node (node (lf 12013854883) (lf 9150503893848021368884) (lf 12013854883) (lf 12013854883)) (node (lf 127007083520195) (lf 134702925594656) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192058031) (lf 101164465651724) (lf 132507192058031) (lf 132507192058031)) (node (lf 85771235541020) (lf 101166210482214) (lf 85771235541020) (lf 85771235541020))))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 1071947978162110502) (lf 1106053)) (node (lf 99517413499013) (lf 1116991671688314932) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 101166210785318) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175169712) (lf 6124994653782087483412) (lf 16175169712) (lf 16175169712))) (node (node (lf 81000834017446539126980612) (lf 112157300195339) (lf 7969885257028256448574) (lf 81000834017446539126980612)) (node (lf 1062946280693907596) (lf 9150666026733141884986) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 666607513789169672) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 891794095449096212) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 954848888547098652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 126457528238156) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006204616) (lf 972878683709308936) (lf 136354006204616) (lf 136354006204616)) (node (lf 3359031) (lf 882787995705966614) (lf 3359031) (lf 3359031))) (node (node (lf 86322065875085) (lf 109962706092076) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 1103503963624030216) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 8781343810401557757964) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178857) (lf 891817184522125344) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 12080021511) (lf 8191264189316566958122) (lf 1089541)) (node (lf 11208532105) (lf 1008916274136809526) (lf 11208532105) (lf 11208532105)) (node (lf 118760746287240) (lf 1103486374122078256) (lf 118760746287240) (lf 118760746287240)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 15033171975) (lf 891820483728162884) (lf 385035)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 7010438362724686807048) (lf 48933972254741) (lf 48933972254741)) (node (lf 3408153) (lf 792716001010778134) (lf 3408153) (lf 3408153))) (node (node (lf 810733704834072708) (lf 109961632350236) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261812) (lf 14227947604) (lf 136352328261812) (lf 136352328261812)) (node (lf 123160269275294) (lf 891787498379329544) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473729) (lf 747682203089240090) (lf 3473729) (lf 3473729))) (node (node (lf 6375858207) (lf 1026915280154820652) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 134700106776596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243913) (lf 738667310071709708) (lf 62129454243913) (lf 62129454243913)) (node (lf 3408241) (lf 130849266532384) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221601413) (lf 1105974) (lf 1071953475720249392) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 123152416636982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920055308) (lf 104461457227838) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 136347495776267) (lf 999907975907491910) (lf 1695879)) (node (lf 11879702701) (lf 116561655005256) (lf 11879702701) (lf 11879702701)) (node (lf 6376071239) (lf 101164196823048) (lf 6376071239) (lf 6376071239)) (node (lf 3277089) (lf 828753600967917590) (lf 3277089) (lf 3277089))) (node (node (lf 5972959255) (lf 123155772080156) (lf 5972959255) (lf 5972959255)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 792723697592205344) (lf 3342667) (lf 3342667))) (node (node (lf 87046201075363972919820304) (lf 9150449850652492824628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182341) (lf 134702523662358) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 8191120057635816423436) (lf 16175177933) (lf 16175177933)) (node (lf 3219847) (lf 855774096133701668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490069641) (lf 954868683447631936) (lf 118759604551760) (lf 13490069641)) (node (lf 1351106279510458404) (lf 7527172404258653405242) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 134704670769240) (lf 6375989323) (lf 6375989323)) (node (lf 2007277) (lf 828759098391920660) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 8412490002516081475612) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 729161) (lf 7453232278088559411208) (lf 729161) (lf 729161)) (node (lf 3440941) (lf 855785094336987158) (lf 3440941) (lf 3440941))) (node (node (lf 10671595675) (lf 8412526040109193527340) (lf 10671595675) (lf 10671595675)) (node (lf 175926223028272) (lf 1103458883646619656) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 6051207673089068548108) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539285) (lf 101166881308704) (lf 3539285) (lf 3539285))) (node (node (lf 8338730055520019054755) (lf 8486457135990288580660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 16442327072) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131957436039342) (lf 7453340366678639755276) (lf 131957436039342) (lf 131957436039342)) (node (lf 1026906486276390940) (lf 1071957877524906022) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1597573) (lf 98965375074356) (lf 792726999885283370) (lf 1597573)) (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 134701315129382) (lf 48933703852041) (lf 48933703852041)) (node (lf 811091) (lf 7231799298206673846292) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 1008922871206674443) (lf 909831583702794302) (lf 112711552868493)) (node (lf 3288719403) (lf 7822338327135587500096) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 7305577260705321746440) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326217) (lf 972858889278717972) (lf 3326217) (lf 3326217))) (node (node (lf 3557007381) (lf 1116978477548355612) (lf 3557007381) (lf 3557007381)) (node (lf 1098979476296319140) (lf 131955086458956) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967005339) (lf 7231979435594699227144) (lf 14967005339) (lf 14967005339)) (node (lf 3359035) (lf 891795194960723990) (lf 3359035) (lf 3359035))) (node (node (lf 86321998758028) (lf 112161729380396) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1103464381473275916) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 855760899175350284) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342697) (lf 104460584468512) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630585349) (lf 102263909990454) (lf 972878686393663536) (lf 4630585349)) (node (lf 12416589989) (lf 1080973869248479286) (lf 12416589989) (lf 12416589989)) (node (lf 13893214411) (lf 134701986218032) (lf 13893214411) (lf 13893214411)) (node (lf 958565) (lf 765693303332274196) (lf 958565) (lf 958565))) (node (node (lf 647215) (lf 1080989262411497483) (lf 972885277557784644) (lf 647215)) (node (lf 16040452267) (lf 9150666030031676768320) (lf 16040452267) (lf 16040452267)) (node (lf 12544308434414017740820) (lf 675614716265152520) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162395) (lf 82468741054486) (lf 3162395) (lf 3162395))) (node (node (lf 7822230220957683957892) (lf 112160655638556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1414164371814629418) (lf 1026943867457142880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 8781541966586139164680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178821) (lf 891797393312579610) (lf 3178821) (lf 3178821))) (node (node (lf 12819095703) (lf 9150620983040286703660) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 134702523645972) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 6494001588452941152268) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 7010528450110397169700) (lf 3359091) (lf 3359091)))) (node (node (node (lf 73735) (lf 954865384912748602) (lf 104465953521726) (lf 73735)) (node (lf 102815948431523) (lf 1117018059967332406) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 134703328395332) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 738671709728833556) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 16107266160) (lf 118754235842640) (lf 7600842271574581133446)) (node (lf 132504104607919) (lf 1026930673317609544) (lf 132504104607919) (lf 132504104607919)) (node (lf 5570617367) (lf 74772159660040) (lf 5570617367) (lf 5570617367)) (node (lf 3326245) (lf 8191102048734865047574) (lf 3326245) (lf 3326245))) (node (node (lf 5972860937) (lf 9150611967044938924060) (lf 5972860937) (lf 5972860937)) (node (lf 96111964126363120197550110) (lf 9150666049822886068324) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 828743704692031500) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 90166933094432) (lf 3490125) (lf 3490125))) (node (node (lf 3422855203) (lf 8412616116499787612212) (lf 3422855203) (lf 3422855203)) (node (lf 8412670170696942895236) (lf 1103500666028621846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906480301) (lf 7453277316283856453644) (lf 15906480301) (lf 15906480301)) (node (lf 3441021) (lf 1071946878650482724) (lf 3441021) (lf 3441021)))) (node (node (node (lf 221195) (lf 12886007872) (lf 118759604682840) (lf 221195)) (node (lf 97318390292645) (lf 7822338323837052616762) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 5460866824533992112136) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 8781442893991406600212) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 116561923440716) (lf 3691405331) (lf 3691405331)) (node (lf 6510288981) (lf 7231889363602151653384) (lf 6510288981) (lf 6510288981)) (node (lf 3178801) (lf 972878684648833046) (lf 3178801) (lf 3178801))) (node (node (lf 12550660251) (lf 98967589650476) (lf 12550660251) (lf 12550660251)) (node (lf 106115624272048) (lf 134699301470216) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099004218327990436) (lf 7231799293808627335180) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375457) (lf 96762392346656) (lf 3375457) (lf 3375457))) (node (node (lf 10773348923200854310916) (lf 116560312827956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 134706147213344) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 7453367388276404027404) (lf 62129856913489) (lf 62129856913489)) (node (lf 810742500255236140) (lf 855775195645329446) (lf 810742500255236140) (lf 810742500255236140)))))) (node (node (node (node (node (lf 155653) (lf 954857684640038923) (lf 8191246172719034187814) (lf 155653)) (node (lf 125906229436579) (lf 1026919678201331764) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874311) (lf 1103489671851704356) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657386792662138928) (lf 909804097522712588) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1400971) (lf 1026930672914726923) (lf 7305793463174249873470) (lf 1400971)) (node (lf 130303739125901) (lf 9150539925943575281722) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 6272523563778688778248) (lf 16040845519) (lf 16040845519)) (node (lf 3416479) (lf 972878684514615316) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 8486313007608072929308) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 1026932872340865100) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 7305703361494888349704) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326257) (lf 7305766419586253045782) (lf 3326257) (lf 3326257))) (node (node (lf 18143888236557) (lf 1116987273641377836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 134702523547656) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 8781325796003048243212) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 107764488110112) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 954862086377865268) (lf 7305766430581369323562) (lf 1204363)) (node (lf 10847144912193109417990) (lf 900825483422728246) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 1103478677137915946) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007267) (lf 675621314945531924) (lf 2007267) (lf 2007267))) (node (node (lf 7526974222789667537028) (lf 1080980468130512980) (lf 104460584615998) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 8412724209487914467392) (lf 4228243499) (lf 4228243499)) (node (lf 1745107) (lf 5682272789415183171592) (lf 1745107) (lf 1745107)) (node (lf 3326221) (lf 693636808134836246) (lf 3326221) (lf 3326221))) (node (node (lf 99516339626131) (lf 8486367050803601473564) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 8855464092651374805076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14899822746) (lf 8191210127429340741640) (lf 14899822746) (lf 14899822746)) (node (lf 3211583) (lf 7969903249436533407766) (lf 3211583) (lf 3211583))) (node (node (lf 4228128799) (lf 116559775957036) (lf 4228128799) (lf 4228128799)) (node (lf 55530505150531) (lf 1103478675124649996) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108012517094375590) (lf 999876089398689804) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 1071964470836232224) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630814725) (lf 123154362794038) (lf 7305793455477668479024) (lf 4630814725)) (node (lf 101166882275492) (lf 1117004865827602486) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 134703329247300) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 891794094777696276) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 126453166194790) (lf 8781560015069509140550) (lf 1433745)) (node (lf 62126769446959) (lf 8855355999663247949896) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 693629111553441800) (lf 119311307415701) (lf 119311307415701)) (node (lf 3391773) (lf 6493992586751244533782) (lf 3391773) (lf 3391773))) (node (node (lf 86871553228934) (lf 9150539909450900865052) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816351084699) (lf 126458870415456) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101313240) (lf 8191327221019652587528) (lf 15101313240) (lf 15101313240)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591))) (node (node (lf 6509830175) (lf 136350985551916) (lf 6509830175) (lf 6509830175)) (node (lf 125907840344261) (lf 134700107366420) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282196226605860028488) (lf 828755799320117260) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408249) (lf 8191120070829955956772) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 1116994971498381370) (lf 107764488405060) (lf 1237127)) (node (lf 837764100167843978) (lf 136347495776310) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131000460) (lf 134703462809670) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905775325369) (lf 747678907372978196) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 6641602571436743295004) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 9150620998433449492552) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 6493992579054663139336) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 7010528442413815775254) (lf 3309863) (lf 3309863))) (node (node (lf 1261056276323008520) (lf 126454307012636) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 105565935583406) (lf 9150666050922397696102) (lf 105565935583406) (lf 105565935583406)) (node (lf 1035953273856082082) (lf 666609716033650700) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3293521) (lf 91264834125856) (lf 3293521) (lf 3293521))) (node (node (lf 12013838499) (lf 8412634130898297126964) (lf 12013838499) (lf 12013838499)) (node (lf 6912860231) (lf 134701985955872) (lf 6912860231) (lf 6912860231)) (node (lf 13503521126143398363182) (lf 882806691430170636) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 774704907143184412) (lf 882806693175001126) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548875) (lf 1035922481624170540) (lf 1071947978161913894) (lf 548875)) (node (lf 12148056197) (lf 8855473082258443518004) (lf 12148056197) (lf 12148056197)) (node (lf 57729259986953) (lf 134701181108260) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124990128) (lf 5682272796012252938260) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 42334217805837) (lf 1117002667811340360) (lf 8781532989073698357310) (lf 42334217805837)) (node (lf 130303739076749) (lf 125356808634426) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 7453115184498247565320) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 855765300040679444) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 98966515908636) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460461703188) (lf 1035940071595622476) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1117015867454554312) (lf 882806691161735176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3473717) (lf 855766399552307222) (lf 3473717) (lf 3473717))) (node (node (lf 1279039888305635340) (lf 8265006130714777223212) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5570617411) (lf 1103492968507588616) (lf 5570617411) (lf 5570617411)) (node (lf 108203214782563847118798918) (lf 7010456379322219577356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 12348882976) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 98965375500340) (lf 8781505956480817807402) (lf 1597587)) (node (lf 1035923583015338118) (lf 1116998268757737526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514207752328) (lf 134701583564842) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 6272586620770541846548) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 1026943867054456843) (lf 8781623061066245931070) (lf 139275)) (node (lf 7449600047) (lf 9150593972437638709312) (lf 7449600047) (lf 7449600047)) (node (lf 1728659) (lf 6272568599774962565128) (lf 1728659) (lf 1728659)) (node (lf 3260687) (lf 738672804677025814) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184565) (lf 9150621005030519259220) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338079) (lf 7969876220142187741192) (lf 6510338079) (lf 6510338079)) (node (lf 3375425) (lf 972859989864153110) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 9150593961442522431532) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 1103500665357533196) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 6493992581253686394892) (lf 66527500755045) (lf 66527500755045)) (node (lf 3285391) (lf 1071965570347876384) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 131950724382774) (lf 972874282441506864) (lf 13221568645)) (node (lf 101166882259080) (lf 1080980466318344246) (lf 101166882259080) (lf 101166882259080)) (node (lf 12248998395249496195084) (lf 134704671424600) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 991351) (lf 81370840039444) (lf 991351) (lf 991351))) (node (node (lf 1695883) (lf 15436177510) (lf 8191327255104513048646) (lf 1695883)) (node (lf 11216124826914795126800) (lf 954873079279550536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098995421161226388) (lf 7453178234893030866952) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178785) (lf 738672809240461334) (lf 3178785) (lf 3178785))) (node (node (lf 1543675913) (lf 1008892085552283676) (lf 1543675913) (lf 1543675913)) (node (lf 102816283967642) (lf 136354475212896) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843416) (lf 5534689831825006821388) (lf 1843416) (lf 1843416)) (node (lf 3457353) (lf 7305766421785276301338) (lf 3457353) (lf 3457353))) (node (node (lf 4362346513) (lf 12080037940) (lf 4362346513) (lf 4362346513)) (node (lf 125908377247941) (lf 1103472078725873686) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545428901930) (lf 7453250294686092181516) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506553) (lf 792723701350400036) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 900825483422728203) (lf 108864000032838) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 16643981366) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 134704670638160) (lf 6376005711) (lf 6376005711)) (node (lf 1121531563521802424) (lf 7010528441314304147476) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 7527046286976412385308) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 13422641224) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967257) (lf 6272640657369000624136) (lf 8120967257) (lf 8120967257)) (node (lf 3244331) (lf 792716003158392854) (lf 3244331) (lf 3244331))) (node (node (lf 10404224882845061103626) (lf 131951865233436) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015844126878) (lf 16107044970) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604255219359170596) (lf 8781316788803793485836) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424597) (lf 891806189405683744) (lf 3424597) (lf 3424597))) (node (node (lf 15235080355) (lf 112162266251316) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 134703328296992) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957436235982) (lf 972878683977744396) (lf 131957436235982) (lf 131957436235982)) (node (lf 837755301926486044) (lf 972878685722574886) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 7010555475006696325162) (lf 1138821)) (node (lf 125906229502117) (lf 12080463924) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 134702523793446) (lf 57730333745221) (lf 57730333745221)) (node (lf 974947) (lf 6272568606372032331796) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136398098442) (lf 1080976070084001868) (lf 8191246185913173721150) (lf 81000834017453136398098442)) (node (lf 1062944631225090188) (lf 131953878499386) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 6493920521460625080328) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 891794097059708948) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 1026906483658768412) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 1117004865827848268) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354476007624) (lf 999900281473581064) (lf 136354476007624) (lf 136354476007624)) (node (lf 3408183) (lf 7969876227838769135638) (lf 3408183) (lf 3408183))) (node (node (lf 86321998758028) (lf 8265060173910305767468) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 134699302060040) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 738667307118886924) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211625) (lf 104458973855776) (lf 3211625) (lf 3211625)))) (node (node (node (lf 872488965) (lf 12080701492) (lf 909820590197129258) (lf 872488965)) (node (lf 12416589991) (lf 1026930672914726966) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1103489672657010736) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 693635711844433940) (lf 1728691) (lf 1728691))) (node (node (lf 647179) (lf 15033491552) (lf 7969885260326791331908) (lf 647179)) (node (lf 16040468655) (lf 126456722931776) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623812) (lf 7231799291609604079624) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3424537) (lf 101165136347158) (lf 3424537) (lf 3424537))) (node (node (lf 954848892909928580) (lf 8412634117704157593628) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 9150666041026793046100) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 765696601867157530) (lf 3506497) (lf 3506497))) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 1103472078591655956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500755017) (lf 7969732107153134878732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457393) (lf 828753601907441700) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074183301) (lf 1138742) (lf 891817192172601406) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 15033172022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1071961172771455038) (lf 130305886871749) (lf 130305886871749)) (node (lf 974903) (lf 7305649324896429572116) (lf 974903) (lf 974903))) (node (node (lf 1433759) (lf 136348770959466) (lf 8781650087062056714310) (lf 1433759)) (node (lf 132503030849709) (lf 9150593976835685220424) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376071191) (lf 855758700152094728) (lf 6376071191) (lf 6376071191)) (node (lf 3178789) (lf 7010510428015306260502) (lf 3178789) (lf 3178789))) (node (node (lf 5972877321) (lf 8486529180390187106332) (lf 5972877321) (lf 5972877321)) (node (lf 35738356244527) (lf 1080989262411546724) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806339) (lf 6124985642184786214924) (lf 6778806339) (lf 6778806339)) (node (lf 3375437) (lf 101166075904032) (lf 3375437) (lf 3375437))) (node (node (lf 1335331) (lf 105565196386356) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 1103489670912180246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177901) (lf 765688909446594572) (lf 16175177901) (lf 16175177901)) (node (lf 3375485) (lf 882795693897973796) (lf 3375485) (lf 3375485)))) (node (node (node (lf 900799099506311300) (lf 1008911878976176192) (lf 12348883024) (lf 900799099506311300)) (node (lf 1351106279510458380) (lf 8855337977568157040698) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 1103512765085892696) (lf 6375989319) (lf 6375989319)) (node (lf 1999084) (lf 7305703368091958116372) (lf 1999084) (lf 1999084))) (node (node (lf 11879456909) (lf 774704904928591900) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 954875278302806092) (lf 3959857203) (lf 3959857203)) (node (lf 991321) (lf 8191102041038283653128) (lf 991321) (lf 991321)) (node (lf 3457325) (lf 882806692101259286) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 810742498040643628) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028256) (lf 1103463281693196296) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307497435301) (lf 6124994649384040972300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359063) (lf 855780690384781344) (lf 3359063) (lf 3359063))) (node (node (lf 1351717) (lf 954862084163272756) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 134704670638112) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1080995317645164718) (lf 855760900383555596) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85771235967004) (lf 7305766428382346068006) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1138823) (lf 837768496066019380) (lf 891813892698193962) (lf 1138823)) (node (lf 1368103) (lf 1008908577555300406) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1103500667102363686) (lf 57729796874249) (lf 57729796874249)) (node (lf 811059) (lf 7305586274501646270484) (lf 811059) (lf 811059))) (node (node (lf 95118293049477) (lf 1026937269984591883) (lf 7969903271426765963326) (lf 95118293049477)) (node (lf 3288719399) (lf 9150503900445091135552) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 666607517010395144) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 999880487445594132) (lf 3178765) (lf 3178765))) (node (node (lf 5704491029) (lf 10469425180) (lf 5704491029) (lf 5704491029)) (node (lf 1098979476296319124) (lf 136353133035596) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14966939803) (lf 7305766411889671651336) (lf 14966939803) (lf 14966939803)) (node (lf 3391803) (lf 7969885235038023893014) (lf 3391803) (lf 3391803))) (node (node (lf 10537304204) (lf 8412670155297269645356) (lf 10537304204) (lf 10537304204)) (node (lf 14161633475) (lf 76973665943564) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 891789696731185164) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359083) (lf 1071961172301299744) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 105562176487478) (lf 1071957878195994672) (lf 1409392645)) (node (lf 11879620745) (lf 1117002666804314166) (lf 11879620745) (lf 11879620745)) (node (lf 13758980291) (lf 1103500667773452336) (lf 13758980291) (lf 13758980291)) (node (lf 958549) (lf 792714901499150356) (lf 958549) (lf 958549))) (node (node (lf 81605370723245044590002182) (lf 1080989264223535204) (lf 107759119499332) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 131954281152576) (lf 12819226791) (lf 12819226791)) (node (lf 12544308436063486509076) (lf 7969669054559328321544) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195163) (lf 972859988789952534) (lf 3195163) (lf 3195163))) (node (node (lf 954862087519248516) (lf 8412670146501176623132) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1414164371814629402) (lf 9150612004428334268512) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287299617) (lf 8191264170624869285896) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195205) (lf 828753601236353050) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 126455380754476) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 1103489670777962516) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642313) (lf 828753600296828940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424627) (lf 7305676355290286866468) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 1026922976333217803) (lf 1071961177267748926) (lf 188423)) (node (lf 102816082649251) (lf 15301640246) (lf 102816082649251) (lf 102816082649251)) (node (lf 129756131049668) (lf 1103500669115629636) (lf 129756131049668) (lf 129756131049668)) (node (lf 13872496543863466164312) (lf 8781388850795878055956) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187857) (lf 16643981319) (lf 1071975465952673872) (lf 1187857)) (node (lf 12953460909) (lf 8855464086054305038408) (lf 12953460909) (lf 12953460909)) (node (lf 6375923735) (lf 972852292208558088) (lf 6375923735) (lf 6375923735)) (node (lf 3162407) (lf 747680008495218710) (lf 3162407) (lf 3162407))) (node (node (lf 5972959241) (lf 125354795368476) (lf 5972959241) (lf 5972959241)) (node (lf 11732412989545260630046) (lf 131956697071716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (node (lf 3539277) (lf 1071946878649925664) (lf 3539277) (lf 3539277))) (node (node (lf 6644080675) (lf 8486403092794760036404) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172895966150788) (lf 134700241584150) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994217999302828) (lf 792710505600253964) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3473789) (lf 828755801064947750) (lf 3473789) (lf 3473789)))) (node (node (node (lf 352267) (lf 12886040640) (lf 1071975470918910040) (lf 352267)) (node (lf 97318390292621) (lf 8855355991966666555450) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 5534653800828964536328) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 855785094202769428) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 7084360458003596869660) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 1008918473831350348) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865737) (lf 7305676339897124077576) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 999900282413105174) (lf 3211569) (lf 3211569))) (node (node (lf 12550627475) (lf 864785690750533676) (lf 12550627475) (lf 12550627475)) (node (lf 12953567416) (lf 1103472077786349576) (lf 12953567416) (lf 12953567416)) (node (lf 9003074083391570215076) (lf 7305586270103599759372) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 999895880608120864) (lf 3408225) (lf 3408225))) (node (node (lf 11611185315) (lf 1008905279691817012) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964805) (lf 1103473179177041956) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 7969876222341210996748) (lf 62129856913457) (lf 62129856913457)) (node (lf 94567328563244) (lf 8781505954281794551846) (lf 94567328563244) (lf 94567328563244)))))) (node (node (node (node (node (lf 286725) (lf 954857688331354156) (lf 909818391173873702) (lf 286725)) (node (lf 12148121765) (lf 8855464075059188760628) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 1103490771363348516) (lf 44535120453641) (lf 44535120453641)) (node (lf 1657386792259289136) (lf 8781559983183671934988) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1663115) (lf 109958276907019) (lf 882809985938522174) (lf 1663115)) (node (lf 97318390243469) (lf 116560715481146) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 6493884492663606050824) (lf 53331750412365) (lf 53331750412365)) (node (lf 3449251) (lf 101165002719252) (lf 3449251) (lf 3449251))) (node (node (lf 14161191059) (lf 810733701947621404) (lf 14161191059) (lf 14161191059)) (node (lf 837768498751226002) (lf 8855464088253328293964) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136904298930389) (lf 792708306576998408) (lf 136904298930389) (lf 136904298930389)) (node (lf 3375413) (lf 855766397941694486) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 11543167020) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1103486371437723656) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 6125012663782550487052) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424613) (lf 108863999754272) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335435) (lf 1008905281637974068) (lf 7453340383171314171946) (lf 1335435)) (node (lf 11745419427) (lf 918839882200645686) (lf 11745419427) (lf 11745419427)) (node (lf 119310502125705) (lf 855777395541000234) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007251) (lf 8781325800401094754324) (lf 2007251) (lf 2007251))) (node (node (lf 7527046280383705464964) (lf 1117009265149542484) (lf 1071961172301447230) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8486511185782886891584) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 675614713043927048) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 6125012669280108625942) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 864776897476165660) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 9150611997831264501844) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14094516378) (lf 855758702970912776) (lf 14094516378) (lf 14094516378)) (node (lf 3277119) (lf 972859988790345750) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 8412724198492798189612) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1103489670241091596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720617126) (lf 76972793528332) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539307) (lf 909835981346619424) (lf 3539307) (lf 3539307)))) (node (node (node (lf 9463472261) (lf 125353654517814) (lf 882802289357127728) (lf 9463472261)) (node (lf 96768164659336) (lf 13690830902) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 134703463465030) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 909808493555613716) (lf 2007221) (lf 2007221))) (node (node (lf 1695889) (lf 1117019160754192486) (lf 972886377069412422) (lf 1695889)) (node (lf 62126769446957) (lf 9150503904843137646664) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109380) (lf 6272586614173472079880) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3440925) (lf 7010501420816051503126) (lf 3440925) (lf 3440925))) (node (node (lf 10134634630) (lf 116558702215196) (lf 10134634630) (lf 10134634630)) (node (lf 104466155454634) (lf 15033253984) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101313240) (lf 972852293282758664) (lf 15101313240) (lf 15101313240)) (node (lf 3227975) (lf 765696604417376282) (lf 3227975) (lf 3227975))) (node (node (lf 4362346525) (lf 918833285130797108) (lf 4362346525) (lf 4362346525)) (node (lf 125908377215173) (lf 1103512760522489876) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 7010528436916257636364) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424633) (lf 765702103586127908) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1071964475802632260) (lf 1368199)) (node (lf 837765199679471754) (lf 868406) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1103512763877933126) (lf 1695823) (lf 1695823)) (node (lf 136905708437720) (lf 747678908983590932) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 774704901438930972) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 126457259802696) (lf 12953460881) (lf 12953460881)) (node (lf 5973385289) (lf 7305649318299359805448) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 828759098526138390) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 1116978477548781596) (lf 1269787) (lf 1269787)) (node (lf 105565935583390) (lf 131956831289446) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 999890383049900064) (lf 3342673) (lf 3342673))) (node (node (lf 15235063971) (lf 918833287144243252) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 16443179040) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 891813890684928012) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 810733704162213916) (lf 891813892429758502) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 548899) (lf 94565113888779) (lf 999890383721447462) (lf 548899)) (node (lf 15369412773) (lf 9150620987438333214772) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852101) (lf 1103512761596231716) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507124990128) (lf 675621310113693716) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 7453376422963449479230) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 8855473085556978401338) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 8190984947447971807240) (lf 62127843418185) (lf 62127843418185)) (node (lf 3383707) (lf 882786896194338836) (lf 3383707) (lf 3383707))) (node (node (lf 12013756563) (lf 864776894657511452) (lf 12013756563) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 8855473095452583051340) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123159866671304) (lf 891813890416492552) (lf 123159866671304) (lf 123159866671304)) (node (lf 3506485) (lf 7305793441184017317910) (lf 3506485) (lf 3506485))) (node (node (lf 1279038238836817932) (lf 9150449846254446313516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 134699301863432) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 7305604284502109274124) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408231) (lf 130854232637472) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 1080962875944468532) (lf 7453367404769078444074) (lf 1597603)) (node (lf 11879637157) (lf 12885426230) (lf 11879637157) (lf 11879637157)) (node (lf 972888033719779464) (lf 134701583761450) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 123152416636939) (lf 999903577860980798) (lf 385041)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 6493929528659879837704) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 747680004065984534) (lf 3293455) (lf 3293455))) (node (node (lf 117110136348821) (lf 8486403079600620503068) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 126458065109076) (lf 16711622837) (lf 16711622837)) (node (lf 15101321423) (lf 882780300735184904) (lf 15101321423) (lf 15101321423)) (node (lf 3408193) (lf 8781623039076013375510) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 123156845821996) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128261) (lf 134699570495500) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273498697) (lf 7305649320498383061004) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309935) (lf 6979977248) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 136348502523958) (lf 972874283515314224) (lf 10000375941)) (node (lf 1400875) (lf 1117009263874179126) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 16443179112) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121147447) (lf 6125057704176870785044) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 131948912394251) (lf 972886378143219782) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 8855392028460266979400) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070629994644) (lf 8191047997842755108872) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211553) (lf 8781388851895389683734) (lf 3211553) (lf 3211553))) (node (node (lf 5972877333) (lf 8855446047466539712540) (lf 5972877333) (lf 5972877333)) (node (lf 855786745484361882) (lf 8855473108646722584676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 8191210137324945391642) (lf 3162443) (lf 3162443))) (node (node (lf 6509830161) (lf 9150422829054728552500) (lf 6509830161) (lf 6509830161)) (node (lf 117111747289221) (lf 1103473178237517846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 765688907835981836) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539321) (lf 101166076264484) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9731907717) (lf 900825487919087680) (lf 1071965575314260038) (lf 9731907717)) (node (lf 24741897609229) (lf 7379562422871689527354) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 16442523728) (lf 7449747535) (lf 7449747535)) (node (lf 136905573990584) (lf 7453250299084138692628) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5436088337) (lf 7822194192156302082076) (lf 5436088337) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 9150666034429723279432) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794713) (lf 828753600028393480) (lf 794713) (lf 794713)) (node (lf 3309867) (lf 792716004769005590) (lf 3309867) (lf 3309867))) (node (node (lf 87421711769747) (lf 136349911810076) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 16643981418) (lf 1581121) (lf 1581121)) (node (lf 13134604253569890156580) (lf 5682272791614206427148) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 909820588183601184) (lf 3473749) (lf 3473749))) (node (node (lf 12013887651) (lf 8265096207105371308084) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 134703462531104) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131957436235950) (lf 1071957875780075532) (lf 131957436235950) (lf 131957436235950)) (node (lf 900805696441352220) (lf 999900283486847014) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1204357) (lf 11543085067) (lf 7305703380186586021930) (lf 1204357)) (node (lf 125905692565637) (lf 9150666023434607001652) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 1103489671985922086) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 6493929535256949604372) (lf 974931) (lf 974931))) (node (node (lf 95118293082253) (lf 13690830859) (lf 891817186803892286) (lf 95118293082253)) (node (lf 1062946280693858444) (lf 136351925076026) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553310987325458780586000) (lf 828743704423596040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260681) (lf 8781541973183208931348) (lf 3260681) (lf 3260681))) (node (node (lf 3556941843) (lf 85769020948508) (lf 3556941843) (lf 3556941843)) (node (lf 99517816152213) (lf 13691076684) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454554312) (lf 101164197412872) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424567) (lf 882787997316579350) (lf 3424567) (lf 3424567))) (node (node (lf 10537353364) (lf 918828889097732140) (lf 10537353364) (lf 10537353364)) (node (lf 13624729795) (lf 1103512759717183496) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 765688905285763084) (lf 135805726941383) (lf 135805726941383)) (node (lf 3228009) (lf 972881979022753824) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409359877) (lf 12080021515) (lf 855785096081817648) (lf 1409359877)) (node (lf 11879637129) (lf 1035937872303685686) (lf 11879637129) (lf 11879637129)) (node (lf 12175202411205714526218) (lf 1103490772168654896) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1108019663920054450) (lf 7969687075554907602964) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 385055) (lf 15033524320) (lf 891820485338775620) (lf 385055)) (node (lf 11745452199) (lf 1116998268758081600) (lf 11745452199) (lf 11745452199)) (node (lf 12544308436063486623764) (lf 7305586267904576503816) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490073) (lf 855766396733489174) (lf 3490073) (lf 3490073))) (node (node (lf 954862087519248530) (lf 918820093004709916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 131955623329876) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 8191246156226359771144) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522881) (lf 101165404782618) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 1103473178103300116) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642341) (lf 738667311682322444) (lf 66528037642341) (lf 66528037642341)) (node (lf 3482023) (lf 7010510435711887654948) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 864793392365174842) (lf 104465953325118) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1035953265466703926) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 1103512763341062206) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7453223277486374420500) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 1138794) (lf 1071965570348154950) (lf 1695903)) (node (lf 12953460911) (lf 123158724870216) (lf 12953460911) (lf 12953460911)) (node (lf 5973270551) (lf 882780298318970888) (lf 5973270551) (lf 5973270551)) (node (lf 3195173) (lf 7305658333195195957270) (lf 3195173) (lf 3195173))) (node (node (lf 2214764553) (lf 1026906484061798428) (lf 2214764553) (lf 2214764553)) (node (lf 35738356244511) (lf 1117018059967381604) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778806307) (lf 6272559594774731063308) (lf 6778806307) (lf 6778806307)) (node (lf 3440973) (lf 891802890870751264) (lf 3440973) (lf 3440973))) (node (node (lf 2617548835) (lf 7527172400960118521908) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1103490770423824406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676941) (lf 8781415867995595816972) (lf 15906676941) (lf 15906676941)) (node (lf 3391869) (lf 891802893152731172) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 1026926274868150283) (lf 130854232637520) (lf 1138699)) (node (lf 1351104630041640972) (lf 9150485882748046737466) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 130849736343656) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 792714903646765076) (lf 3162371) (lf 3162371))) (node (node (lf 11879456905) (lf 8855211860285916020764) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 8855392030659290234956) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 8781397851398063046664) (lf 53332287332425) (lf 53332287332425)) (node (lf 3506477) (lf 891813891356016662) (lf 3506477) (lf 3506477))) (node (node (lf 10537361555) (lf 8855247897879028072492) (lf 10537361555) (lf 10537361555)) (node (lf 175926222913568) (lf 1103464381204840456) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260036) (lf 6272568601973985820684) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408215) (lf 882802288551657504) (lf 3408215) (lf 3408215))) (node (node (lf 55528894341157) (lf 8855392017465150701620) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 7852589088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 7969849200743446724620) (lf 131407076245678) (lf 131407076245678)) (node (lf 1116978478823964700) (lf 7453340380972290916390) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1204359) (lf 864790093830291508) (lf 972878685991010346) (lf 1204359)) (node (lf 56628540203047) (lf 1080966172666970166) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 1103503965637296166) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 7453160227091591118868) (lf 679987) (lf 679987))) (node (node (lf 112711552835717) (lf 1035944471588290644) (lf 909831585313407038) (lf 112711552835717)) (node (lf 4228259887) (lf 8412670166292385923136) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461164236816) (lf 7969660047360073564168) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3195149) (lf 81370840432660) (lf 3195149) (lf 3195149))) (node (node (lf 5704687637) (lf 102265050841116) (lf 5704687637) (lf 5704687637)) (node (lf 1098977826827436180) (lf 9150593983432754987092) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14161633435) (lf 7453340364479616499720) (lf 14161633435) (lf 14161633435)) (node (lf 3440955) (lf 891795196571336726) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 954857686116761644) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1103472078054785036) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 909804095509102604) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 891820483057057824) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 105562444922934) (lf 7969849220534656024624) (lf 2483134469)) (node (lf 12416491657) (lf 13422362678) (lf 12416491657) (lf 12416491657)) (node (lf 927853687049044106) (lf 1103503966308384816) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958517) (lf 101165002129428) (lf 958517) (lf 958517))) (node (node (lf 1187979) (lf 1117018061242564708) (lf 972885278631592004) (lf 1187979)) (node (lf 16040452263) (lf 136352327729216) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530437) (lf 8191029983444245594120) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244315) (lf 999881586956828694) (lf 3244315) (lf 3244315))) (node (node (lf 450583) (lf 8486457122796149047324) (lf 450583) (lf 450583)) (node (lf 1414162721943142426) (lf 125359358771296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457315920) (lf 972852292208951304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227973) (lf 7010510430214329516058) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 1116987273641803820) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 1103490770289606676) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282160193960349040712) (lf 7010510422517748121612) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506547) (lf 7453250307880231714852) (lf 3506547) (lf 3506547)))) (node (node (node (lf 319495) (lf 1026922978950807610) (lf 891820490707484740) (lf 319495)) (node (lf 6862972516324592599178) (lf 126450951569462) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713499443340) (lf 134703328591940) (lf 112713499443340) (lf 112713499443340)) (node (lf 1693419988264583272) (lf 6494001592850987663380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 16644104312) (lf 130849266532432) (lf 1140957193)) (node (lf 11879686289) (lf 9150611991234194735176) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856315781142) (lf 999873890375434248) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3211559) (lf 8781397859094644441110) (lf 3211559) (lf 3211559))) (node (node (lf 1261056276323024916) (lf 1035913683316555804) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691405487) (lf 136354743648356) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 101166210138144) (lf 3178833) (lf 3178833))) (node (node (lf 2886000675) (lf 8855337974269622157364) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 1103512760656707606) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1957999) (lf 7969786150348663422988) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 7010528451209908797478) (lf 3506557) (lf 3506557)))) (node (node (node (lf 614411) (lf 918844284475113544) (lf 122058139566174) (lf 614411)) (node (lf 130304007577771) (lf 9150503897146556252218) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 5682227753418909384712) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 882806691967041556) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 7527082315773431414812) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9150593979034708475980) (lf 12148170915) (lf 12148170915)) (node (lf 5973385289) (lf 7453250292487068925960) (lf 5973385289) (lf 5973385289)) (node (lf 3244337) (lf 101165136936982) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 918828887084285996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953567408) (lf 1103473177297993736) (lf 12953567408) (lf 12953567408)) (node (lf 1099008066820014244) (lf 7453160222693544607756) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490145) (lf 96764002959392) (lf 3490145) (lf 3490145))) (node (node (lf 12148056227) (lf 9150593965840568942644) (lf 12148056227) (lf 12148056227)) (node (lf 57729259987013) (lf 1103475378200330276) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856716849) (lf 7453376395475658784780) (lf 62129856716849) (lf 62129856716849)) (node (lf 837764092583575563) (lf 7453376409769309945894) (lf 837764092583575563) (lf 837764092583575563)))))))
set_option maxRecDepth 524288 in
private def p30417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x191c8905117872e445a873c06721cd1ba63748254a417175c33a518180ca4602904c101028f01940a346f58f6e1bd2375c5db0521088e02f86ed04461baa723ce47030a060c6b14e479b3e061c7235207853e03b41b882caa323464437543f780d20fda394c7790e511d4e39587528d771f4435d46e180f2038c138803f011d088e3e187d30db21b8437e81fb044616ac1665205805a0f72901c1030061467e01783dca30b10148cf4257a30a095a8e5c483239548062c080d50bdd43f604290fca2db0aec2fb40bd817a17fc8b651ff890216a28fec27101c645c28fdc569169d47e602f82228d5b1ab405e51f7888a2c0a8fac05f064646323a3c747012547ce16b80daa3e30b6406d51ef81b20db28f6c2b306d947ae2ff8498a3d317ec2f251e78e861a423dcc7b90e721cdc1bb4439871610e28c6d18d017945ce15191728ea31f4c3a851e5810a0abc06d46a780b602f435387d10d2201b4003917685cb0b9406d51e380ce0ac406d51cb857e472a490c371124147862f08964a3bf1a5437651dd81d211c433e51d988d2016c1c591d8a3b7016c8ecc40707cd475e3af8498a3ab03d430946b18d6202f28e9c0bd0d4e1f44348806c8873171c21c51d18a76443233ec40d00b619f28e7c6a7017945b68b682d0a2ef45dc111511580aa44528e6c6950dfd472e2cd85f6a3930dc416851c78a7612728c6d18d04491c9e3d68726a38b0acc8d851c3820246fa8e0c2b50bed46fe03281bd02891cfe3e1873ea37b078c14951bb8202050a3a3c74701791aa635480bca30f0cdc05e918702d1443605e849d221a1a9a129c33704a546e603e82528e3b1f6438e51b78ece1cac35246ef8dde1de435151a1810203d414391a0a36b1f1c398467f8cfe1d9a8a5c11b023e250232fc65f0faf19c43e287d90fad1a2e3458770a24b18fc8a547c78f921f1a357c6af01791dae3ec876a8e5b0bd418646e98dd24494165471b86e61cb438d51b385ea0c2e31f830aa36306dc1b651af86fa08ec1bf46dd81e61b728b5c0c3019245aa0a1c0650376050a8a5c2f52295461605e91850dd546b63e886e8a3571f0c37046958f861a528a5c30b22960cf28d4c7e30e35469e06b836c94bf04fc52f51a58dd64644166469f8fa61a7a8b7d16f059943fe310867121fe1eea8bec62122fa1e0a8d1d11b0ad9468602880a2a33301f402f81df2332095436f918f8fa61baa8c6d18f0dc11d2e02f91988e8f1a9c3e8869c8dcb038c13882cc8dbb020402380a28d071d2c33fc0bd0d061ac233cc6dd0dca19e433f86910e924632355c6ab017919f605e86a70d5619e433e86910e8e46368c6806ca33f02f41f386ab233b1f0c3a3519b8dca1de43a4519983be088a8cbc1bb029301940a44a8f84a22a3a8cac08f0596464e34f91918fa61bf28c7c7c30d551c0e33f8702a31b00241f346c18f5a1b028bfd17f0db9462e3e886dc8d7b1f4c35e47438fa21d0a8c4c16b017a461e35e91858fa61aa28c1c36d05660e0a8c0c101028545fe3e88690a2fb1f8c3dd5175810a45d28bdc67f0dc945e62a985c90d1f1a3c3ce479f8fb21e7a8bbc6e5017a19fc35751758572098a8b9c1df044145c6165916f817a45b637d87d10d4d45ae02780a2a2d3030c062836c8f6b1814344c6890f69459e1078b0686cf12042a2436586ce03541b247198c8a0f0c263468d8d1a1c628a5d14b0e3545960f581ed0c6d458e8ab853ea2c33c8476b85851e3d19a632083310cd1199e32085090ccd1a2e34587cca2bf01cc216515d83921502881c7c50d0b1a143eb91028e131f64384515b8c7a128c25b515981b214ca347c68f0fab1f543385157a28a1df28aac6410cd145368a685408e5b1a3c39651538efe1a2c39a8374a2a307441ba514f8e5a1c4e3f187128edb18f4343c76d0d0e1f6e3ed8670a29b1dac3ec877ca2971f8c3835119861a1c2e33891190e1545261ba91478e5e451634287d70ce1198631c8660a28704fc19347bd8f7a18828a0c7c90ed91ade34586b6a27f1904333513d8ed21dd63f18774a2770d241a5830304c11b1e36382ed8f921c2a16dc2ed05b6036a89cc02b005a159204cc099033144de32a84ef027e137a89ac6250ce944ce15c825e839b0b240e68376a2630adc130512f8762004439d87d10ced44b631e84e7094612d2895c017005a0f5a0f2c1e503c60d32588c349069a02140f182b904c12c1e323832b06352c0e5818b070b5616dc5884b07963216b45874b0396122c1c2d88b029a6b44ac69f84051a6944ae8918d43081234ca894c00700020a741119127859a1b74892c7d10df5448e20c84031a710fbe03483eea2430bf418d511f819a034c018511d8c7615c488dc6710f0e44663e487da83cf07940f38636a22f01a423d83eea22b0c64099511380d2199c32b83f6a223121406d466d8cae19b2337c50b0cdd443e320866ea21b1f443af510b856a17d2884c647041e15fa883c67106e61f5c3ec872ea20b086410280308a07193c2818660a20718e433851018c4e19d287fc7e30fa943f615d8262a1f707a412f47858fb21e1287cc6710dea1edc3ee50f78bb619d287ac111032d43ce31c864d09ea1982878c6390c9e1982877c4a7095200c2876c6390cc2186418550eb858e181a874c2f906a60cea873c1e9056e08b232ec6390cb94396247849315fd) (ReplayFast.packedGroup 6 0x166c11653058bf62b8a981c6c10d4202420b4c1a901fe05a297dc03f25f54c0604282b901b54bfe33d8692a323076413791b885970a6c16591912371095614d81d904d6095297ec4770b060f9a97dc44504e2024c8c982cca5f317fc16852f7836a4bd60848144a59b11ec96652f3836e0d0c15c8362a5e30d0c89952ef86a2093c1a352ed85164bae07a80a6a5d30bb439852e781420672972c48522154b8e2a8856ca5c3128c27284b6a5bf0b741c152dd8662443a96dc207063504f6081817e826f04f400b81368d8b1b143be52d98c6215da96bc4a50e314b5615c836aa5a714bc21f52d1894a131a967c4850be94b361cb83f0a5971b2c0c752c98c7a4b1e34384b6a58b15ac3c387a0a5871a1c25e52c18ba2184a1efc63f0f7d0f561ea801b07bd4afe3df86890c0d4af617992bb8e220c2a95cc75908a14ade25284c88fc31f8422852b58c3a15aa959c2fd06994ac625284cca55f085418f45cd8faa1e742e652ad85d21832955c20f06414aa63df87a30b9d4a9e10080308de31e7437852a5879a15f2951c71f05da1cb2950c1790a454a7e2af8030a53b1dc43e68660a5370ba41c152998f8e12dc30b8660a52f07442a146158c2a15aa94ac55f0aba00c2896c7e1089d0b96252852085ab0b54172444d874e11343ab9141225946d68da8374a52704bc18f52918f8e43ca947c6f904ed4a36107831aa5170f1c26352898c8619d2943c6cb0ce14a163eb865ca5070bd419f5281857649fe0f18260a4eb01fc03c9274a4fb01fc03e9270a4f713b431c864924f31f5c330527785ba0dea93ac491089d49ce0e5818ca4e3154c2e7526f85720d0c8d8526d80be1d248ce917b0d56002c8fc4f4f871e108c1f74eab80a60292754cea9035249b2754ceab1d5206c47a74eab835e06ac0d98eaaa4db06b40d58f0aa4d70e2c206926987ce479c0365267807603a4394c41700d90d6e14f83710d5e1ca41ad526581c6111c0208092a4c7381c2c58dfea4c3011c052525f8bb6118a92ec0c7018a17ca92dc10f05fa05fa0f3c63703ce00c42ae821aa34b09ac0ec91a4a4b3188c33a5257807201b292ac5910b2e18da929c6450ce9494615982eea49f0e6c1cc8636a30f01f4152918684af01f4152833704ad49368bf91f8a49718ac8aa5249884e01d2923c46d0f014916385830ea48715442b752418ba619d291fc36101b548f60df9110a47704d409e8105063548e629e8496a46f47e400783e6a46b12041fb511185824442919c48107e948c61c7922f89020fba916c2f5067548ae2248090a4530f6c2eb8460a44f055c7b75225871e0fba911c38f07ad488601783d8a43f190433a5127853a16142fe912723f1475e3c091d6a43b0b042fa521b8056086a90cc70b0615485e1c783f6a42b16041fb5213866a05a2908c1e7043547f6241838f07e1477e3238641066547762b48e04a3b7161c8e7c38707cd469614d91a504a947263af8496a38f0b041b5519ba23615ba89ac02b02160c7410d468d878a175c89a85768c431a343105199871e0f6a8cad1450e2946360c086dc8dd301f413581d90dd145de8ef806ca2470e541c98636a22706b43c046ed851a19d236cc1f90db21bb23f1c29d0fbb038c01f82710fb91f863ad87c08fbf466c1f346e985361ba23eec07923291f6603c91fc8e8f01e43a347d380be45da3e8c05f23191f2603f91dc8cf3018433c425380fa094a3e1c46d238d1ef614f91c8887301fc21c47b78c82444a3d8c46b23b51ebe15191988f5b106c891466f8c8219ba036c05b00d915be31d856e82d301ec0b4422180be0882049c0790125095603e825482d701ec0b5416d80f605b21f3c06107cd023e03c808e844b017c112443780fe10da048c0790121025603c8094861f18fc187430d8c7e0c32188c63f062112e631e84b8897b18f425e44bb8c7a12ea25bc63d096d198e31c8662896b18f425a45718c7615c22b5c63b0ad515b631d856c8f531f243de47918f921e4238bc7c90e2d1ad63e486b48f0f1f243c346c58fb21b123cbc7c30f2d1b663e186d88f031f448e746778fa219da3a7c7d10f511ce63e8874e8e6f1ce439b47238e721c8a388c7390e211be639c86f88d971ce436546b98e721ae23bfc7810efd1dc63c087708eb71e043ad46c98f021b223d1c7b70f451d663db87588e9b1edc3a647898f6e1e22340c7e30d011e763f1879c8e571cac3d8479b8e561e6a3b3c72b0ecd1d0639587408ef31de43d747998ef21e62369c7ad0da519ee3e9867a8e7b1f4c39e46d78fa61b5a338c7e10ce11f063ef86708f7f1f7433846218f8218823ddc7bf0c411a063dd862080231a04008467b8cf6004233bc677002145ce02f91728e5b18fc396520f8cae199a898c085226144ce04291328cdb190433640ab810202aa053c081014d15e63218578863f191c18f443f810e10fa116c0670459099e042826684bf021412f4261810a0982131c08504c543ee04290fa84cb021413244c98c8a13221f8c06907e101d60318074814b020405240a38102028a054c0810151051603281448aef190c2bb457f8c8615fa2bdc6430af515f6321857c899f191426744cb8c8a132a263c645098d133632284cc863b191c18e43218c8e0c8218dc647063519ae320866a82ff020c0bf43f380d20fca1fac06907e9483632b913ea243)) (q (ReplayFast.packedGroup 6 0x33c42480d300ca20f475fc5331d7d337e66f806500c6033c0698533197d337e09f80cf01a6018c76d853319bd3b6e424883c9a93212476d8d491a2a3bf409f883c9dfb01a403280631982101465b4d4980d2019420e84071e3e05447d54d1580d2018c670840519b133d62e88576913f0194031900e9093220c03480631a2a142421683a30662220c27191550c92195c86a906b19ea41e4424889f094604fc89e4d159a2a0cc476d806321aa41ac20384051a913456420813f1a2935162ec86749a2b019419890d51df9220e4418edb1a2a435403480631a8a101c8664d15a39a220c0328d15066221ac420813f1d794e9625184b49107220c8e6c06900c610c2871d1cd0599220e27784f31105435606980cf0a6541fe2f985a6a0f3161c83f4d1581a6033c0328d1520f205542998efca0f3034c067853320f1345606980cf00c614cc68a50d39a26054c658500f9ece403c64b806500c640460a58cb0a01f01947b3806319a53d9e7b3815102ae38627b3ce3f029a3ad2794ccbb0296327276dc0cf01a614cc0328f29027e214a67ac06700ca018c67a8edb02a23d9a802d0d3201e40142c19010a1a7438c869858521a9438e2c3858b21c541ae034906aa74705e40cb483d908a074441e51378e120c323bac775226d21ae44181d110d54e860a881571c4122660a88fa890e322640e88870a27b137c89e84b49f0f01a403280631dee343c0a88f868ef7156c2d247758eea1dea9cfc4a3273a44f489b539d823e4b829cdc29d0fa519e633c91f8a29f453c1ba53998c6218d40f95397821e04140cb539583ae4e4e15591f8a723011c0798074a71f031c06285f6a71b03f40c3816aa7170ab41ae538980ba06c435740c1818202fc1c8805700614e1e158827d03d209828dad1b50cc54e1623f839f087d4e0e3ce87069207240c08d811f1279240e481811d13e14e062848718a6ff0eac9a9c5530ad5186630b861926a512c630d84b10add4df60cc8197009e029a9bdc55b0aed112e2d785510ad6112c9bcc75b0f154dde04687bf0eb2114a95ac2ed0f0e4ad418652c58aa64b142e45375860204a418f537387760f2c0185205802e48129b8c0530155419e8338d19080241ba9aec63f26b94dbe2a9856d25774aec3c65349a6921fd29abc081010a176410a8294a693020404282dd2687081c14748bd840e0c823fac7f510d122ae3b4877509bd1fd645e88190a024d3499d88ab0fea0944042813f1dc548a6043808100520054914845e91574d3c04380830a4a149c455852909424d5a99bc11d26a946ce2a8863b21fd458e04380830a4935ee8b18d81088635ea8b1c445088e3c4a71dc65722a938be24891629adf455c2a048d18d0e4b8245ec7fd269a1fac0128015269e04d471d48b18f76229e3b884b4914b18e493c488b85d2184a41dc4ed21e1201e27c87fb8c721fb68a287c50c9a1982281ce3f1c5e06146ad45018662229c41d87ed0a061ff419587fb05f2193c9a788070a02047c426c30d0f9f1c443e78660905f045494c450385ba140a415ce2d266e0cdc6b74503a69218e4040808505260a3c2ed85d903ea20ac42688bd11a2225432782f90aa60cac41791b30e1a1c1c38887890d021f3c2b6856f0942140c2dd83a3075a22c444588a5105b1414263482b83ea0cac87987c50f0a1c248d9882d268620aa9b6c56d26d71e24386536984160a3a9a4c081010a0b8c9a4536785e6046c186536585e60c329afc0810106066a41dd35f0fdb20ec195881d05e64d343f6811b061a1c3c3b89355269e216a9afd34d26bd4d8e2f287790d5d4d7e195933b26be1fac9b182510fe94d8e0128015026602149b0813f1c294d869a787f0a6bf0cac0128015026638ea965d2cb0ce135be04080831ade4cda9aec70b23654d6e043808108c138ee716825111ad38b60428e2d26b606140c38e3aa6b738b404080851aae060c6cb52998c7213e43e087db0ee24a623ebc7d70a054d6608a819aa69f021c041934e8fe31fc408e811b10491fc63f3811f0fe1383e7068d4d030a383a8a1c65522854d5625184eb096d229e43293550fee214404380830a4a149c29484a1094a229c9abc655027e13ac08e84df227a12da9aac85105f20204041832b106218fc0cd811522314d4e25b9351861a1c443b9534f894a149a9a6c081010606626b7d34d0646383475281891add4d3604080831e6638ac0c48d86a6971efc3448602a693175414947b58f6a1efa79ac7bf0f1215aa716c081010a020c6c48f35031238b29a3c85506a621f2935c47124d54d1634785caa687154c2db856ca66f02040418d8d9b1a390699b8e41030e366a79cc71d0e2936366c68f38a68308f41c1533f8c8e19d299ec2f522314cee01280c902894ce634487bea50b1a1c25a4e318c724a126c6ce310312363299bc183030a357299ac053014d4cce31f9144867709443ea91a906754cc60f781f10c6d4cbe31b81f106994cb602f81d70ced4cae03f84730f014ca615481b30d554c9e07a827d014d4c9622a8674a647120c1fa5321855e09ec0f1825ea63f012c03a531d8b7616dc5714add8b6216d42d68adca637154c2b75319888a110c6af53178c724c563eb90f0a6270b1c8835311a36a43c2987d1410f4146e613591b8a61b17fc8d2c5c723494c2e14d829d1b714c2602a8138a60f) (ReplayFast.packedGroup 6 0x1e46e685d10c7e224c402844100ee3efc6cf80f525da40d481893350026011c8178cff082615a4442842d05b2120406d4d9f80fa01fc31f86110bbe17322d1c8a3106e1134444863f100a44c42d180c504c2098c0f182eb11a7174403d807f00f2234c6c88db1198f0d0c3ff48d381e6091a2d1c8370c7e11344029131114622242e8800b016601fc03c88d31b82168c6ed8cc703c6086c1308e050096016415d8c8d1bf6381c93385852499168e03d807900fe36440dc91311b8218241578e051c0e09842c2802103e2232c8f284810b45331e03c807f00f636440dc8077048e018c3088801890a0aec06d47ff80fe01e46f98ddb1b3e0dfc1b887ff1001234e89888930882029c00c804700a209841578246914720dc226863f1126201422080ad001a000c05a807b00fe01e403e847d087e00bc00d8391073e0e5c28e88a31b123d047a180a701e63d1c66383fb00da1a443a183e7115f156495448a380f601e4898826504c2031415c82bb014e0d246c98d8f1b0e18bc44bc58b0b52232a444c63f112620142208887902217743df881380fe01e403e86f50eb21e8c13b84510b9e07d41d1854f0af5202e2408f4e8d8f1b1c18648058bb217549f188ba8f8f224c03f8079101e20442e8880b24fa1e843d287c70eb611441d183ad0752201440184a5098e14248798812901f224c03f80790bb2175445d927d0f421e943e3875b08a20e8c1d683a91146222425284c70a1243cc46c4757919e1754407444d906e1d5c44b889324ea22bc226854c90ef0eb4402485da50e06323ffc1f710ed1d5e3ac83de8d1701e403e885d0ffe07dc13b444d912e224c3ab88a1089a221c28588d327ce1a2c879444d80fe01e4247844ca7df0eb43f0475789c6225c44985050a0e1d5a718c64d1c611d5e03f8079110e234c24785bd089e198c3e38756a7db133408a8310a25b05e49e648979126225c347927d102e1764460468f8c7e1a3a44bc63f00fe01f42e6807f00f201f487c82750bfe44b2449c8930bae225a9f5d0f904e9224e44988c0a7cb49f40fb928f0f4d224e31f93eb27ca176c44953eb80fa01e40fb827727d31be431f8670a7cb18fc9f253e7823e4d529f2d3e3101d224e44993e38d1e49f29f0c7a70df209d29efc6570cd14f76316913ea7b718cc2d253d985fa0d229ebc47f057617c233ccedb0cf14f561d6931a961b4b8c2b6855316192d462dc85b30b7a2d429e9c40721994f4657385e115d934d67998d34a1ab0d3413d8b108f5b3ccc6a187ad1a8d3cce86a8f3295cb2b9c1d48b1295bb16ac2dc85b715c92b6656f8add15b1444603180f322214f3e0eb82a9044149860799260a79b129429153cb837204f29e4c63722464f1e2b18030a78b13e471853c38712110c21b53c1869a0db2898c1e922614ece02284110ad20eca084c109028517be0f0822c8bdb17b406c85eea21b0a7c078860122194e4e02980a2963f13ac27784f5163d3bf617990fe9a2b162c9c9402380ca018c0118d151dfa32ea68ad3b300460194203840d1e55008e68a8023278205340318cdaa783052c0114d158046052c9d984071a294eee8ab85429b8301e403f8dc08e6b0ddc2a1877f0e694ece01193b3029a01a403293baa77f0b1c1bb50cda19a104c20b90c8a77b105c62c53bb9e36107478f53b98312038404853b78c5a13229dac63109994ece011806300d201949d8ccb7029633629d7ccd719b60fec66c53ad882234ca835c40520d54eae1ff8cc0a75309c404950cda19a42ca9d3c7cb0cc549a60a88f16a4171014651467f8cfe126a7d0c25121d13cb60a88e4499271374796402399263e8401190d4a29b077c3e9513d8546464286ac40b081a101c86d4fa180463e84649500f8b0a4e523a5c2a30e953e860348f329927008c03480631a6a34e403480631a6a351c03480631a6a100c6a148998baa19d2421c3631a39008e42188991926008c1fc900f07f6018c86a8d2f098a3e8286ac063172a19d2807c8431132324c01180631a85008e1fc80630046004c20283ff201e34aa649c89910860fe403480630046004c6998c930822403c6944c939132018c0348d389133324c200841300d2019444c8f1a9927324c42147cf8f9e1cb2866c41d216d3e86011801307b6175c1eb4f9f9f3e101c7d0500f898a0f6c1eb85d7201d324e1fc80230026324c26283db07ae41e6321920a992701a40329079080e324c78750799e2605447d04f339e66106c20e90ce9e67431c20f90c8908701a4031884319363a4c20e8e949087210c2038f329087018c4218c9ca0d70ffc69550398ab615e2807c01f00264cfc09c4f3b880242f2799c40d1d3d169e2d3862b0b453afe0d18f329a933bd40a88f8499bf40741369038998b331479d81871b3933160c481831b1d324e0a88f9e9903176c05084649157075c9cd484581a6008c4224883871610da438c7c50e120c2a435c86b192631ec0c28c9090d721ac6408187198921ae0c4818318fd21260fb8570908b174c21f484380d2018c6518405193520f64418d49107a04fc42185091081210e41e813f19be05340a8888309c601a4031850f085a0e8c42288430946453425c483d99be3524424888309c601a4031883d1d7e21ac0ab8509085a21c41d18655094622ac25c4ebf81a6033c0328ebe9db7003c0039268907b))) (q (q (ReplayFast.packedGroup 6 0x47760bc8d92a38f154c8d1487185e621c2171c2e30c25461e2798aeaa2bf07249dd51358392248a888c0d706d5440604384c709920e4490150fd8a2a132287dc5b70b722baa81ac01b072240d2835c7a10f0e4d4a81ac4cd2067040c09950318c7218ec504488d80462232817c2f3061d3f1690f8b6e833704e40cd4fc1805a006c09c4fbf8c7e4cf27b7c7710f153d1e1cf8f4691770abc45d4d9783e2365a7a8c3c526f512de384876b096d3d1e1c885769e8b11fc2f94f438ab6380a7a0d28703213a262a885ab1e69381e34384ba919f0b744674e058a1e443a701c6570b3d37fe74485ff1d0534d609f8f008f5b34d43d64dfba6ca37ce97483769baf072c6b74dd381e2475a6e7d29d0979373600981389b93178459747ed89da1fb26e2c1e30af9370631e87c10ee24f9a468c63d11a1367e09192989b2f078c2bc4d93a202148a6c8c4e90fd9363e31f8123258d36261e2842c9b0f18e431e89f8998f4a1c460482180462082646c70b06212aee105857e91a70eac98d48cf84160a5a3f7c0230fdd220601188809183072c0c54887910e169a45dc2bb0c191b160e585430d8a062a0f4c1e9056e099a45cc77125c122b6081813a9147072c55d48a18392062a44ec2e10c25226e16f8296912f18ec44944b7896e187c18648938aa64aa2444c63d02464b2a443c2bb0be522160e593ba90ef06ac8c342578356095a430c1012269112e1d4844a908b03c497c483780be4ca240bc0812221204e01f93a89023103483541ad835a05b2404c5ad2639200e072922a8fff174c3094253854a094a3e1c0ef0f851ef607687bc887311c421c47a588d24f0a393c03d27711bce2d592e28dc70afc983468b837e471a2e7c32b2555168e17e8346889b0adc87d42838baa174c0598283018e1d7405442838baa174c059843f0eba006c05540b38dee1f1c05340ada1f209da025c0510435000e22688371126110431f86f30d16000c025888700f201f403f8dcd1126176414188bb1b6249f43d2875b23ba1142025c68b00f201fc001807d1b9a20dc2ea85d10096036413081e31b6223040fb881680971a2c001804b00f21a2c03e807f000637342ea85d100f6364441b80c504c2098c0f183431b620bac3ff404b80f201fc701804b1bfe175403e8dcd106e02b46d881e30163098415d82af0c2102b6034807900fa01fc6e685d52262370403d8d910162168c7038e050c22161415791e5272a098c0da81b70dc60cd46bf8df30e4e0c8c9c5404b80f201f403f8dcd0baa44c46e085d1106e02b400680b5016202cc1f085cf1b62078c130821b0576012c9318c8d24da1ec22e7c3e11b8201fc03c85a324c6169c46545a38ba2175403d807900fe364403e8dcd0c12331c87e4003906e11343798893088218fc4448003110d147e21f84a507221332001c837089a22243458893088201e403e85d10006031c37b843f005e006c1c88397043637246e58dab1b9e0fec8af8802800720dc22685a311121a2c449844100f201f428f85cf101211fc23d8dcb00f201f46eb8dcf102202b4006800300f201f4203806d0d221d0c97e8dd490131a2c03e807900f620dc44984410b461134444851f0b9e362442286f300ee05cc06d82d91b3d173e03d80792262173c06c847f08f6098413181f102f2148c6c38d931b1e18b444b45cf887e00bc1ce92a104c9147e2e788370d1611342d1807900fa374c44984411b9e147c00d8809087d147e345807900fa373c41b844d0b4622246e988930882147c404c47f08f6372c4048811990a3714407c2410c2120260568003080e2024036451f80f201f403d8d890ba210fc28f802f005a0e4410d8dc91b56375409985691aae13344814803910a07dc4014809815a01e403e869b0ece1f0c6cb47c78032006c347c26101b210fa2e7c837089a222489886f31126110434780d9057610fc1cb85ce8d1f44c4449844104c200bc21f847f08f6173e03f807d0b4e232c34785590b9d1c862c586788d1720dc22685a30de6224c220863f0d161c8444387c70a9203d4379872100fe01e403e85d1101e40cc8188f6f0a7620249f288ac901f0314898826104c6078c46947c78de61c844498441014e013c023807f00fa1f1c67f92271cdd1f1e22080a7003244c413082af0882029c0238051048d1d5e0bc85248e43224c339807f00f201f42ec85d50dda0a1445d8fbf24fa1e943ad84510ad240d2345c837089a168c3798893088201ec03e8757018e03cc21f802f00360e441ce83970a46203c37b80ab0eba064c2668721106e224c22080ab0ba2086c34547578de6224c220807b00fa222499a80a9014e006400d804700a21d5c21f80d908f609843ae868b0e4320442ee886110260bd4390833e8ebb05e43aac5230c6a0d32345c89300fa174434587551f8a3f042a48f510a7622b41d6889a8eab10b43aa8885074e22723aac1f710ed1a2e03d807f00f201f42288f410eaa1d740bc91a90df21f1c3454889901e1bce449807f00f201f437948058eae44b405547c780f601f49414757809e4ac237bc0c5018e0984017843e8b47113441b889300fe01e403e85a30de7233c3ab85d1117207dc13b86f30dee0bb43ad845107460eb445084a527d9168e41b844d0c7e01e403e88891146168c40281f50ce24a3c3e3480580f601fc03e8f450372) (ReplayFast.packedGroup 6 0x2d7a0c5c167086a25e42a4890b1412274c81889ff0fb61f048f281cb0f0e1b240c5818d022a09bc26683a326353d1e926931a9c0f4c6c561831095eb1f0404686c90eb62bd26e2c63925221f6a57dc08d15eb11440c78ac387460454266499fa6da0c424cbc5d524a6022a4afc63f0f821b2408d88c0928303b4455493d894a24ee02c8055099924de2e88f4691df1744305488991120982453c36b068d1e2e9a988a70f1523962e9921e915f446c9a9489d875a0eac56148898abe371242ec9af132626f4225899a8fc3280450589ed1422112c4f047c780b20f6a2e6c13f130d113e1308346873b188c312859e83cf18bc319859e8117022c0f385d30ba2175444e839d089e2bd44a0899f011a2c8c0fb863f0f7e1f0437a86c904ee093c3aa81672296063a227c39d03ce17542e9889d0116113c2e8893d0baa23bc0fb863f0fb60bb42e647a38dea1e8c13c893b0b911dce26e8d688c330bcc25ac63f2431113e1ce808b03ce18fc2e985d1086a2ca422781f715f602343df91790dea257a227c5d513490e7604589fa85070bcc522408b83ce174c2e885d5086a2274045828312ae241c47a84b5126d0a0e2e985d10baa18f414187e1024649f40918996850718f450281230f821dc49708772811710d4472861910ba022a09dd3510979022e0f385d10baa174c44e813b011618f43ed82ed122a0bcc481830c8277186404588e503ce17542e9889d0506000c09d42758f321d2209dc08d024618f493184350f7e1f0444486f50eb21b240b3844f0322148c3aa81a101de0e7412791310f8e10fc457827504ee04ec23388ab1aa91866472808b03ce17542e9889d1c0e17442e986191269381e04588e503ce174c2e8812325552cee943878a897718f425d48e583ce17542e9889d011617544728b3b11f60eb4091863d1c0d2cee2e985d5133523962e885d5136d022e0f3843511ca022a489c2e90c212396489885d11c9244e2e989ec91cb1744505408b83ce17542e9889d03ce175421a83350ba2174c4728973011625c244ec19b0eb91dce2a48b3a8de30bac30945cd9366244a274c23522a9079e27481e723ba251a0f3c6f109d2021c44e85cd24c6079c21e88810f96060430991a10ee611923e5c57f0af20f4494f46f189d2173444e9245243e1514271843513f62ccc4d28b29167207dc378878d0f121c443e590eca48b10d42749244a49b4dac188524593f62ccc5948b210c7e19c48bc87370bbe4ab43088aa30586072c1bb51c18c164704309522783a24eea878c1790a4618c431a8b110afa115c0cc41e7878a079c2bb857f02f23f163198b109b1318f491344e9a51213a20f3c3c508ca15dc36e86331b1201a40f3477387a24a9a0f3c643078a11942bb857f0c6218ac02881e68d1f18f4942461785e62452274c4e91f8a13a434786168c3307dc31e86710e22047c1884617a43e2d7a274c773248a1864274854523ba138c30b489385d21ffa274c4e9112521c60fb887121e1224e4a684f90c2d18669228773086a1864449875d049e225a30cc95d09d305e42748619032d49163b991dd12191bc62a9931b0746119430586130112177c16185c90de209e23b9c89d248a048c31e87730fb60bb4954812326ca261a3b9c1230c7a1f6c176936514b91ae63b986b902c9491650a868f141547c615d83468d1f18f421a868ea2b704fc3b986b902bd27d617591f092cf11449bc856e8db3142c89f45cda51e1d742e689470db222742e68967133e2bd404689f5164607dc31f86710df2491413c49678db2173444e843522b618fc4b3515b93e218ec34749678ce21be457d89a5165202340fb917912bf09e449dc5df058618422e6d28f0eba22742e6890d127624dc47a84b50db2255a25ac1f7075a456c4b3863d0f821f6c3b887870ade186c2a884b512be138c906515b8c7a1f043ed87710f0e15bc30d84e9096924ee36c889d251e1d742e6915b086a24ec42e895ca2b718f421a868f11e5290e0fb89b385e60c2a449c4e90c2d21761d6863d0f821f6c449875b0f0e114413793d48b9b1b6444e85cd10ba048c31e9203086a265c4d9808d14861f043ad877108a20e8c1d38adb0856138c8ad4a438c7a4fba4d9ca431609265e31e8997249a26ca93ec1f71919217621a86d90fc1173636c85cd113a49f409192ab011a22240b3885ca55718f43388711255549f621a927ca5572c2c954c1f7062149f631e868f136d17362e686d99e8e49f2347d1790bbe182a045c63d0116224a2e6c89d066a10d42e68a0b13da022e1d6863d0f821f6c8bc875b0f0e0a9c22893d5011a022c0ec86d92321173631e88930b9a19c44f289730bbe1be404682750586183a0cdc68f0f8e02cc0bc819aa53b4af4338529989c6443a922c2c30c25290e4cb8a4303ee0bcc9224619822a1862947c89d24ea10fc01788bb91760982056c08d01591f8631e87e090bb148c1ce927c8d1f00ac016868e8fc325d450289e7075a02343f0466392ea279c046885c8c3f0b0c14844bb8f821c2c18687710c3e12ea30bc63d0ce21f048a292790e221dc43e286170cc643b425a856912b94a1e3b884bca5070e7c2b2527d887e49d623f860aa4c712b40be852288971234225524d875a381e2518e06a45718fc913c4a3258d186631f861924f1480e1cb847b087d479650488971425)) (q (ReplayFast.packedGroup 6 0x25d26cbc9d30042365a37bc17906c24df406386f70a661d5a913c6890e65441608681469ea3083c2bd4d9785fa175c6cb81751b0e44647a885770af20efc88250f196220c6a3dac2c70f6936460e88d6e9b0f04ac10c831e99eb0cb470249ef95b60c2483c8179033627bc41e89d293ff0064015813893df05e431a83050a4e11f44e5c43f0036489a4e4c33125351d560bc8754938f18bc8aa4975926e030c9be4937869a4b541a448f58bc222261638604907b00640159226905f0f2c2bd47d7823e362227cc2f309f11d5631a84ad13a60064913453f8942149a1e8d0f10a5220f40f2c5d712ea0f449ad81e489f3047c4db40b395b641e444487551b0e02cc4f589f913fe14fc50b40b395b641e444487551b0e20bc3eb84f9139602cc4e347d78fae272242ec0c70a6520be56d875513de361c6c84755a0f22b6c4448755169a18fc59c8b710a7e2c723aac75502f22b6c42e882f032d02ce24880b290bb18fc3ed82ed10ba29423aac17914aa0bcc47a453f89221394059d1450efa05e429f852903321d540598524911305e42e88cf50336222431a8527126e491623e843e91130d341a482b9111133d692285d119ea365c1e583bb0c6a0c0c182911f087e149a0cdc179033614924e5d31513954a4611485a4a51f174481c48f591ea26da944c5d10afd271e98a89c6a50f059c47a488991120984942c019005e0f5a93ec04d048d49d658083a715ad3d462af855d1ea1079692285d70aee15e41df81e51ea14916319855f13a5489e09c8196a3cb032448b50f18bae43c43ab51a189461a3a8a8c083003a3f128a5c02103e6097406d514787de169a88cc083004e274a689cefb1a26053474251038922124c4eb4d9793a6365c1a650ed8ab217842e550b388fa14ca851c5a50b3e08ac2f95035943643cc8818a1a9f8b0d241a5808515e93e66041808506953d4657a80311c0f05d44e94539818e4cd229bc537214614f47cc45378a7214dc7ca4b559f2e428429d90a895fb0bcc4db4af586060c140184ae9a28a1cbc8a84ae5855e098256dc4a5269e44b40bc852708fa245c2994a53879a28161c8843e93fb08c48aa49e78a124b724e0c5d1243d26a631684bf227d25d62bb8fc50afd259e2e8928892af16942d0893989060fba48bc0d5037e44ea483c5d71ea10c3e2eb83cd26f509de179863f0fb61efc17686f5061e09dc044935891eb04540cb48ef83ea15ea450c55b0af5066e3ae819b0bae43c242ec939032d1e8e8a383768d8f00c418193c88cc709c418844e989d216dc2de8ada89d32d542dd8ae8831f0f34090c5d70aed022e045812109d21b1a090c08b094a148c0b3912d0242191436387a31132487c2e8818f120e27f450281c90cc5063e31f818f12ae23d448b87e183ee4a720c7c7e115fa26a40c78a528cc718ec33147e18c7e1f04364811b11411b1e04584a50a46059c89681210c8a10d43d186750baa1744363890713ce25d48188af48d8f44b44b484a50a46059c32286750baa129421a8b170c7e270404687e1022a1b1c26647e18c7e4b2a3acc2ab0fa5112e2fb86108243022c090844b09d3141c2a2444b811644b409084a50a4640d43d19203087e11fc22586570b4e13a4308444b8116129429181210f46480c8969035087e11fc4778e0724ea175421a844a831f02340c7444b894a148c0b3912d0eb21f842a984a50c7621740fb87db0f0e259c2b782f315ca291c52a844b147d1d66505863f0eb1381e284910f101e10c257dc11b136f18fc88c47598f7e19c43ac86cb12ba2c2c57d89b6915f18ec4574d9583ee3d1a57fc04f158703d405149d3869a0d244cbc2b904c1244e27188a48f47022c204c64524810a0e20c8415081242ca090c08b0c8a10d4252912d0a46059c33a85d50ba2174c09082832062242c4f58af512f10a0e090808b094a191433a85d10baa44b431f828311f2256c0fb85530fb6259c179891a8507048404586450cea17544e2808b0242191433a85d3122618fc21a81f70f46154c31f84a50fb60a0c4b3c2ed0f0e0c3c561856e9227129429186450cea174c2e885d502ce26d4584808d031e296a363c7bf07464ae20c7c2f302361b1c0c741218242022c4b386450cea1744896891312b9259e090808b0c72129429186450cea174c2e885d502ce10d44b389138c7210d48bc85df12251e8e3df8553011a07dc3d1496796162bd44db495f894a131c95b839100ae0f6249cc11526c923060469272900b157c10085788243048404585d124a5062e2af82030af10486045912d132e12942918dc5031618fc0c68805024223e40fb87db05da26cc48d46efa22e169a090cabf086a129429185490882059c19a8121135a07dc31f84a50fb60bb43c38e06824318fc3ed87c122f2225c3c386c9054e49cc46081150242132426684e30746221498d80e503ee46443778092900b06342a9808b225a265c25285231b8a062c31f84350a92201449c8951125623e40fb87db0f7e1e1c3d1931b0746112426384e3244d201604584a5225a498c2918549031a154c4cb8dc5031610d44af8a9d155a263c04681f712ce0e8c40284cd026607244e9495f8116129489692630a4615240c68553132e37140c5843512be26b457f81f7011a259c1d18805099a04cc0e389d3927a36524afc4a50a46059c4af418d9b8a) (ReplayFast.packedGroup 6 0x99aa10c19d0332040c984541f80ae04e2a03d407157d507601881751f8940660ce8199024a4062a0dc2f1063909ce1288272a83313bc4d650119ece334c8088c96a7074e0c2e55417879a1192a0ac26b06e540ee1e084a70999406604180309f97020c042834c9f8717442bc4deda03e40ec1368dec9bbf4e3c3084cdd810e33726e8c1bf069136d66da90191bbe09bc7e54db59b6a09ac1388dd09b6b36d41368fc2a8270d4c4e652d382ee4b4aa08c5330a49503e02c857690070104401540d83c60992711c2fd063933761c88030993f33747258c9f02a2388a66eccdd197a055c75e4cdd8296053466e540b86762d8a4e7c9cf12f1502616085f682df05bc0cb53ffa7fe2712a03ca9706a629b2824c43d08b9411e683904708024122a02c4ad02ee50149228526a80b1484291843f02ee447aa01c1730a451f2614d87c8a8030e3c9fb4a13821a18da4e7c9cf04a2284a9ffcb6f04a22a5a9fec405083a343a9fdc5790c6615742af831f27f3049401853f785fe0c0401853f387824fca9fac2bf04594fce0979375063e0bfc01853f1825e0c829f7d0ef0062049c26453eda0b240ec1b88f8a96372bc42468b1aa7c304140838636943b0bd41798a1c89ef123427b53a7812e0662969c4ad0a4527a60df836a93bf27a424689de89ef0e9c27b90baa47f0d7c91f52b980a2029a4cfc1f7133d479624084308f3b13ac3ce4f1389d62cd258bc635098d21c627f8af28df313ac37c479d89e62b3237cc4f315a1030601084e3274d008601091e50f3a1be405984a502f244b496993a9032e4df40cc817105e20c0c1829203018204540798145105a4ae4789830d10e21c3458b8aed0f1216ec9f048718f7221c42dd8a3e9e27266c2e68f1313254ae64e689e113da04fc789c3a91e1d1be601086450cea129437c479d816600849f692b90a9a02cc28385050f393c3e7898cb5080e3c3a3cecb6f138a29b4579879d16394ae605993a70a0e2dbc28389c50c8a4904282850715e62dc495c8a6ca7db4e9c059802123ca141c50d53e187522122506c5ad0b6e28329d4c1790a4d4e9e2a680b2a5a702cc252817913a600bc89692d30a4d4af606280c306d549e61c783f2a4e3092c98f824496cb16bc5b251e580420bf49d451dd86564a6a4e5c13f1df5008693c8020907b20ec18d478d875a4fb2010c0210f1a0bf431d87db05da4e9c4e248278c761c2a3c6c78d05fa0c1431a80b302f24a84293852f13951e3690f86350df305e495e852686c3270c0fb8a16804300843c681791622274c583883c8043209c010417182e24792010c36100422dba04cc6f904f1008605988df0042174c0bc91dd06920d3404c852f0a624c02010c9c5157e2dc416380b302f20d241a6824f057200842988757033210d404493e124e14b2e196837c8db3195c36c478b875616e43c5482786c2209a88cc50b0a990d860bc834906be0d840104827904e487a010d119016605e44e980990042036c21d852f0ead209e413817925960f429f6c3ab158d25d60fb8ada8f3b07dc17983a915b509de2d585e10f3902ce059827712e91fb631c87eca43318ec90c53c78ac24f1a948c56325214aee0bc834881674aec27a80b2a7cb43bc9f1c3bd09994aee93c80b295b74aec98d427795b609da9eac63b03ee1f6c3c382ed06220c2c08a861d260f4c1c26653c383a24ee609f8eb4a75304bc18f891782f22c4241dc1ff041a00c2403c3ed0b4909de059880704ed1d561b582c1057a169a13bc639228a1f1441d8a5081671d540598b5f0eaa271448b82770eaa0bc431d9219143509de48b875502f20d341278a1b04ee29b29d3ca1b148629b248bc755122e2d3255bc5d308c9245e55b8916a7170eb459d93d4956f0bf49c549178eaa0bf488c817927b20d3449b8351049e245c29284350c76225c55b538b82f22c445835379a36e125a8e3c789274d2ba60c9845e8f3b18ec8a287d5238e1ecc3ce860504d642ca55bcae9156d41ae83590b2a6df0bac30852798c9a18ec93c4e078bba19d23ddc65505e61eea562c3ad07562b12560c3ad07562b024bac0b3167d209e0158e068eab1d540bc89750c6a274c252883c84ef07dc13b47558eaa05e4413535b860a274a9acc05524354d46097831ca67b0744277932f89224eea994c1f506354c76197866aa62b451439793bea5f31cdc97c5307874615ba97cc1d1277d4ba631d9144a5ab4e4412350b38aa6172a4f7d32f13a51d563aa89750c6a1e324bac1792542149c8f290b28f1b05e44ba46f98df21e323aac9ef25aa12943aa52d582f2149c950843b23ca14ca965c17905fa446449b89170a4a4af622c8198a57316e417987b983ee4dba303c7b90c0d4ab638486b293df0bf40bc89eea43307dc90c4d9189c63642955c3ad09ca1a3a953c115097946861d691a0a53b1f043b8939ca1e304fc52450b9a49e0fda6fec63b238d365e31e911b27a927be588832f2241209e17e832d21e1208e1d390bb217211146fe46f7823e4d421e8c1970332079602781388337047c09d40b3816605e44f78adb07a2208c0cd40b387a227bc059882702f2066e0f2819a87a305e417e8d970ded02ce0bc929d01660f4494e819aa53f42cc293419b95b6066c0bc91e50a66031c9be529d82f20bf4588831f022a234237bc2fd02f24f641a686f705fa)))) (q (q (q (ReplayFast.packedGroup 6 0x61c79b4ae3858217ca05bc0b7148f13142a6470183a61b4c3804975a1a605740a88efa92bb00ac0994913878217723ecc02907b11d6615e82468da34f8409946cf81fe05aa24dd33104bd02de2a6875901c202dc368814b0fb2152440581c101c202241b78535197632dc808846b0d9e06940d08cb3194a0de404180f9195e147465c84450e4e1a943b384970936008c2ff923d19851b3e01e80e103a61b3c35e869f0122111465c851d271a32923ecc1570eb31b442a6850512261f642a4854d101607043ac47d981c202dc368854d0a0a244c2a4880b0fb1244e044819d126523ee0a88e2491970cb488748ab8b0e19e2427c2a90f011f8e1c5847107cd1b462a685050a0e244c57980e1016e15342a4880b098a06140c486d125ee1d643eccc9b241632723acc1512742101c70e46e9802e519a368ce331c6a101c648433d85f20cf2165c1b902fd07060de8148817b213c6578c94817338340a88c90816f1534282945928ba153428280f3098a06742a4880b01ee0dbc29a9465047208fc165880f0b4e1ba405b80b9017a068c7778eed1dd63b442c38405260902f603c80bd1cee394c73c8e5f1cea11ac0eb85870eb102f60c4814b03a63bbc7758ec51da21b442c391ab272902e6778814b1cf502de05b80bd00be0a7405c87d903823a5a3ecc18902961f8c76741c19d42397423587d881730a7402f8079038211dc05c87d91d96052c72c41c1853a017c0e0818902961f8c76441c19caa3a4c23787d8817b02f40e08e6302963b5a0e0c2a100f2018423b87d901723ee205ecedf029639a205cc2a1017902de2d380b90346232c05b88450bfe1c144558767038212742028edc9157169c70e91610312258205bc1a3016e3b2c4558e209197068c05b8ecf1c4e22ae0c487dc8383162c2ff81c112c11ba62d386e911f60a7446588ab034636046c28d830bfe10142c58ae291f735540a58d74915722ac23584771c11232e6be814b1ac122ae4558d6b0296360a455c5871196003445584051b651ba66bc8dd91bba378c6f08dbb034611ac202858305560032165d45d0a9a1414a32823f065608e407984c5033a141c2a4880b01ee030c062836f07461914992837f0cea0db4937851d066a0a3c47d86e924ba17e49c7858112ba0b2c6bc8dd91bba376c6e18dbb034611ac03f81d905461f4a165d30b05a21bfc8d582cb28be36e2165c1d904d60b2a4aecd731b6236ac6d98dad1b52068c03f946891f7174c92e46e986de49742fc85d1271e16044ae86e911f625d470f8e211c2e3854708829b25f525d62e6808d027e291a47dc97511f604fc48e497591f2242c6ca895a92bb06240a5896911f623e4485895b12360bcc4ba48fb91f62574499890d0b7607dc76646e980f2395c7378e4f0dd209bc3d78e5e9cdf39c42228e6e9caf395c7288e6b04e2266a72bc0791c9e09bc4cd4e4f9c22393c72c8e571ca6068ca34c1df08d24e6aa33c02d07b14c96a2e854d098a12fc06386450a4e4c9428f5463805e00b4a315465a8ba03dc1c15463860e448aa30c07d053609ac8b8545f83ae47e2a2ec04d00ea2d56214854c92971d04352492592960744492492f925e16e44b045378a6e2d52a2dc049027151660a481470186005c03a526d88f60e5c1fb400da4da0f9c006800f0fa5515ea2b8aaf039224b2a2bc1d1038e254a91cc403247151561c89244a8a717541485137823e44da871c0e921c601b2a28c2bf0bdd467e02c919f0435513e2348498a89b016410d544b865e083c9cec9c706351ae635c84bca4f7439c12251eba3520cf28e9c05919b93df62c5858520d9384e1a486290696021433a85db2275373607891ea93cf016c8e948c98c1219d2447c0f1059a12643b3870490cf110c9d9484f82ae054470b48359efa3de426e8eb28ed33fb419190588b1303a4036454f878e17649bd40d3a4f620d443380d3109e22d4034806700ca18fc429865505e604fc01188df111e142445484a3023e4e7470e8e130ed21a042a785890b4a2322433c0d3003e004c09c88df0f9f1424a1240d381a622d4032806309de327a069c84f003e004c08a88351b9a279c09980d3227e237a069c0d3019e14cc32687cf225a219a6e6c01f1b99213e42789e789de22d2427c9e724f621ec45a80652896213c19993c2a897279c43d88b510a601940e8813f1d6a199475e527b8fda22d210fc21f0b1d1f7e23b81d70fbd279e45a927b13cd512617a833c93cf279c46f801f00264b743328139113d279e01188df13ce223aa23c13f109d51160a6814b19c1510e2f985a6a8830bc434052ffa5fe01b29dac2f906a60c92952c5d9276a15f2422c2a110892aee2ec8abaa063175c9524817837e205a409c0e31025062e2ec818a9dfb18fc8184d158c7e3bf2111c29d04450d6e0d2835a8fbf162c3ef8d149be737cc3964663a28a1f6c39782ed0cc60dda961c63d2585244e32689130a991bde9f382f50ded4b1e08e92c6a257015c8958134a87f082c81c543d809201d2a1dc259069550e60fa8570a86f035406b85f2a86b144c2a644638102021c23154338106021c293543185b217ac308488b8ba2222a8a8c0c901960dac8a8542f81e6029a657c157029632ba37cc4f50df150b697b9010a857032429954298b3218daa13c4e30a995096011888ea7e70f4c9f954238bd6) (ReplayFast.packedGroup 6 0x194c19283270b0e3cb23f9c0c9004a0cc40a28f6680ef016c043808100ee02140418fdf1e7e36fc7fb8ed51fea3edc0ec80df006a03fc206838b25fd1c7e0e587a282d305a438f87f311c51c7e0b4871f10320204042808310aa17644678e15048218cc315834d1185215611e8241019602fc42a82ef0ba215e4319862b10fa230e8aa80cb01920d8c013822d10a221e443288c706a636e243ec0cb01920214041836b069d217e31f910690ab021404187f5069a271c471471f8196032404280830e3e21549e0862f0cd2238a42ac0cb01920daa41cccdf1bcd20ae6628cae8ffb1ff44158c8304d6321a415c26d04de339238fc71f02d1206646680cb019a17dc013822d103234ea3f9c0cd01963d0c3f985d10be520662c38c888fe7156c32b85a513fa40e238fc82b10be215438f87f310311c7e1a988d70102021412890e91b8e405438f827105da3eec4d9820f1071217e7cc8868905720ac43e484784721692415c081010a3e649b487f48fe70204042936884a71404645416982d2094c47147eb8c5e4f6a3f2c0810106065442387f31056217a129c253019a032c3f2832f22aa18bc32b85f70c2208f418d47e584a6005405f807507f217e406680cb004e1fac8aa910f0cae142411685f7238218449a685d5047a1fc43f247eb802a02fc03a8253004a230c9af87eb28b5230e0428241010208fc147823904a6005405f807507f217e43f287f10fd7142479b880e8fcb005401281330192051446187eb0fe61f9c3f281f7027e3842461c081010638b46528caf0b0e1d2c2e188958f361b9a448c087010618b429342539122195c1294891a2aa44fc06680cb017e02040128015010a020c120823f065e08e4147807518fe17cc284842928b606543f888cd010e020422f80851b16224498c8e591ce235946d88e8e84a7094c4664891912216ac44a425391b616ac461416982d2094c06580c9191e32242c388c7118a32147cc866906d5321606580c906da3212644c0cb019a17dc0658027045a021c6798085191233dc2c188c4991f18bc06580c9010a020c9e088d7190b4cec0658027045a033404285f7190a32242c388cc991333b42e38cf6990b032c013822d010e347c65c8cf31b0a0c8c4254c7f819a032c83f416982d2032c0648087010a020c2938635278131f626283da90b3199c1ee41698b02094c043808100ee021404188e32676322442c8ea902d231f46568cbf19720a9423a838b19760184072918490b34cec64480cd01924d3c42c8c7f0a6602140438cff0102321401480150db20f6c6478cfa98ff4d3c043808100520054041833718fe333466586d907b63324647c45f1022338a42cc0cd019214cc9a780870052005404280830db20f6c293863510220d3c42c41699c764cec644858101020094042808309ba323c6678d01066e0a946738745231e1af48c8816919d206040c391151941339e0438d3d071611c41f384051a8132266448cb309ba3492644c0871a3e020464486570052005466586d91b2a0f6c4088d1b08be338e223887e99970334a154c8b9f3249dc3fa4501810a020c1a585009087021404192b28ffb3214671827119f1094e7dc82532866032c0648085010618d49e080831996021467e8d1d069e0cdc43242538cae455432b93df065e1ff42c080831996021467e80cb019200540138cf10b4a077c3a586330dbe463c6458ce7043609a41a682531085322e0428cfd03be020c66580811916032c064826f227a094c19a88428ffb03240128145196e021467e8081046a08c4682828f19ce09ac09f87fc9f733ffc7dc50078ba611827ffc0cd0196009c2fb822d1a7734ec2c28cf09f7303240128145196e04fc4254f37819a032c90685f68f97175c3e54ef1805e00b41834eef8942186c9834eed8baa487a775c02d09563b7e29382cb8596148276ec20705213b4617b811906193b3e1d69352941b2e545068c6e9d9b09f436e4e7b9cf627e2765c6410c8a191c50b811f1669398e20384131cc53b263148673010a02047e582930fe93a5e33986129cc7398c6324a0d880e3192503ca0d140616c45034e7b875a27aa73ac0eb01d230ea737d1e30b41187630e830a9cd345f42b54e6398be01647224e5f83ae397614e91f89caf115c1ee4e558aa23cd2727c6410c8a2c7a725c04d233139163218645233125164a2811f12152cb65938b350b562cb24b1c9630b5625aa71bc251067d187e1a990e906e6093c30f4e358aa63452719d3e1006138ae31d911a9c4f149c9e585209c4b096c1a64e1f8032488270ec48f2179385e02780aa9c2b082c706c5d90af138261e684c69ba306e46e84de387ba14141ec4ddd80b601740308cb6994f06a40d08ca68fbb0dc414f87dc808f011ca174dbb80ae131a64ac5d9287d32462428ae28aab36ec6488c94874b09c400780090dbe1a7c36b881303f615541d28f349bb7175c2bf4dc38206041c2914dbb831232526dcd0550b0e3f8a6d9c29d001b161c006472188ee1c826d8c26f088e266a6d6c0df00d936ae0d280ef0d6136a615d82668e3743a41a9871a9b330ea42b54d958a0e44fa6c5cd85200e430c2c590d89b0b36147ff8583201136162c38585218932be6578d60994b32946aa4d759ace38dc0c28e4a995f39140c28e32994b38ac0c28e38992b36640c18d8a9923)) (q (ReplayFast.packedGroup 6 0x67c6788d5500be06ec6ae82a9037a35a467b8c7b080e32fc2fc920099ef34046a694591aca11ac6808d4d036a353c03d819f19e2355402f8d5101de06ec6ae82a90d5646740de8d691a3e134c6b3494199ee25046b64d019aca11ac6788d5500be067c26b8d671aa203bc26e8d69037e06e46ae8d4f05520c8c03d86ab233a46ac0a88c7b1a02347e1fc84291ad6476c6af4d0199e23554061931f279e354a67fc02d028d33f6998826699c706f46714cfba4da358a678cd5119e2067c0a88d4d1ab606ec0da81bd046a35746a78d691ad6356403d8cfb1aca016c20e846d221933ee0a88d4d037a35a429d8d6499f303b46a84cf79ace33cc63d819f01ae03546a881531a9a356c0da8239048208fc6a78d551ab2354c03d805f0552075c0768ca50fa61bec2c087bd0bf217c24a0cd511ab6057463d81b51a9e01ec0de8d69033e11e46b58239048208fc6aa8d591aa616144a04cf39ace05746a84cf1994231ea676c1511aa133a66ac8ce7846a356a672c1bb19c733246a84cdf9ace3d3c6af4cd381d6279a667c48307ed333624185f0801f08dc0078d58994308e46ad4a8d8bfe374a153c07d0b3635840308d6b01ba031c06180c5017e0a9c63d8caf1aca35446ac846b0c020a6c1358ca122dd0a9e2cd8d611ad6037401c840d00da1a446b282a708d611bc6b0859b1ad90a9e6a880dd018601f45cc8a8d054e35b42c98599142633260a88d4c942705140858a12951b016c0a887811a9a06845464cc5a2fe01b265fc46d23a132e66ad82311aa532be03180f701b532960d2829f0f0132860cf81a30342353497a8d4e991f10146b54c8b87ce32262c38d6a990f00e4642c0eb00d909d613a83e6990735641208d5a98ff03c4300849c932f161c8fc400f801e35aa3f6c2bb08fe4f5c21f802f1132098213ac2750b7d0ae603e914c83ab17f42c281d500fa01ec0058d571a9e449c1a182b904d2098a0eac29d00be1f4c8b781d503be09a44cb8d568f5708fc6ad474f88d21d2688b8d628bcb05146a6400f8b06101415085ff08d6003c1f387490ef21792007c5ff0542160c235800f0f561792007c00f001217fc15080f10e9e0b341348583080a1a548d5806d23f231ec6aa82331aa609ac8988d568e9f160c15085ff08d61bec3a785e48e43356415080f1080e1c846aa87ed0462356a3f6cd591ad6160c20385ff08d603c46a9803900da1a6434d87990ece170c3f6849c983311ac6b24a8da5ee353a4fed2a328911c069038371034a1c024c8c0970339262e2e9937c8aab17541708edc8a0715542814987956a2a441a98a62927f29745598353151924164c8898706a6262a2f7c5ef0499236e7c588d799a6055475a48d191a209bc1358d7891a335cc1368ec4919f352468648cd919a3a642238d64919b11242218d6283db00bc0f68fc307b9231e1c392fc918b11ac29e84030939230e63c8c650b16308245fc05907b921f602986430c8a0e4472b48798886513a29fc53f052921d629a850c90e721cc2c2858718cd21ce6118583183121be0298e4490b72834202841d171521561a681b7068d214649f811f1209212e08f811d121905fe087817e906329445438353154520a608d8dfa904b03dc40fc04d00e9207620383fb1a5d206620890c6901b0ba412647f7825e4d7a38dc2c70e35118e2eb84628fe3083c94747c58a0a1532231c3cd08c514fe00a80270a7d1a1628284c880ef1a143e290f300ed1a1634280768fcf3f2c3fa401d803a02040148015004e406237bc8430fe901de03b88e28a7f0b8410d4339819a03240438083282101de03b80cd00520fdc03b80cd00520fbc9ef87c9241e05a429f86f7002a009409c8081010606543f887f7101a0bd441487e7039638b419c8e28901b20746e0885a8def207c43986f710ad1fde0408083002a009409c81950fe226dc41488d110491fce137826d1ca514fe03b80cd0052238c1f786d907ed05a6014801522a102e631d917880ef02e442188690172037c03b880d10f1037e421934880ef1fcc0658027045a02e4421933b02d20324041836f06c6037c406885105f20d4c40c853f0fee01dc2c3813f1e091fde05c808101060c640ca8e410fed14fe4288653019602e43f98027045a05a403580870106092410788bf0c76154429f90fe901b0cbc448915481bf032c06480b910860dbc1b187f3004e08b40b4806b118e212c19783530492037c103880d04a223123f9c0b911c61f261978e3a81bf02040428dc7006a037c0438085204e49ac8124453846a0a3a192c2510e35094e0468452817305a43f9883110a20bcc03580c9004a00540a2934d0fee04cc08d93650e0e1c4c42a825306a2021c04080831ece02e44158e2d1c1e0c941bc8e47035205443e48e3c90ab00540128133019205141999010907f3e0c0a88ef29037053473e47f38fe64d340648025028a00540418133017301ac05c814d02ae3a9205cc0b91c5120667a685871e7d1fce9a687f28ff3103486647f3a6c2005401281330fe61fe40648081004a020c6ba8155028a383a3f9c015004a04cc043808101061fe44158e470192020401280830fe60514707813f10351fce3f9840d019202040128083103221bc284850b028a21cc43a8e0f09ba4e7c41f48198196020401381c71aa2037c01a926b0b02161c1168e38864b) (ReplayFast.packedGroup 6 0xa9e1d19438854b06fc2994299a7ca00c213dc46d03661e020efc137202107560249248837b06f480d826f1f9906f6138826d1f8d06be0db8194822303bc92340b595b2202456e8aee80170a946a6800b070901fe17e831e801f00ec2098c848017320c6b2873f001e06f400585e4801b0a7423584050b0e31fc3b1919d235648da005c29d19f235ac6a881a30016358423584050019002e0888d5103460a7402f8d6b0c0233e400586a71ace109c3a786af0e061ef46ae8d5b03aa08fc6b6827b1aa5002e14e8d6b00fe02d40058d63072e11ec0d78d67083231fc3b191ab242a47e20d7c07f13ce358a088cd510a7635a4088807f00f6358c28e8d4e822335440d187ab1aa214f46b3853b1ad214d467c8d6b1aa6075c0888d611016120421383ef0a1e06b61cc84cc822311ac2c3939a80fb11ac1fd91ce801f0f9c6b081df1a9e003c23a8471022235a2007c2a7054a353435f81af001e355403e8d5d07ce3584644800f1aaa077c6a782a51a9a01740d6802b05721f4c6ab81d706864bc49798d53264209a41b791711ab101f61f38d61054a35340078d55064601f414c8c89035a003c3e88d54835f0d6c6b481df035e353a03ec35b1ad2077c6a7807d035f01fc088c51d1ac501f60078d55054a353402e81ad0d5646ac03e8d6d057645cc6ab407d87ce35840d6858b0449003e1ad8d69001e0adc6ab82bf1ada01f40d682b11ab233e41528d4d00ba0af46ae81af0d621d4c0ef8d4f07ce358428e84391ac5003e0ef8d4f0222043c0158b990cf235940078c7b07ce358467387208cf3219c6b6400f87ce003c6b0429983be353c015807d1aae05f413341df87ce358460c82991aba19e46ac81df037a33e41528d4d035201ec02e81ad01f61aa435e836d066a05b214cc6791ab219f46aa82a51a9a0c8c14c46798e8a35b41528d4d004a06f415a86790e8a35b41528d4d07ce3584242877286b70f9c6b082a509ba353214cc1df19f200ac645877906b60a646ab4c8b87ce30646b041df8e8a35b433e8d55054a35340d481ad01f60b0415d8d5d1aae0cdc0ef816c8e8b0a9c1528d4d027e0f9c6b08477054a35340d481ad00f619f46aa858b0fa119f601587450cfa33e46ac8941856208b233ec74512820a946a681a900f60f9c6b081ad191635b46ad82391ad631ec2c1867c99171d1401593f492830f9c6b0802b08ee4fd46b647458e8a35aa1adc2a51a9a01ec02e835a8ef30a946a6807b00ba0cdc1adc35b1aa11d161f38d6118320a9c2c082a51a9a06a403d83e71ac206b46ad82390cfa31ea39fcca11aa90f9e1528d4d00ba06b401683e708ce120423d84831ad2358c6b28d6d036201fc39f86b10ece13546b3874507e60fe42118d5f1ad617ec43c474587ce12046b482a51a9a119c0d88d650e7e06b423d8d6300fe01743578779090635b42c091e91ad50f9e01683e707dd1afe0d18d5087cf0a946a68385084e33246a842eb81b208b20efc6bf2356077c110c32304410a9e39f8d64854b06f40a442a38b2a167431b4299866a099a0d6c2a3035a35b41508ce8835b0a8c14c802b045a0a9c2418d6108fe358c1c584851ad2359415180bb01f600b400b801f004a2e642c08d6b080a0f9c3a286bd054a0cd457a81ad055604446a742a5853200ac0de82671aae0a941b68d5c854f0a8c14c801f004a00ac0de80db1282099c6ab829b1ab20bac1538cb885d70bac2f84941804a0a6400f82a3005a005c0158b9915ea12b4433c22d0557164ca1442a38532007c012802b037a3554155829d054635b46ac8d5710ce098416a85f290cf35541548d5d053206f41b682ab1ada11fc6b184831ac20e2c2428d691aca0a8c6ab82a91aba02ec07d83350686353c0d686bf233a323c6454749834e32fa33cccaf070b33b463d427b853a354407684830346017c213827b0b020fc49669233070a0e3c6b18d691abe4cac98c873b276635aa13dc29d01da075c8fc86df22f61cf413d8d6908da4e2403f874884f7120c88b880b07de358c6af838510ce35aa0dec27b18f606f41fc86791282358213dc1bd1aca19e46b080d70836104c66f41bd9aca09ec2368d69037a338c63d41bd9aca09ec2348d630cf235840de8d6713cf109c88b41bd9aca09ec2368d69037a3534353c1531aa109ee13d8d5d037606fc6a68d690d4e13546b346a78d4e31ec33c8d61084e250606b80c319c909ee6b2873f04f61a9c63d86791ac2035c06189e71a9a25042138ce587de006c03a49419282359a4f3ccf11aaa359439f89e7033e0aa48fa4cc982a6359a4f3c6791ac2035c03f807b1ac6353c1cb81b5037235346b484d507de109c6b346a79aa21a9c03d8d4f036a3322353cd650e7e09ec6788d55033e3394353473f81de354213dc5810cf235846b289e718f635446798425084e35ac6af8d670a7a33ec33c8d6124da35946788d5500be067c06a8d63119a0e2424b87630ebe1cfc3c0886705460a746a98d571ab2078c13d826099e719e46b080d707e9279e2c086791ac2067c06b8cf313ce0fc4966838f1ac6357c03f8cf699e733c46aa8ce5855233946ae49e78b0233cc33c8d61033e108c6af803b13ce33ee03f8cfa99ef00ec4f3467999e235546808d4d037635741548d651aa203bc67b8c7b080e11ac33c858b1ada35946808d4d1aa203bc0da8d4f00f6))) (q (q (ReplayFast.packedGroup 6 0x4bc45a81d11d6a511c03288b503a23ad4031835b09c63e1c0338c891c82193433087cd0efe1fa426e915c8c9f033c43d806700ca018c011888d0c9e0e8c4268e391c661fbc0e38c891d6a235c4208e4186464c4271cc06500c6144c1ad484d9042033c446889f022a008c032806306b6138c326884d05e62102719c12f1b9f1334467c6350639193e032806306b60194031889f0c9e220426288ce8c9f227c08a80cf111a008c420864f09c6373a1b5c551094619441d58e6881a3141c06940cf90f60344067806700ca018c1b594250cde22d442981d119120e941918eb49c5b175499f4e298a2a0d6a301c5e10c05386626e8f2e9a8735fc7844d398aa216ac2b54a7d8c763a221a2c637068a126a40ec81d1a863cec8644a758cf642c240ed3d3103a34e2539ca7d14e6124453a4a7d891a124c53e43c5878a048270ac62d0a124a2a708d0b1213e171c8154e0f8bf618048284a77952616e453b44e989d22d5c87d8b6a9317262c4f883a713c937ee21292789bdf175c81c4de7871e109406383ee90330ffc40c4de1a17e433c1fd90da9bb73e343008f729bab03c40778f7886d3032442183689ba73dfc6f081851e91373631d863d164d371e2348445092e46dc0494dbf8baa184a6dcc505099d36de87784cc9aff35fc26e84d5212535fe84a84d7215135ee1f581e6895b12b4255803093ef35ec4fb8d7f08923c8a6d8c46f0bfe1272684cfb31f56162c7b44d079a0e34242ff8d429a0f17ec2fe8d069b5b36b40d081a91d5d36b675f8ea69037206c6854d9988fe10fa6c5c17d095a044a400c0851001361603d91129af301ec8c4491f83ae265a1a0c1b7068205fa48ec91d123d35de03180491c652a362378a8c8fe71fcc0054d75a1ba17f48264d7396d22dc42d58b5e9adb0d9457a89369ad726ec4e185ab136915de309846101ea358a0c5c5d90aee062c9b94d698c6a129c254883b2525359e26984d51e09359631786330b41358e230939308b9147e33e851e92a316bc2a88d98925725444954d6183ea4d726afc81323261b923ecc0150fb124b633b86d503f515de49685769097212c4a3811b13f524b694a82170afd08260fe82090061247648e892c860f459418382a29abb0fe403649f992b616e44b54945928a047408d89f89ab7504c4e8495183a225423d7cffb0f5e40aa48ec35312392aa672694451d8125364a68f7b0bfa3ec24a6c6010bf63e02493c9271552071c4a648a39692228c4b54d598c5e18a431a8cfc8287042c0a14d578c6618bc31a933103d236a42d04d558caa29b21b1c0d701b2033457a83629aa73e6489d422185520882462c0ef11892076202881c9aa310f47754d4f88de373269ec02b1a79220e2388882990f10746434d4d8bb64cfa6a4c5d308b9351601a8dac86070c0c8a548b18c7a22c26a0c0e325f534f600b940490c3005c43041ad871e06b269dd11708c117be2f7824a9a3f0a744cb41b383664d8a68cc12d024e4f1a493c1c903a2249a39ac1cb0e69344e2ea92529a030d4c6764cfba1ee02ca67cd3810c5a199a67bc13f1e4d33ce32b903904621dea678c433242e10c22a0c1d109f61502676c2f922850436080810d099133a62ed925299cf12142f94ce58ab640c2671c3a3254d337ea10829699a7190c6a24cc9894618f49634687823a1a1c9aa49cb89ea272a65fc50725b932e631d9148907f320c87383468dc340846f7826d207919ee5b48b710bc22dba1d2c83f1a150bde7c78f0102a2346208cc1d700be09c401f80790dbe0e9434f86d70cf61b840fc82f7023226da658c08d21f209e263ec4ef09d613cc56549f380ae31f2468c9f311a235da650cef1249d325e09f8328991f04fc3bc4c8b82f2274a644cf5f1da605446774c83857a08b263dc1b706d5306621e82e4973b0cb418d862f0cd52e66283910e9297193c32fc6390cbd1e162358498876301041d8894b012115b60fb87850e1218742b64b658c7e4a72341c0610d0513b657984ed15ad0b6e16d837e95ef10a41ea4acf8b7216dc5794ac5958a2b3c1d48af696a30b9c1c14b4f833206fc1608add82f20db22b2c67d0aca44e400c813295b30f146ed406980d250024fbcd7b1e2127ce04488d11d8609c477049e7a49e0fba4ecc019005604d24ebc02b005e4a143e583da9317276c4bac9d7075a27624a1c12b024a4f1a46dc3192611231e09b8867a8b6040c0cc48518892111c84d482f90a2047408d89f290130d4c54c47d38552334a15bd16d28120d1a10ad295042a0ada052c04f01491f464e3831c8f570c040a347798236057c95693648ee704fc52a474f8c8e455418986368b6b515c7c540b5816a2d443a785bb0b6a2d3a3a7cb510e9e2d6a303c48f0c0d1d4e29894028e9f159c5a88b648e8b00bc1324683918e11dc34140e1808203840c2930302d51cfe2ea898a813302642b642138256084a390c12b00fd0b8e2ea82e28d7f15ec319831e879f0f3c26646af8ab620ba355c1c723691a9e2ed82968427084c03f467d805a006c09946798cf2047408f89088cf3250c08d89f68bcb270c4d68491133106f60de8de11b6e09ac6ea447b92d6046c50b414f9a26053c70c815b1961053e0aa814f192d10e612883e320390f9e5ce8f40870b1204152435b92ea236a15dc301024a4aba15cc5e10b66180a15bc5d90af9) (ReplayFast.packedGroup 6 0x20b253dc3ab075229ea153c2a71c6545f61e185149e2b07fc10683191e290da60658368a2f718d48bcd3e322d945ce22d819ca2e33fdc41d8320a2db0bfc7fb83cf1da943d6271854d163d211e423842c89530cac31a84a9094e20f2707c3c907723fdc75286849aeb383c6ba4fff8c6e4f8487a4e098eaa0d1a3bfc2291c11197e3bf865f26ea0bfc1e48ffe9e93176c7a4507196662a1c5518fa1134938de0b382f91c6d0866097865f099a0864838516786560e0c16e91658bba4cfa8aec63305fe0c047578f50a2a70144143c28725d504360868146a2a3465c1be4f498656191c10382dd1f864b6c6ab82908d5f08643574e0984b607ca3a0cf491d490ed62eb8e08802300443a083b48b5b29642d68a609e93096c7a44d0b9de605546854465878611928a7c5ad130d453687382909cfb342c7c181571cf9452e218843307d60f7254fc17b153e149431a8dd0953f05ec29345bf8f3216fa524ca8114922c8c4ce8fa1153d44f61959112a093174c1db9048a2774e3c9b7513982fa4d6a6c5c3051b15445609e831ca22704bc719831d220f0f241dc8ed4a1f343ec10681ff21f1440657a92baa1f70c6c190812b1da943e63308ed506390b6e06280c3018e0db416d50f387d610b223ccf2d0b4906ce23c81b298f70bf489090f318f62c42879c2fd224249fc1a350ef80aa00c2797c2ff1e5d43a62ea8555040e0b8487392d5052d41c61028ea49a5301dc83885cf22ce20461e082ff1fed1fe63fc8811275a34a286cd3fd1a22103483450d3a7220932866c1b90a6513c627887fa9bdf083c6f750c7826e002a2d1c5a3162206dc3aa50c5907601fa826c0c5045649c22b9c6430ae64132861c0c705dd0efe1df8120a1534f8409a405180a201540ce509b8ab61dec1c78956a0e3083c83850999d5e15ea108c0c7014508061088201006141fe984941f0af541c603b86bf8af61afc2ae855f1fed41862428548a0a3071c492504d897e18da81ed245011540e61e98f109c130f3496c8e08a06344e49f05027a6e2011c2194f6f93ea091a368cf6f0add15962b286d09c4f1294713485d81862172810c645094a18da80ed01d0c21407e12d8290a03b3a5c1554ec19b763b022bbc5d30aed3fde0988ff6a03714cc0dc8526a0333be40a88d109b7736ec264501580b249f2804c2e11b7d3f362528fcc9fff0ee40184ffd84a2407a7fbc12900613f7e29785489f9b191449e9210960f0bf4583832b041a3f1e5888e231f8b040c09a4fc385fa0cac96d475d82f20bf43b6875d037e24da7dccfb915e53eee3fb8d68944b04bc3fb8a249f7328fc27a9316959f02840cc4a6f92962bca512cd690991252e51f894b15c22b3c57848099f7228947dc880914dd3ee653c8353147d3ede7848d2302a23e5a28fc51f24893ec699882649f1f4bdc9ec43e7811a0f9a7c5c63b1e691de60e387789e9b1ba40094f279a2602ca647c1c909de323a792c13f1dfd3c5675284c89bd3071c7a6411382260f3c01842df85a60b7c06d4de59e4e3c542218f24888f111c6f48445088637926f4d061089237a2223cdeb20e2111c8314f8785363f727c0c12f1c450f66a3183d89ee73ce46764f6786a607447a6d14f19d9257e4af82e49e9308a49cc4f4384923d041224825849220941224f4181ee01d279fd2f7032d3cee9c8819c9e6f3e3468b81511dfd0a2e9c8828b048d3cbe4ec831e9e170b9c7854db781ea02a2009c0131b6d20060098800895b004c2564d69802635a2104c0130411062e009818a9adb004c6b6436380260d8a68cc0131a3127d600989f4842b004c10a49d78026275a796c013278d250e009894285b7004c16d4f238026474a14cc01305313c4600992949e17004c8f94ef180265072775c01327f533760098cdc9dc3004c91f4edd80264fba76ac01327ed3b1600993f29077004c41d4af580262bd2761c0131f891b1e00986c68f97004c3e54ec18026440275fc01327913abe00993729d53004c98042d580260b52753c0132479036e00980da8063004c0184ea5802643ba3c7c79f0f1d3a2644c80209cd304549734e5783964cba720caef158e1e347208ad49ca7071c9df4e47858e1c7a722c4350171390624890ba9c73191c9204d7f86564b7a46fc5db01420a5246bc0ab26e2013c266478d95a21e3456f48b5860a0bf4099475d84261d7241ec0131079222644492e90f6522a69df922711111fbe8a985428ebb004c3ae92a104b612b23e7c3bd098d1986009812b27f1004e00987ef06621fbc88786610f9e1fba44fc4e325b91f7e1c387de911b034c18f465f825e197a440c84d063d21ee0a8814b16e9214e2008fa8909b18d42644841825e1332410c8d102a21ff23f4cd950a0e4eda353c4e325911a1e31e86868cbf4a4c069c6350999034605381948047176492940138cbe004c35380d3111a0cbc41080d11102008c27c884081a7004c3f480d3065e1fbe35388de8fd31a9c32f850b11bd1dfe10392928d4f197c271931710a5197e8e694248c9f42c47fe85872131019e1a9941521d101966bf8f0a80c70284353401f8c9a197a009c06700ca018c00f80130c9e04e4808464f80ce193c032806306b6141406947698ed23bea033c0670cc31984454476d85fa4aea330c89f022a033e3b6935480cf193c067887b00ca018c1ad889f0a0a)) (q (ReplayFast.packedGroup 6 0xf04498424384861e2a357c515070b196c3c5836f070a1aba840d1170ff141f627685ed146a4382771c4f31dc524c676a8930919f233c265506f846e1faa833c62d074141967f681551da5413e82785850b0e41ba827cfe70b063fca7fecf2b1e2e11246c144f7a1ca2c6459a84f716913e3e8cb8f8e9f871fe47dc4f25865a0e0a696d0bf217610746964f1b865a4e72780c05707b51e2e8ee878a9deb00bc1f7479d96620e9c58a478b8f161e745998cc912d11e2e6e2878a9dc742fc6a3841321b53b161c787ac9d0b00b400d81349b0f48ec1904d7f85fa01fc4e980571f8935d62b085a71e8a0e82694c5a5249e447c4f34d05806e00d4005481d9a060fec682437b8496320c1bd47f98ff22072686c41308023c6a683c5b30b722d4a561c5dd1586117a67ac319099a06b4316863107e63126118895696d7341c6a54b6398922d8c20e84111a192d8e68b841320c92cee5b885b916bd2bae98f807502620c8251bd0d9146d2a3e2628a81877a361a41ec4a9098e13241de8129220220f2530c1d70232397248ac5d724a5232e6ba90e1209e17fc86d4385865a4a6419688cb070a245433586570bda41f451ad3d115e1245646593df0bda037c51a8af127a20cb47a48f012596227c51c908107ea137483748cb8a0e232a1c2c32d221e24541c244398c8e10e251bcd1720ea101c8364915a7be17b406f8a35122a4b2a51ac4a90486512c19691211c4608340ff8129098a45c490f85dd087a148422f885d014524569ef832d1e9228e41fa91550c5e0c6c18e84c52682245221cc84305fa388c4dc8fc2870b4b2c121944b27be0cb48aa80df087218b431591211c4607fc2628ff7243e177421e8521070a0e8221cd1751e9228e41fa8438943f18cc1d049b98c6615842b189319fee0c7221cc439027e3b8c77b83e311a510e650f8a610872260a469ca8f13711e2e3c584e311961be23c5c78b12620cac469878b0a26292c8698f491df628d42dc813f14b528d651a813f149d28d609f891b1502296a469c78b0a260cac5258b3512d6047474289d91d8a2c1c4e18a9304ca3ff23c5c32d1e92234c3c58e3b0bda4f447809083065a38eca25813f146e16ac51a478b8f16234a48ad0671676178409f8a628f170cb47a493df2896443c8aa862f06360c741068135005a27cc1f98aeb1676128c09f878b1992245259dceff1dea0ffc77b4aeb8bda2bac87885b91b92420a575c5ed1b923c02540c11d15d5267654082511339234e4698af095d70eac59d937e91a725b459b93370ede1e24196944b22aa18bc18d81f511a62d72568cb4d039225ba498c93119922b4255cc2511345299e2468b18947303648d3489f837e47bc15246af9572227c51c4013878e1abc45083190025227e5b7889f065a2bac7a48efb027e299a575c32d0a1219a4317831d022a36245994aa5a0de3fcc2c3908289cb13945914a6589ca2cca525c67b154928e655c8a39230e138c4654a39957228e41958a65149641ea532caeb16d613a42d98d2921a62d8a525caeb16d6144c52584e914ca3d247924a4b9a524cfc2eb8b15091e41d251ccb6d065a443c1968a4b1c7617b49e88f491a6a28e2525cd7f065a4554317831b19ea0c74262933f289604a4315862d1c76292c2ee8843107a10f417290fda4660e8280fd0d91ad1312683a8d11082e418a525c32d14960e0c1be823d23da035c62483f521b131265a3849307060b0c62492be9f87130431b4cf5949633d2566cfc30641186e31e87bf0f120eac2b5861b0d1d292e196910f27be0cb42838f49203e292c566813f16560f8c4a78ef6a03f0cb4334862f063a04546c44ee79e023be42ff8ee69f774adc8be92b0842f085c9524013840a004a10bc21700250a560428081052914fe92d911486b3175404280810a7e0a4a0a0c35902820c9a775c2f12651082601782e10412175480f4d87a2020c72153c2a727e126360e4898c99c7071c49442bb825a049c7884215822a43f2109c2bb042601fc6718214954b17b483e45d18ba24422480c5d11b0e3baa068c14925ee482406180d083174d5c15d818a90833eec42045e3838e240210fc5590bc6087a10cc20f0431253e9198548925324a40e8894e9247248c0e391351549444e1f98399098d440631a916c9f331fdc89e4e639f3244024a5c65b129536c60788db09aab19346aa4d578c52355a4ebc02713ad07b60f081ec9b9b0fe473148a781de459a3e5c3bf0f95086645387f7043134f63fb91128abb00b469e43bf8aba0efa31cc6391b99329625393e28cc718fc33147d380721f4a3f2d33b0fc92a361508a8c8607009c181422383ae088a455c40d1155275e00c89d6834f03b46524111834e04420f6c01903d91c0607687009cc71074731516788d648e210ad3570429248e49181d1129124060e889009ad3419483683fb20e9173e09785cf0fee0cac6b491dd22cd434e195855b041e3d442e78fc380ae48ea7a4d209028e0c0418e4ec59f860b7419592db040e191c7a4918484870cac45e81311f860b7412181e921a5382642a8e08914f1fdc762489b8bb6026c44d426790aa229a031c8df00c60b4c1334d598c6a0c548bc4243a5b6081c121939100ea4d0c0628d58a32336a42d3518f80ae0f72869c20721a64d0a8c2c24d1aae49849a14d699ad24f8c87c517f9c1e) (q (ReplayFast.packedGroup 6 0x10f44c7c5dd24a512a629982e488733c6c21c421184222b2c061853f095207fc1068ea51a39084625481ff041a24c41088cff06b5084625481ff041a263c80880df0952083c0ff820d131e3c3c32384c51dc63c6c33a85dd203e390410883f49e37195c28a4ee389520c5c06f820f03fe08344c78f0f1d4a07d41b28ee3074a24fc4c38ded0aa225f2771c647137218da4c7ccff126112a606f83651b8a191c190831b026218d431782ff1f623b8c78d8acb01ee0314254939101be19b42768db527da263a78dd20906b53b8e18d8ee31e362b2a1f3c3e712093c6e061925b0c6a3472771c31b05fe4dd48b8832101be48247718f0f86ca383a771cee306413bce06c90c29dc71314762d01f072e389a720c45f259a407a714c64715964e4407b80c510fd383e40483a49bfb202482c4be99eea2fa47ca8f931ec235bc0064ded930e16bc49f497d8c76468a24dc31d0c5e18d4711864720222b2c11e8233018a4fb43b4849b1bda25f2430c861028d35a66b48d77a0b635d682a840520ad35a64c3893f0b5e35a267ec02d028e38a2595c0d501860bba518d2f723760d22254c22d1e850ce66a8833900610cae6fe911d161a4b8c1d68b2a81bf0cac94d832b1462037c7118d7481bf3904107820703fe0cac5188b51040a191c06f84a906fa0e0c330823d1aea3b8467e8674960f045469f44a99c8228c40ff80df0952081c583832b1aee0e0a416d2c3167112a61028e0f095220b2720ca31065644846ba4d779aee47b40df8549146135de195837c9aeb0df41c18a3723d935ce6e28b7094770e442154a31865628ec5188f49070608f48084d47a20e133269fcb6f163a2ce49c58b5e9a5f17845a94d2d80e6092a68ed29f0a4510be125859d085d28ee1958a3b070534364e283e792de2b441f38b1c94970eb459a4a3b9462081c52580b3146208f41958f4906b6292c1028f99065614448aa862d1476500c0df92ca99fb0fa42ee8b9d876e10b2525ca3101be292c0ff832b041a24c41038b9d235e2c1c44f4b9d9462037c5258dc31075292e518823d01be0c5c10682050c8e00b409a84a907722e7496e8a4b085d2e76518820d005a04d4102850901be12a41dc8647062e08f4563c42d14970fac1cd86590c6d28c6195929b06560e0c1028a311f320cac18d8ac70c8e0c84317863305fe037c6bb8b9d22aa144458f8dc5149533de2f68cf694630cac06f8205158e01c418d83212476441c31a8a31098d33de8708e310cf528c6102832b063618bc8aa80df158e0c84323863305fe35dc5ce915d146233066e28d7294630814195831b158e191c190862f0c660bfc06f8d77173a455427185ed1c6228c25cec3eb20dd2b1e195824d040a0cac18d80df05ae2e747cc90fb158e18bc8aa83eb0a2210c25cec20506560c6c3179155173a2b342888432973b0cac16b8ac706360bfc18080df040a45c488390f295974c7c03a8049064121fe67e828e888f021c040844710fd2aa655484189037206c7794ac195822b2a582cb23074e2c1256ac9b50b72270a53bca77151528ee56a8f24946319ec84142439476090c5184ad5a3da4b2a563c31b04920bfc1164ac387aa3f0a554cec507b52a3e262912a91f73ebc2038faa907b2aa437bc15711f51066771880d083e105420c8d2a870b1bdc1c284010826424237bd0871a36101c84245cf8dee33021b6c3d510790cb6209840720890bde01683da85133e8c9348d2e840b0814195828926820c82102c32b051208140958b5100e90a2610285cf065a0e0c1be82891c4647140cb4289840a2b0c2e78289065a2a3c2878ac7062e0df41c182b305ee064c86a836d146f06fc2a442f7840a477456185cf05120cb4547850f1e920df42a48b4f1c7648cc51b8a3505ed2b1e196837d07064d3487d9121063618d4319921f238a066422d845927be43f42a44a8f8fee2a3c7194289840a173c1968ac728960a22563c3830642454c0ce4289840a04ac2e7832d070647743238ac70cea0a242ee4ac7865a0df41c19121243e4bb48e281988b9f173c561c32b1e920d6a540c7f7025e2a0251eca2507a928ce51e87f519ed244e06c826303e520f6406881192963902406cd2d101a10442098d46901b34fc20b90da8feb2bbc563849115a9173e10285cf0a25081619582048f17511466046f79e56104c78b43859a3a0fec69042058f1608145a88aea8487124451942058f16090c102831b06421bdc17f8131267e24c41c283bd102220342ee43858f160e14102831b0c6a131c283933f064204c43198243049a0ba42bd87f4840b4a6c10246af9e1e3434357420584861e2c56180590dee081412186f70f162b0c02c8913107a4592489c4c5063a1bdc76a8a8f12264cfa561c78b04862b0c26386f709512b0e12183850f16373c0988507041e07fc5ce837b267e1fd63fa8ac2973b1e2c0ff8dcf0262037c498820f0982090c5ce824b05ae35d488b8ac3267d2e7611783828feb445c3fc8a6e870b090c3c583850636448419082ff0fea04c44988b9d070a0c6c3c58635098e3c6c28a4b9d898a0e3c5ce87ad1f711abe9d58cb6870b47743c590bf0d5e0e14276820f016a4b446a3907d24f23cca840d081158542fe3c586af0cda08340ff8dc5217e037c498838f0f5a2bca85fc78b0d5e037c25484c689db13cc2764205840a) (ReplayFast.packedGroup 6 0x2c4224dc2b1040e037c1b2820f003e126c430835b163e08f411993ed0ed228a4664890e90c707240e38aac8563007c055832106360ac46c34857999220c23f2d14519921c545418aa11a02293224dc01f0a210ac6038920905620d6a1f3c56912450ac63178211a2aa1442069cb1f20b1007e05582b103fe083400f934f1d4a45fa00fc2b1041a07fc05580d304220c7400f884307cd007e05582b101a6037c0ff820d221e084418e83e700ee007a1f3cea50fc9007e1b2801e86d340ac820826d1bf10ce649f914f280d084631a83170991034e06982b1040e07fc06f821105fa0ce411e861118f602c416083468673084471184c5056208340ff88431d4a3fdc17e80ab0a12191c56342118156037c19c831d042210a46e742118c6a08446a34339856202ac28480d3041e130419c823d0c22177c0948edf086a3714464433986d202aa069c0df0562083c0ff80ab01a60ce4119849b063a0f9c4218ff707724b421f3c0df0562034c10681ff06ca215c3168ea5263a0f9a42bc0df06ca02ac1588207041e034c19c823309360c7411e86dd03fe1f94041807720b6247448293471ba6218c16388568fcb3fdc1dc84c6893707d417e831706ca233c1d1910700ee44743f2433981a60ac405580df067226e418e433985fa0c5c1089107119d034e158820d041e081c0ff864701a60c74262849b0dba0ce442186751fee177421e845e86730c740948339131d126e069831d01be0ac4107820703fe191c24d88430cea3fdc2ee8c7b01aa03642998c18893702ac069831d06d3482406f850906d1034e05580df05fa034c88384290421034e158831701a50ac6055831b0562448406f862f263a0d9458b910707cf01dc00fd05b003e501a108c36504210ac618d863322420c840558509098a48247a882b107ce10e6170855503d209121f3c0df22420d946a68dc5280e0e9482d9261084e0f9c0f48237051d0f9e6e287eb0bda126a158d12101be0c8405585050a1213141b2831b05fe18cc31a811505621b742138439156e21fc11b86110bbe37141f3905b00ee3fdc1d0843511932d7c05c8b6e90ff0c8418d81152242037c32387eb048a23241b28dc507ce416c24dd04f16d110e605582b1084e141418d8635093610e417f86330c5e035406b90a30459126e18d80ab0a0a037c31a8245165610e692d8d1c85630c8405584c506360bfc15880bf018a3fdc216824907d608b2158c321098a02ac06f912106ca0c6c17f9375056210b4124824d05b208b41f5821122e10ac606f8249049a0ac417740ab8156153421c8acb0186037c037849b10fe361c10780c7257a031407b85130f924554317831d1d0a27cc6ef83f50bea35a44048a3520b921fe17e8e231f8a24da24dc4391596037c95e80c509360bf4890834725b607fc130474f827e29a224dc43915964e4406280f70c8e126c96d82070c6a18bc43f449b88722b2c0558507018e037c95e80c5017e03dc323849b06360c740ff820f1fee13047dc874f0c22112c6e29255280e35da24dc439159602ac28380df257a191c31a8301093649047dc8dc5280e3b7c9018d76893710e456580df257a02fc0378ed50156141c2718a41064206b481d82330fd602d424d905a948310e456580df257a191c05f806f1daa02ac28384c5062e1d3c4508dc524ba21a23a7cd511c0d126e71894068873126c88780ab093610e417e8e232242083496d85070e9d126e21c82fd1c46448410692db09361d3e09a81031621126e21c912103fe0bf496d80df0e9e10e4890820d108607fc752849b1c463fdc10784c7071e1eb4537449b8936144a3d5c0d5165617ba24dc43905fa44840ff92db01be126c3a7cc7b05b2092c826883e893710e4890820f14de10e471184c516c510e621c831d09361eac0a74439893610e406f83650e9e512c1078acd251222846e285ed280e19ec37c90ac8e9f10e4742849b1e02443c3a74951a13a40a42e390ac8e9f3ee420c849b92a20c8418e86350c5e18cc3a7849a92a3126c3e492092896037c1b28e0f06ca3c92498c93f130e37b471585510ad625441d58a7b14820d4c54d4869a80e16d633d905c893710e4289436986ca37141b444398872037c8878dc506ca3ee4a0384f320b110e605580df06ca141c21c831d0602051c6e29407103510e6055850701be37141b2920906d3501c1d240ab81be02ac05f884306d22b2c108d33b074a4d1c43440ab81be02ac96d862f0422126c33584388937143c108c0ab25b6081c31a82fd0c5e38a417f88bd1fee08443358cfc842302ac45e92db05fe3fdc103863505fa18bc71488bd098a4b6c17e80df0602051c7628f0e815702ac108849a8a7f2c7c4658b708937037c8878439963e16d2108c50f0157037c10880ab05fa388c63d8a31018a2bac1ad80df05fa31ec89080c515d60b640ff8439107e092a055c0df06ca24c4887853f06420c74106863506023b543e780ab028e13b424d453f926226e456580c30a7e34a642e93cc937304a41ad92f7237e4f32498c9311c820c72498cee3062e07fc1068931005a3a9410886471e662b2c11e82330c224e3c4dc8f1b1a513cce2628317005a083c06f83650c8e051c787901f073618dc78d8f25874a37b479b4ee38636390631791550a29084606f82112242388c63d81ff041e3fdc06a80d90952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b145a1848d210d215e84590b11c222c1444e83fc9033037c42b44e587ba0e3c00f8e3301be0d941f58dc510323ee458f850d09c920661f588a489cb501c27b90a087bb00bc069801f07ba25f44f9887f09ca4b6c103862f049210a498e44e587ba007c069897d13e621fc016802f00523abc1d18d3d1032037c1b28265138e4c74317831b063a07d40a381150da2219450f8431047a29045ae8b3f09ca384469790a70c02410a520d11b0ade4c6c2a88a651681287e85590ad1e122544849858314bd1b4641884eb0da1271e016802f07ba00a44be8eaf04ca007c06989f310fe0e8c69e80df06ca138c57b824903ea287c43289c7063a04549618282943f24fc41889870da218ec2a8856f0946194408a878328820c7243fc02d005e00a47578d3d01be37141b294070cf6041c1038249085221fa4f9c02d005e0f74014897d1d5e0e5400f8d3d1b8a034c7018d7b06360c7458f81f5160d25f640c80d30cd627cc4be8a1f263925f600f8819133a0c6c06f83dd25b6034c3358d3d041e27cc18e811503ea138c4a0897d24960e8251ec5850b063fd24bec365005e099443284a10ce21efc96487230f122cbc52486f3166d19ae2b090670b3d0f7606f8365003e3714069866b07ba0864a2594070cf625f21eec01f07ba191c1ea812f117a381a51dc0c50bdd19ae32381e7251a4b6c70343dd9032034c00f8e33133a0c6c10783dd13e6143c3358a1f8c5a18ac1d043dd8ac2380c1ee49f381be371433d9407005e0d944ce92db04ca26e69ff902c933b18d450f497d8a2e21fa40cc97d103225f4a259164933718bc714824892fb007c1c8839f01be37140698365280e25f47a8842f0cf63304858442f872238cc1cf85a71af6167c18d8511046608bc217487f963e42b2083d4070c7221fc083497d9c663d441eec50d07b9034e00f80d312634d3487c48a5871e38cc287866c81a7007c0698399114a0846043839721f1034e1088e3901a512c684990a1080a42aa1d2c7bf25861a3c3c484b081a7034c3e485ec850719c4391897c81a7037c1b28dc5280e034c00f8283269a43e41c988a481a7007c719851101a50a0e108801f010e10f487c421181be0d9400f82110506512c887915509c618b4317862b0cae4b6c18d831d10c207d40ff820d022a0494097850f10220e841d184290da20e92452c5210a4e121486646d1927e20c44c384a30aa21b4425c4811a1f2447c06585f68c9304544a0435395122abc1a98a5487bb28f4498428385064b6c10382ff07ba0b842aa942324f50f7606f801f133a289414192db163e0d9410889f308620f749f685719b8a2afa1eec63520de4b94290428381be007c4ce8a2504220f74023828303fe08f46e28265280e2c7c19cc365133640fc6fb826d20510a0e1ee80df003e267419c836504220a0c2b883a3008e01c451283211476045411b8dc501a22c7c3b489b88ae3037c00f899d067210ac14143dd81be007c4ce833908620a0e5128b1f12ce20441ea82828673037c00f899d144a08444f9843100e2011c039842b074628a451d81f5041e08cc1ee8395163e037c1b286490672427485090ab23ee37da19cc3390ae1192606f801f144a0d943f585a501a20c743248769022a22944dc4a3b81be007c5128b1f133609142268db494530ad4177499b86ca241484e90a11bee11144cd49f381be007c4ce8a25163e20443d6925d159515c649f9407238e15c24dcd2c3149d267600f85151a7a144240cc9c725b50846108801f010e43e40178da90aaa4b6c317938508fe428c2f64211803e021c87c83911c66037c108831b063a083c08a899d221e07d458f8818933b00bc132836509c625044c7c8650faa46a46c4897da0e22942432c63b10c925066c48830926310ac1418fb89033371469f42118422206400f8087147643e240cc01f010e43e410883911c66037c63e828310230d946fe42118c5e007c04390f9072238cc10847f59ba214ca1fecb371b922cca141c7f505060ff485e8403216d1fd66f088192176101485a43fd881e0ff486447cd87aa20423b7cd27214a101c84b465d846e359230ac0b514e913f649f9407106213f42dd83ab097a1dbc3b887890f9a185432e47e58fca1fd459348c99b8a4ffa43fcdc50c761f6c3c38b6f167233047678b1c89fb501c27e883090cb18f4613899d1645092612689410491215e4988808902b37145b441079516296c5ab82f9020d1e7684490290f3a1f944ce87f5874e0eac58447e587520eac57c433b902a0944432410795160cec4da40aba1ca1fd200fc0ab020e19bc00f81070a9a37142e6c4e30b991f4681b905b1fc6415c00690548b9b2ce4664896e8b6b42ac81f8ff921420034849449b9b8a0ac62f685b4826b342c82c410785620834103801f020e0bf47e3410790fe126c158801f0fa2081c0ff826501be0d941069209020e44ec0518135074a08f4a2b8f751d6e366c7b5826d0b9904d688784e310ad041e107820d026a041c7e292091d0a037c1b281f50fca0e9411e82330a4614a491a83650fca416c2f688c928ae233c7c985831f3923261b287e520b6515c5f447e58fca23242758b36919f13bc5a248c9927e261c2a885ab12f91f9648e893f130e18ec2a8897d0b561f9243fc7c90935215e42b891c8937126c17e801f056208347118fc5040e) (ReplayFast.packedGroup 6 0x37140314287820e083c103801f10c2503406f83651b8a1f24031d40700c604bc79d881a820f037c1b2801f01a6191c0148dc506364fc431a862f05fe2264920896722aa3ec4a038063050e44ec12481070a9a15249be945d084e14744ce4107803e034c01480df0c8e37141b28321063649044b3862f22aa501c9f888990c6a3ec4031828705fe049409590f91022041a143c6352862152429785312866036c4fa80730499018e1ea8fb90a261be43ce402980520bf489081ff003e4b6c64540298052034c06f83651b8a17b4031866f10d1018e00f832b21f24d7c08a8027002a1fdc06680bf01be37141b2802907e22b2c158944b243e0f6c143833d00c60e14223433da4521772158d40706ca0ac2195c0df1b8a034c195866f280e0d9401482b0865700a400f86470656512c255867504220cf445e831d0bba10f48b9899c867b007c014832b09560844a2580df06ca045409782870bda416c82e8d7514690a1e49f8987101216bc143421184220ce69198520850f0a1c7758831127e261c404863d06d50cae01485ed01be3714153c36510d10a1e418893f10120eac3684243850e029c0238a3a8053007c06f87c90052210c17e8f812242388c87c92db241231ec062822b029e169c1f58513263e0d6a0a7c0d915c647c2014c0df0f92007c0a7801f00520c7409792db06364a3443080df06ca1f24323824307320fac37c851305461da4132424381be00a496d801f06360a9c06987c9063a4a340978dc5280e090c1b285350c8e0cac11987d086572e7470342a7845e0a0e2d3925d1451090e1b28fb90df2144c25840298f92007c06f8029029f43e4065c0cd019637142f9810680530c040a387c901be00a4190820f04860fac0d686f90a26053c11e8282848700a419087c90fd608cc121402980360c040a382ff0c661f2400f80df025e0c5c014838f07d63d4437c85131e861b8c141865d06b500a600f812f00520bfc3e480df03ce1fac15f8dc51b5249747a29407133a0a9c8ae8def192a1be428982ef266a0ce2153c1e70fd60afc7a2899d0746007c67380d30f92497417f831700360a9c56584290a890a9e09780df1b8a497408a824d1452018c561914b09c620b2141c36527da0d9483d9059280e24fc2db89cb145509966e28a6c8487037c6e294070602051c1b2881a81a7007c06982fd25b602ca09ac0d92221034e00f80d31261041e03b8087010a0d9446a94071c21034e08380d3040e10e2069c107048604d400f8d3d01be0a0c069910f22aa138c317831d022a0d940178265131d04d61dd85d081a7007c06f836501a6090c083802f04ca0a0c09a8dc51a7a4dbc4328b5f054e0e8c1c8838f076e4cd41958b690aa21efc3c4856b0ade160c84790251be2171c13789be86570d944dc42a7803e037c08382431b8a34f4141802f04ca41241b2886516be2a5c59c87d523520a9c1d688c920450a9e54e8a4513323e8458a41359a7a00b41f58d7b0b4e0c6c11981470a2204d2141c01f0486037c6e28d3d280e443c8aa84e30c5e192418e4243820e090c96d85551aae43a2121c0df003e041c15389671f72034c6e2940706ca0a0c1d1838f072a0cac121863916be2da42a885af1e69090e097831d032e0bc40b38b5f152e18ec12185af281626ea195c02d0b4e079c2cf831b1e3608cc0a38134854f4554702862f26a10a0e017826501be37141b28e330ba238147dc940716be2c7c286908920520eac1cd4243952e0a9c8f58782820f034c06f801f020e090c1df833d07462a041db828309360cac51a83dd0b7216bc5b34283930e24fc14185af10110cae1958b5c867b034c083801f067a090c1fe843d0956149c217852102e60fa4299442f887a12ac293899d085d0ff606f8365077e0ff45ae832b20b90ff6719802f00c61d1406f836509ca28d41fe83ab2116408c2d785b911a62d82272c0df09370d9482e433d803e38cc08383bf0486037c4c3893f1062154431d865109d6128c6c4833d21fd10be574831c87bb28d41fe8c7d0c350e6e5988ab915090cae6978b5880c7081c0314283927e18ec72a89868487041c069801f0ac2090c1db83eb0cd6380c217424381a6041c6f7801f01be37141b287c91f72501c121838f1c662c7c2868b7116be16e485542438b4e079c18d822f09e6145481f90ad215617f45b84107805e037c1b283dd071e0e6c7a884e504862064083820710ae126a083c3dd071e0e6c7a884e50486037c00f821107d220641cc8365020e2d7459f8b0b09221eac2198047210e21446fa410781be0d941ee839b071e3d4401784e50486007c069821107d22064719826510ca37141cc802d0656041c42b81f50f564c74317831d028e045443f8a4105060eb43ed9141113a16ac589489da5c22d2a43fc9511e122db42d58a5e8f57109c3d585330a41215e42b831a8657037c6e28e3304220d94845909f216219ec3df878910fe4c74317831b03ea0caa43fc427049242940fa84431619206600f80df1c6620c4275881890af18bc1248427263920664c386511c6620c4251893f128246cc19ec1152835090e27283dd07360e3c7a8801f1c66037c1088399005e034c40c824325b6081c4cd424386ca09944328857146a19c484690a715c2149c3918ac10486059c19e8a7290af215c43f8d0716b921fe2dc85af161e)) (q (ReplayFast.packedGroup 6 0x3a8c11f82071622041c6a5406381be00a400e832f003e0bf40318dc50cf617b40c080b5063204ac5188fdb1f663cc40a88d4b2722090403a8e0b20a64af43ee861480c700741978029016a037c6e285ed003e19ec17e8c7700c6352c9c88241047e08e4705905300fe3f6c8098a310092075c08c8f3100ea088495e861480c7037c014801d065e007c17e8dc515e619ec2f680b500c643040348cf701a601fc75182071622041e97b814d1e61034e262824280d3106c86f40639b8a19ec2f6841321bd00a600e832f00c64e441208239005237140ce9391009204bc03a925d0b4e1bbc8cc86f90a26117c4658aef1632208c59a402981be00741978063047e08e46e2802900fe501c1b28af327220c7c1808d65286e496c0a28d8d13f23a34786814b1f3500a606f801d065e00a40318241047e08e46e28af32722012418a8075018a030c06392bd24ba46042d380d31136480c2a68a8f16be2c744fb80690b721d3a034c3a900d1034e2d38dc50b02034ca038263222e041a069c3471dea0982034cffd1c3a1d3a031c01d065e037c03180d302de081c108935f00fe0c7c1b28fb90c5e18cc6e294071aae0a6403483948533006c04e845312ad08460b780d300c6191c09790f707a905be031801d065e037c323836726be08446e2835b06ca3ee4a03836903fe0834703940d26be0a640b781490641041e59d810686d3191c18f917b1c0d0d6e0318dc5003a0cbc1088a2509c60d9c069802900420d6c56f421180c6037c00e832f04223714a0383651f72144c37c836886cf034c031801d065e037c097812b2332144c37c8dc506ce0d947dc94072156348c206909286cf018c6e2801d065e04bc09580d30a26466406087ad15bd08466e2801d065e079e37c802116bd034e00e832f00c621041c24063803a0cbc6e28af30052034c108820700c6291c440831f0c5e18cc1cc81e720c2428a031c0d30422081c446801d062a48246e2832f01be191c20c87f90982445c1b38365280e4954151824700c62cec7088b6e80c70b0c3fc911704fa497c59d806286cf034c3fc8211040e223420c84c1003a0c5406f86470546091c169826704fe4cfa031c41909c6173c3a7813f145a018c48d81c70c0d084601480d31b8a007419780df15e60eec108835b06ca501c1b383950733202c2a4435b803a037c17e807f06ce07fc118825d1e9e0e6212ec0d9026a113a108c01d065e191c18c8315026204a426284c30f5a0e3c0f982111e5a3fdc151891307dd07ce1c780df0c8e210c1ad82a31e5a0fbc0f9825d2186091a1ddc01d065e3714579802901a61fe41dd81ad06560fba1ddc0d3003a0cbc6e28af30ff233d420c8647062a04c426082a3048e420433a43b78452091a1cdc8d1029a1ff21cacb3b0edd034e1ca801d065e371428980df003a0cbc53780d306ca0da427f8b388733221c2d14395803a0cbc1ca807f041a29bc2898aa8872b0074121832f070b0dac537436d82a2346a1b3c64709921eb4316863506ce279a1b5c51308310cae2408548863b3714177c13f14d900a600e832f0052145405a84ed19ed00a600e832f0052090411f823905de0c7494988410fee1fac0268068863b4e440ce804900ea145c6e2925d0a7d0bbe06f801d065e00a411f831d05de0cac18f851510990cae18e82ef009201d41b58d2885df3ee41b28b1f0a2e034c7cb90ab12460cac177431d8c8e0bf403f804900ea030c49b836b19f604bc1ea8b1f0a2e1f346e2831c86d73f14929851510ba4b444af845505c9041e7088106867b20f43c58ca2865716f42dd8b5c86430c842748a7715aa09447368f6b02963b92190cd270dee3e6a014c01d065e145401442ef8b72228a014c01d065e00a419580df05de007419780290642084478a432b8656387c3ec86e906790da68508d23083a42aa19ecfb909da1eb41c781471fee327a177c01d065e1454014801d065e0bbc1958e1f0dd20d6c1c78f8f0f5a0cf21adc8431fee431219ec4ed129628ca195c41914dd0bbe17e8843003a037c9298f151a9a01fc9ba81311e5a4b4426183bd08aa3fdc11481f304ba091c177885d0a4100a600e832f01be0cac1b28fb91b8a2d7ca038b710b7200a2195c01d065e0bf41958319040e145c58f8b1125ee327a195c01d065e2c7c28b836d0c8e33ec03f8243101a29ba190c3651b8a0844a038d59063e13b49048fb6863b13dc3f290ba86374c8c30543179b8a501a17fc04d0de201d2158c42904910a1e6e289c51b8a2dbc54b8abf1f4229b200fc5ed1b8a0d9400f42439d0a3c02108cdc511c5041e1b487ae81a72474418811d09f9018e4888a450d56289a014c517163e42aa00fd4070c290076323801f0052007417e91211132245a00ec647005249040838207003e083400e8243033a00a40318107041a0074069866f0cb2083c00f8d3d0c8e37140ff81f5022a049418b8287047a18444088211224610ac2718d3e850f084421691231bc610c2108d24f223e42e200ec0df003e034c6e280630cde501c083820f040e21841b2801d063a4d7c87c83eb0fd608cc40d401d8052034c031801f020e0c5ca18820d03fe00742a484ad0a5e14c44fa80db203a34b2031c0d3003e041c107820710c2503410680df050e018c8aa8b99048618b431583d50422224487c83a1033214742a4406386ca) (ReplayFast.packedGroup 6 0x4ea2010c0132012008400982fd003a0cbc06f8119014617ac2f4826724fe01fc01481150812385c3e28dc51a19028e06f82fd02320084009801d0b4e028c1f686110a9a08ec28280288147004c00e80a3014b08ec30840a381be00741978dc50042004c17e81190b4e0fb49b7807f022a00a409880a31a1a015e2e98464805301fc17e88431e5e274c0928fc513ea04a2010c01305fa210c32380290042081c17085d5052e01fc9c8804f048e166415585930e8242a2010c0df05fa004c01485eb04ce17a46e2801d00420cbc93f826100fe4a3c0178e39087e385c70f82ef13ee2c72014c0130c8e226400982fd1086037c08c85a70dde0294014805705ca14bc069405781ae3bd4092402981be0bf408c85a7003a008419780290a261be402b412581aa098442a40a581be0bf408c80a50dde004c2d382fd10860b946e8848101a727d430840a581be007419782fd0232169c0108b1f0a2e00a402bc319047e327a014c2fd00fe3cbc742825d07dd007e0e887ee802700741978dc516e2037c00e832f1b8a004ca038365003e083c01485ed0cf6315409585d901a500a6009801f003a0cbc06f8c950255004e6e2801d065e007c17e81af0026086402b818b005219ec5b48b6f167227142ac863d26264bbc9a24029803e083c390884300fe04947888f5103160bf406f80290232050202bc01f002608640d78dc5041e007419780570cf62da45b78b3915e621c40dd89c5014a093c876930f042506ee2d98dc5167218f43da4057803e083c10c82fd1bde228464a92851915004e421801f041e015c0dd80df1b8a00741978b6f00262da42ac801f041e19ec03f82fd16723cbc31e883f268a084412780a480af06bc00e832f1b8a25bc0e38b6f14da007c107807f022a015c579867b16d216cc2ac865311522714052824f0b961e843d3879f0d6a1e4439b87b30b1e16341ba82b90646100c0af41bb878e1afa009c01f041e01fc17e8843003a037c64a80130232084202bc01f041e01fc17e80df1bde228464a8057225604641e093750486130c8a385a7018e01d40f941af81be00746e2832f157d050621484230506091a00fc01d065e37145b8801f01be371400e832f0cf605041b294070bda063440a85ab216105066e2801d065e2dc406f801d065e007c0d780a5049e09a46e2867b061233045b78b6911c22d7c46e8abf14da1564859906b0ca61e843cf87870e2e1e443d986f3043e16342c786030c0a01141c3846b03ae0b240fc86d5265a1e0417d8140814b081c03f82fd01be099c1a680c505a61bac1478193014906be6e28b71031a18ec6e28cc116de2da44e28abf267223d2069ca97157e29b48a286710e5e1c8c30f40cb80fe08340ff82fd1086037c41d8ef102ea4af449b80a7035d01a6113826680434bdc49b81bb0691007e00f80df003a0cbc010820700d207a4065865f0c72371406941e981be00741978dc500d2501c4b78a97157e37a4536414f83d24642034c02101be210c3ae8021040e0bf413f801d00fe210c06f8dc5003e0cbc0a78ff7026201a475283eb0ac20e847048435049e063444b8b6e829f00747c782fd01be3714197801f04c638240a785cd0532169c11c8430853350dc92e88010a8d053e6e2814e84ff158c3bf42638042081c03f8115003a3e3c17e80df1b8a0cbc3238263046a16742ca82a32152128402782970bb6480c54f8b39126e146c0a786a70a89053e288814e84c700741978dc50b9a007c1f6801d0042081c42182fd00fe098c12c80df065e3e3c14c827f00e6036c6e8854a84ff007c010820705fa01fc42182630c8e091c13f8674853337140a7cb1f029d098e1a688551f8a0b7c094414fa8ae0bbc75e402181be0074197812b003a008418982310632007c06f884316224bdc0b7814f0b4e0fac6c5883a82df49fc133412b9b8a271454b8b71157e29b49ff871a825301c4123402181be371400e832f0042063431d80d3a80e034a010c01d065e063400f81290052138c010402981be0bf40598119005201cc09585a7029e339c2a5412b908601fc4a182fd07d60fb4330854b1ba20c0a014c0df048e00a43b6412981be0bf408c801d00fe04544218dc5065e007c1088129026205bc095862d06a22d7c1a4863b02ce090c2d382630a0a25bc5a68cc7157d098e1a88347049e08446e28719163a098c31d8dc5048e0b0c4e2896f011a4faa095c0df003e0bf408c801d00fe0844518832f0c8e04ac28284c50cea177414c82470dba109c22f85a7029e3d1214ccdc500520bbc75b8f0d1e060f9c763421193b2274c7e28071048e2b9401483468257037c17e8119003e04ac10885a70487053c7a28ce705c9084600f821101be0bf408c812b108601fc094813102de18b4518824304c710942634243848e00a40aac15502ba054c659415599aa055475b4211803a037c17e81190256210c03f8129026205bc3168719065e191c108814f286e497492a8ce70eaa28a429b85b48423409c51881191b8a169c9018b1d0422091c21288cb0e9e3792108c029214237dc222909c82df3cb4810412b80fe0bf44ec8d7f13a63f140388432823308ac898826681a7034c53641078ea6036a069d1450e2a33b454b406987723fda031c4f51e2500a695e9250803f007419780df005202d46e285ed003e19ec17e806300fe))) (q (q (ReplayFast.packedGroup 6 0x16567f7800102223fa41cb80bf0b2633bc07b8fe11ebe0a8414d8ff31fba366422088130e4e3ed47308dc303c643ba2c9cf5f0b1f15140ab8e608afb061479e454580d6030c2c741119fd611b406181110ec61d8434a87510d3e15f47f080f501ee36f47af84450e4e15122c7d181191115f62018feb053e3f8c2be8dbd0f4a3f946a28de719dd15f60798cef1ebe055c64491bb1cc1158e0078fe48223100c7f580dd092e11146de80f502223f82000cfeb1fde11b420180011b7a03cc07a8fe1022233bc02d8feb08da03743af8d8519124bdc79e4207880604447f5400180023d7a088cc7f1fe1000603c8feb1fde11b420180c50ac6044402d800119de03dc7f0857d1fd2081c134827104da3ed493f8fdc8afb016c6778073222d158e2018feb01ba031c3af8497089211147f28fe91e9e445c7f6842502ba33ba201cfeb018e0fe42b18fed081e100c7f292251fcd15be02e8ed28ad7157c7f445639fd6031c2b18ff108223d3c7f245639fd63f9c2028ff08ac33cf497b8ed28abf061428e8f3c8aab32240ab91c31cc115162a28c888a971c9c730454782ae15168c08e608a7f2f1433a451f802627c219fc72d0e0e46a417a88df049e0cfc0b38ace8a2f195c2894083959e020c973810304161f2a12cc2590be10b2631f87d50ce246a4164450d85ea2bea272c63f0ce21c8c9ae81f510be48b4161824f28a50b2638882c8897f18f433843958e2e450a1adc3950af50cce6e2894484cf194c536406580ca350a0c3c18701fa01ec030847705424622113c4c5283d07b6095854483d707b40f580130a1907ae199835b002612fc03b8231043a07ac50889d5139a27ec4e886530c7a46549da41eba1ce07ac41f8633060a42620f5c22703d6099a199c1ed097e0ccc00984e5051614365088a190b56282a27fc4eb13f507b625f82350ffe08e427f8611057e472c11681ed08590e1631d838489ff13fc25f82350472142430891cb086113fe19984e4897f08d425f80132582284400984fd0b5e282a27ec01313c113a627489dd0b56276a274c5b90b66280a25fc013143228442d989e086270c4c504439b897e0f6a199c0130cb60ccc1adcdc509d102961cd835b014913de00c895c89d30cc4272c0131435132e6e285c288eb11d4265840d080a336a265cfa9083a3362261cdc50f32170a260c817169d12e67538081169d12c62fd8498895b3714534449b8ab6195c624425184a24e0c3964485838e20a2094c4d31925005600a812888eb23ec670420f841e25ea232caf5069d115680184d51dad114e23a842a889f219c0ce4243924a090c0e48aa6888f24a40e48ce3155510fe68c84cc887b004c199443983c6004c10d443383ee490a217c63f191910ae074829d1155106e20685c087fb0fec3c243f181e245bc8eb82690882011a0aac1551f6d01966b3806486570cac4f342f7802e0bda1f6d3dd09950fa67248cdb029a3aea1f3c1ad07e50f766ff8e72879312148ff43bf8056005c10d433b867623521dec94d1f5e3ecc2ff8f7e840717642af82030af90eee936927908b90e963c785ca874315649a2439984de405a1cad03903fd0e1631e863f13e10dd666e846086d318ec1d24367a8ae150a1adc00b0fe609c473541ad8cfa06b2197c11b11f10cb633e8ca4864326b40e488f8863f04b41e484cc862b0eac4f14313942e16ac50743078946194445843038ee212e2055c0ab1692299c5774027804e00c2180c4a51a39015602a821a85ff1c2438e82c885df028497382ef03310bee8c1837c85df040ca0f42df8876117a16cc10107a10b26396928728910aee1a4830507a104268dd8109032d087e252821e8573425c2c58ffa856f0b0c3ff42ab8e72472214cc0550413486c0994027804e0822146c4a70f9d0a2e70a8666850f004c1834113994a044a141c47d0a3d09fe146828a84e7004c90841b3855a06ca131c3ff0d050976077874884870dbc82840e18342038210fd34d1fbe041a10cd26f0331084e9b5884884230eb41d48ad2841f243404689ec841b36dc6ef80a8840f03946e341ff8c620aec26641f395ae123c58041f190120f8c4c341e9811a268a0f3c4f5283106ee06b843e835f17f4139418b8c4234020b8d047065a20720b7c3e315e5050617f824682631ddc270412ba3ca33c2094c0bf00e904963f2878c823318ec8cd40df94962c62069d3a11e5102f605e8e3d19a2053475940cb829632d2052c7f31ca1028e4fa87fe803b074400e402194b216c452b401d838e23c2009c0df003a0084009832f062d004e0098e2d1b8a037c010801d065e2a5c5368f73050d01fe0e88cb880d3218c4954021804238b4009402185fa210c009802100d2083c48040698026008432380b3003a0cbc0c694271d11008601080df00d20bf415b80d904ba11fc242816f05ca3cba034c01d0026029400e832f01be004c407802105fa210c03f8f2f00d2091c16c826703e219648104069a1ce01a203fc83f04ba04947b74029a75e3e7c20988528043004c32388990042004c06f82fd016600a42f582670a9249fc130868b0e4200bc73140298026008405980df05fa046442185a700524dbc1f6943101b605c42a440298026037c17e81190b4e008471c801d065e1fc46e280290632032c0d681e6805338e42d39203108601fc4a185a10c5a) (ReplayFast.packedGroup 6 0x21e2e986750ba6118431393a9004e174c8ea8d62804f174c0138087153e0b8404f82970522026c400860e813f021c2e9867512ce3534013809f0502118204fc2e10c520d642e98293068e026c753860c810f009c2e9851d0876021c33a862905c237441a4834d1d52026c0d24087804e10ec04383051ba20b543ff4027832a498c8b185210956401c04f8026834b174c1498297156e096c79141958026022a0c7d2091e7d061e0c783cd08c607fa0c2c945218d060e0df8adc82ff011c227416ba722113a0a1c04f0206064c0994111805e006c10d4105940e0c4a07fc0e904aa00e48bb40fd9a023ce47d04017a5ee070400b40f38c96099a03dc07b0001038680590df0b16432203ed00d0b0e432a03dcf7d15490186a038f828083031415a8e6e804b1ef40d386fa802f441429140118202012402040058e7e487a000cf5f0002001467780171da6054c0a58fed1cc2075407980491fce3f947f5838707f6004c07780251e7a03fc0088dbd08920382008c0171da6052c730800519de012400081531fda03cc7f28feb03aa3f9c1c383fb002603bc0128f3d01fe01ec23581a300ba004403e806101fa463203ec0171da6052c730800519de012400081531fda03cc7f28feb03aa3f9c1c383fb002603bc0128f3d01fe01ec7f8805d182608f47da804527661cec3a1867700fa076c0ee865109b643fa008cff100021104053826901fa08f499380111f6a3f741d683af03b224b207ecff11fc2091430083f105023e1a008c23d264e3ed47ee80450ad20764008406180f63fc47f082450c020fc424c829f05361d847f18fdd0d7a078c1409213226500960818133027206040c984af1b7a11241d84017a5ee001467792091cc205647f681c10002051c00b8075084e3f9c0308feb08d603bc7f883f9005a009401580f31fca3cf473080fd030606847f7853b007a36f408291971fc5041603d8351221a21dc7f08fdd055e09f47668ef104bd03ce214804d1e8608f493840dd802604da020c0130271001603581571cc248246444001800a000201ec44926f2200a002c59900823d7c00280c301e636f401e818503123cf4730817f009222d201ec03d1fca3fac0798dbd008200147af81a510061a7435d80dd02860d0476986cf1e79037607b8fe1008200147af86330c5e030c60a8fe307020dc45098ed3027e243a020c0410b3201e60798198808316640c0803d1fca00147af81a50c6618bc2018feb01ba030c60a80f701e63f846de80410892200c0b586a10d461a9436987030ece353c7f984c11fc60dc414f81d3059e122c509856f0e8d00f60028f5f034a100c7f580dd0b2633bc07b80f3009a3f846de8079030e3fb440584291fce01842358207022204147308195007a05ac047869d06861e047f182a1169e3fca088cf5f0b2633bc02680f31b7a061c7f68207085203dc00284030556050c0888ed285573f847af8fe307022482103c005018606040c281891e7a398492d84c5115906960d281a31fc6050c76941879ebe0014319862f018630540a98a131da505ae00286330c5e18d40628c1504d209b41a28fdc822300147af814b1cc204160098105044d00160888cef000a3fb4832815b1cc2030c8c04111800a3fb400084031fd603740798dbd1ebe14f40888fe5089205ac2af8fe908d20aac3d2416b81e636f47f581111fca11240028fed1ebe14f407b8fe10806037440186a50ece0e5c24f41118222379c7f3411181e636f403c8f5f01ee3f840028fed00023fac06e8111088a3fa428e8f3d030a06840c3816b01f603fc8df8ed2830f11ac030853d0d861b0435d87670d5a1b3446282c503a504467f58f5f01e636f40028fed0186229c3b0869f0e4e398426b91811da500160008feb01ba04447f382071b7a166407b8fe11ebe00147f2844900823fc430083fd0ec21d4434f8436800b16647af80f71fc2081c6de8feb02223f9c00080dd009a10a40028441088a3fa41c8851d07ae3cf426281a11cc2061c2b08ff2800b081c6de81111fce00047af8feb08d6100c06e885d0a6a125c3b086bd0ea21a7c21b88830e4e00147f48e610a3a157c8e18f3d1b5a05aa21bc0dd0122220c2b54207800203cc103434386a20dc40d3838110d9081e7af855519dd044610381111b79081e06380011fe2202c7f284031fd6037422482071fc203dc677834308da3fcc21b926d1fd221e42fc910a88db11bc25844379fca3fac22480010806037460a92550a323fa42348497071714d442e43439ebe1d8434f85450a95081e0008feb011230540638ff108060b0c3008207084e03e2103d23313ce2bc42cb8610800300047f58fef0a763d7a000cfef00023f9c0888dbd1ebe01e40308feb0806081c12e858f19de03dc1cb8fe0840f151c7f5846d0b1e33bc07b8fe1053e0a6c7f18fdd040e1d843a8869f06863fa41c58445086d0d0e7f580dd018a15844098fb503c649fc6d48269068615f404a4561888211247f283911b31151e7f985611fc23d7c07b8cef018613742a38ed28ac301e40308feb08da100c06e82a11b621d7c3c08d85036215821cbc6011fe1044607a80f3049500067f58fef08da00040888fe9072e16546de80f301ea33bc7f082a1040e3fcc3b18d990d2a115c2b145959fde3fac23685950d4a1d9c1038fe101ee16667af858f19dd)) (q (ReplayFast.packedGroup 6 0x2e3c2a4803d0a3a11a45c640f78082090411a81a116fe2dec07b86250c46190432286470c4e065c0cc8fc1036a03d45bb8153172214442a481d30b420f2415a810683a7190491a8b8b0b0e20520d0c041047608d41fc81a117c22f8c0e981b517960d1c0758bf2868f075c32092570d22462c1108beb06f210f20e9cbb3032e053497b8bca834305440ab81a1032e4bdc5d841a1808205740a880e7030208ec1fc86410c8a191c0da8bdb179a144492b85350d261a5c34f86d30342040c0c9822717362f544018bd88343039c0c08641179206840e982d986de10f20dac6450c8e4bdc16c40f78c8a19cc3238bf9172a15e40ab8bdd0a7e4bdc1a34041808203dc5c28be70c8a19cc323856302ae06d41c9834782020f4207bcc4f0c4a188c11b823d0002300c07b8c470b0e1694321864116d213d46268561031e10a45e98c45027e15a452b40f78c82191421390f5189901063208c4f0ae615f407b8237000237145b48347008115ce2be85730c4a188c11b8807195d15f65f38673170a158c0ab918107250d1e2c38585188e120c62840418c4a188c78589f501b601041a345638ac62f4a2bcc15104822e522b0c6410c8a19cc32381370ac115ce312862301b201022b7c6410c8a191c1998bb0868f18a432082b3055e0ad41a3856ba80e19ec62b4563970a05445f3456186660e4a2afcc6f172a084450691fd0826317a2aac41d18b513f65bf8b8b0b162e5a242c65707822bd424d85730cd908467dc8211243d0c9627187d6842313f42aa8a991f72084457089c115e2334c4c98aed058e28fc24289330abe0c9453c4485858e12122afc21115c2334c0598fb915fa13e408a87e915a5084610889930c7e1f8451f42118bb63ee4776821115e218fc2aa8a9915924cf456b42078aa6081a108c5db15923ee41088507147e13e4569421195da154c7dc8eed147e084432a855f0746131c2508d148abf2bc47dc81d514fa2b9a108cad304220b122aac55515e23ee49ef833127a217b451f91511a6915564e48fb881c3136c5004055a72250f40ce404b80960154005406980d20382280c37f06fa1404785447591fe04744f142b989a6386203ec2b90c9d01a603e85850b064002030c06900c10ae651e82b886b308e410d41a581a60cf423a841d080a069464d434f8bae505a178c2f1069d000e0018358804b000c01243f180060fc22a5c003225d06ce00181b284c7000c131427b800609ea12ec00304b9151e0018a8c8a8b000c6d5453d800619fa296c003265914ae00188368a43000c358451980061aa226ec00322dd01e62a48ea700f1136e88189de899f04d4152431592ea0ea418a44b783ee4db44d9436983ee0da2258cdc1164112be08f84b6892f09b41388fbc8917122c13782711849122e5ff826d180111b61bf91de87a30f4409b431991b60c649ac446387f2331222dc03b0e5110de8ef8266872f04fc2564251940228741cb41af835e0942219c115085d106622d8199033a040c11340039b8a000a201c11f1641000e47086410cea004c00143fd97822ee42ff8bc687d3371409243d78c7e457a03cc5d30c1d01d603c807481a7034c1f443b1887a3e341d7cdc500d10e968de829680c30d94030439b80622bd47124397861628021c9cbbb0ce90e066e289c486e337144e14267a20a099c31b42ff99da0bfc38a42138426290a1acc05f109d0d163d692790831086610c828e8687004c50c42eb87e60fd401782ea868325940918b2e835b06b41f7432980ea0134266416380262802077cf191a6205447d240bd816a04540098105023e0d0408d8dc506b202f40b18b690ca203ba0e2c43d202103be46c80131dfa0fe43e28b4927462a4c534813f01dd058e1a08b690b56004c77e81c5167a13bc0b141c5868202d4252868482c73eec9978b0281df13bc179935d266635bc9dd86b30e2a14b4295816322861f4c1944021804216dc09f85ac804304fc01040bd8026041408f8341023604540ac814b02ae371405a834316d20d641a28f3f16d202d49588423085232ec6ee8cb7202203bc23585830b0e10f46618cab06de08d48739451017a32b4654860128c207145a443458992133c8828cbd1df608e41a2435992c6256a1a1c3431b710d1665e8ed9084a161c78e43438a0a04345aa8cbc86833714596433b8b6e2da2189c77d252d007600e898d11d5032e069841d0822032c64c4195832a20d41368f6d1ee2137475842db9d72335c0a68e4285ab016413942cf8c7619c408c87110c390b1608f84ba853737144c241d9853607648dc421b8ab6086a155d24d08650a1e3b887ba8503009c81e427d87260e6a133c10b028d097e2ad8e0c835306a4367425b9b8a285a10bc59d050d080e1018216817f02fc16d421b8cae426c2bd420781724d2c2218f8a83134fa40fb82c704f218fc385831103124c520f7c1ef125e25520f7c5af0b6625620f1cb9518ca100462f403d81ca00f20eec979023e268a0edc98911a204fc51041918cc606420eac6571b29069e28592dc834b052c65b41959b4a367426e8d708147503c2bc409f8ab20e942c6409b9b8a0cea043c02b2271009e04380270ba64cfc045851d0cea18a41a640278ba6021c013851d0cea191c04540278ba6021c21d80851b26009c29880a2804f009c04385d31b2622ec21d81ef0fe9) (ReplayFast.packedGroup 6 0x9ac61741b58012439c075803d011e39d40048673052207846208c0d185e06d41fc8a0d0abe4b3463c930d18d506d601e80090ce603ac14881e1036a023a0f0c6430c8237146b541b5807a310460681f90bda31e207fc0eb007a0932075c23103c2002401e86290c825144641883f06f637142b5408f811e08c45c2408f80122e546e286410c8600f45c18b8f0c022d6c323867316fa45341b0400980122e5401e80ff011e00242c0867318de07a463c859b18ca28340da8c4f046203aa0f4c6250c46177c14a859e81ff023c00481e901fe166c6378c79052b0a546068231189d0a562ff82a10c8619140fc83f90826317c1ea886f0882357c5d741f98072190432385ff04b60a84321864521c616240fb869b16b62c943b3864d278a36c207fc03d03d239d4114808f00121604321864718de31941ce8a0d036a11ac2ef83a3289a3b6c60680390b121a4434987430dae1f8c635887d226230bc0de80ff258a07ea0f4c009172906d6506842d042103ae14b8c0d10fa00e42c48c6b23ce4762047c009007a3102004c08f007a00241188c30811f023c01e8009170630ec20e85811802321c2618698811f00f40048b831876107410880eb0b02190432286730bf6310c2cd8c37085a10c423584e3036a08c476d8c01190e00e4348869324d61d0c34f86d718721ec443e838d174a0a5c89881a103f607e4049808f0b6e363c0f441b5807a30c4004c581036a00242fe860118e2166c630840d042210b401e8e75066600e492b926b0d2631a434f847f10fa2eac4098441140900260da8581055e0fe416c82a1052a08c4265803d1cea16043c9879b0e861a6c036925700120ccc60787b10b36301a14ac2d9054216040da82af07f2312c14a8c510f261e6c2cd87430d36311c64280090f610b662c081b5055e0fe432082290c8e096c01e8e750c860c6c19982d9049a0a543cb879b0dfe1a6c1668c851a8a09a401b804a85b30fe401e8e750c82132c3cb86ff05b20b42199cc090462312a18dc0390b12438c34c81f70b7d0abe3218645042209bc206841d18c2316c8cc859b07aa21bc02c8c7108822eac1578c08836b190c3228b8f0c0206d4108826f080a2e245c583d510de46642cd844116e601645cb8b7d055f0a846af41b5971e18042c082af1b8a2e441fc8b8f0c0200f432186410ce6191c2e18b5b0f261d0c5c2823116fa06d41b08423052e2e2c43e87e317190abe320864500c50a562c0822f87f2132a0f1c5ab0675074e2b48be0836b2df42b48b88834300f42458ba5173e09ac5d141258c8219142884107807a091a07bc8731185026e2c38b68810b2efc2c38bb68083055c5fc403d807a190432280f70136084409280850082120c91282af1711026e020803d010a24e400d8f40810b041c09280f7007a190c31286230c82169405a82e1010a2e2c630823d036a026a042c03d024a03dc1088405010a2e3a083c0f7020d049607b81a0808303dc0208107846e08d45c2404183a600f432186410ce604941208041063602d4627404183a6010401e82110c86190408380b510e60b845b485bb1361041e08381259b8a074c07b803d0c8219cc5b48125077613f20e9c6250c4616840e9839c824b03dc01e86430c82191409241d38ce600f407b86430c82191411b822f172e2e545be8dc503a634ec092c3d5024a2e220e9cdc501ee00f488b8b8d0c861904437938717122e042b485c716ad03de07b803d0ce6445c0f181d31a75078e3218645007a0f5414a40f7807a0844320864503c6319420580f683c7191401e82110c82107c206851318c5010601e82110c86189431186450c8e09a40208111047a1f1c117895707e6078a157c4150a262e4214ac03d0422190432286f90a26317420b8c7283c7078c14a93bd17150a561ff840d171101061578041010b09046254041855e0104042803d04220a545c782b598c2103463742af80820214134803d042206d442d8295807a0844320864510de0daa0dac03d0ce6011c0da911703a721bc22e41b58482311c120803d042210146274085807a084432186450ce62eac0428ba707aa34ec2308ba90722101c1ed804d16e5021601e821108222eba020c041011209a401e82110c8619143398085036a026c69d83d503a609bc2aa8b8884df105c2088b8e83a7190c322803d0ce602241348041010a06d404d8d3b07aa08443208241188a1054208851318d9026e10886430c8a19cc6308411083a316404d8b8a836b0214044803d0422190c32086450ce631bc6328d3b07aa317c20780f78a2631ca042c03d042203dc2068401010a317a07bc0f703432e54083c241189d03de044803d0422190c322867307fe101462d8b8f01370f5417b89d7020d0216157803d0c8a275c1304041811200f410886430c8a19cc02083d505ee34ec042809b081a275c07b8107809a0dd207bcb8104de2df2020c089007a0844339804101ee34ec04283ff013503de01e86430c8219141f4409b981a09bc6174085980e09bc6154041980a09bc614403d808200f403b8c4e808300f404286730c523f2c03b8641047630bc14a809a807b190432286470082090401e813706662ecc5ba815102ba15bc5e185110382152201ec04104820fe432086450c8e06040d08b7b01ee4bdc5bb815310f62e4408181930a22089c5b985351712)))) (q (q (q (ReplayFast.packedGroup 6 0x2eb2010cc73006631d43208c63073a160c40a400d8066002401e8673006a18341ce803707f210a4092853500c6016401085fd001a010c5f64021807a190c3208bd1186e00842c18b68801b0164004804117a62f5c5ec8239001a2f3a020c6410c8602f4010804116d2160c62c4063806600f463c8bdd188231bc6328bf900ba068c1508db101e211ac3b3852080bf017c0b240598066002401e8c4318e22f7c6288bfb18ce03c423581a3047236cc611404380122fcc5f78be708d60e1c2c1823f03a609d2020c05d0bfa0a8400486450c8e03b40d1826318c22efc23783f1118d00de019839d007a19cc30686430c82191410880b518f22f746208c6f18ca0a84237805d0bfe03c41fd8c5f07aa11045fc81a310ea14f201ac0090c821914213851280670024019823f006e0024020803d0ce6184c2148427006600d46e286430c4a188c32086450c8e211c05e8c41181a010c0ee81e927ae09c422e8047175d010e01b8009008200f43398613006a190c32080330c4a10a43118427108e02f411c8c2118ca317c1c380431b8a31bc60686450c8e25141fc829119024f5c04a844318d5010601a8059008205645fc405998e6010601a8041006600f432186250c461904339861300b2169405e405984720022020c035006e371400484250082018c01e86730c26190432284b300b22cd460086011811018e01e86730c26371461a8c5b0c023b2a02cc6430c8219142598569164d010601e86730c26190c3208c3d00c6302a01ac0371b8a00cc004803d0c8619043398041047200d461e8c0b18e60164212861300c731b462e86010ad22d6a02ccc1d18e61894311864118c6169404d40358c8a1904288804100b2191c3228035026d017e25786b2806b00d42a44059801200cc11c80371b8a189431186410ce614fc5e184270852211c0428b688083190432290f4806f08446e28033001200f432186410c8a19cc323823f272205ac14b8945011e06145da8bb904e208e401b853f02822b5201bc673007a0a5c32186410a7e2ed45dc8bbd001615a413889b4806b00cc004803d098211b2019c6410c8a00cc2888e4f189900ce00486430c8a312c0198211189e10442028c451c96311a019cc4f007a30c4625800f0a6a002432186410c0215342138429188e311400680010466300c2b48dc516b50026004800f807a3a5a004c00900b2003c01980350c02010201ac15717e500ce0048059001e1914323809100662fcc5e09309020205445ec40338c8a19cc323860117f214fc984810102a22f72004c03d0012092c320864704b600f402c8e750142003c00486430c8a00cc14e91df06de0dfc16884ad06a21bfc17986952356495c0368007006e00ec72e902f0ca61c1c389832702a22f845d98bed1f8204dc18c82ef117d00ce01e8e751836477c5f1803d06de0dfc764803300da1a6434d87030ece0b4442287c30176308c60f849d07163a9a019c6430c8a191c0198037007600d401c8bb7182e2e845fe8139026e050c18c8acf240901660758b75012601645c4800f00122dfc14e805f171e03c405086450c8e04dc0c080ff1726018c5cb846f020a110c2248b8d16e614740f28b7901f604046538d7880c7024c3228641020e018c5c8410781422e3c0048b7f00be003c14e809301d62dd43228647026e03fc5c98181170a00f432186410ce6091c28883190a6a09a466f809716f61c0425c8b86820b2e14049800f00122dfc14e8b8f01e2028424c87650e060b441b791de81ff09745bd40eb81d6024e0078093171d02560eb805f0c8619043228647012a27946e28e7a812b047c08b854a80b32e3c0078059012718045ca4059801e024402c80ff16e604140048b7f053a2e3c07880a10c86191416686fd0e0a1a7c3b3809503fa024c2208445240a3c8c5c64093807a19cc07f80a1171e003c078809116e60164082800916fe0a7416686fd0d3e1c143b380950526223c0498d4f08d244a45cb8b8d0b024f5a04ac6410c8e096c3218645233e26844e18441012a367c24f41058c8609a41368439170103fe5ca80ff171e21f45c684690122003c0048b7f053a03c405086430c8a180444782cd08821bfc45f919d071e2e2c2c387e281ff0244321864704d20efc5c7800f0c8a191c9848b75172a1804075cdc51d950286004803d048e0fe43218645014203ac5c48b8f0f8e0e3c5c58405172903ae0508b8f08222e52050c0a101d6316c1378c6e81d702841fc82b50c861914004803d202a4662050cdcd01230024083408f8c8a191c09b400f807a30ec5c18009182239d400786930d3e1a4402d803d011e2ee40a68bd1232e30cc154827b038230fa047c03d0c8619143238fc1026e06040478ba5006a200c0488c350882463a047c6450c8e00f40f2810117ca05445e8400f807a190c3228647001e30d404792571a8a01b46008ba5006e2ee461883191f8204dc050918e811f00f40078c350c86191433983f9080e0f5461b886f1a750026004803d011e30ec19980eb04d6439c61640eb807a00240478c6f01fe08c4339914d03c1023e047800901d606d487381a103d2041432186410c8a191c05e8bb5009e04e45f0810102a22f32082c03d1b8a19043218647020a07dc5ad86010bf6310c15f822d005600f432186410c8a191c05e81e5177107a601e8c41181a) (ReplayFast.packedGroup 6 0xabe20f8210855713cc10842a787c60842151c5b9042100664b38018854300a49be426f8b0e09ba0fec49103f909b6187881484d709b41508dcb04d63762150c49707310a6e0099034852f097c2f680b5816a435a14ad43d099904a614b8129052a4582094c58302510a5e15c916109aa434214ac45509aa1614867429187520842140c345042100be1409006803300bc00c88591c3d0a26a1e84cd0a1d05ae17a82f302d5032e065816a84db3ef46d7826d1f910a1e0848afd0535024e0498a0084ff07dc7a392a907461c3455b86f501120adc13c418b8caa062a13ec1fd03ee082213dc48d042109d625a903480c3371403042739b8a2b420eecdc503b909be6e2841a84cf3714197416f9b8a05ba055cdc50155098e6e2847a84bf371433d425d9b8a1792115cdc50b81089e6e285c4843f371446e42199b8a29c210bcdc5148908266e2899883fb37144f541f99b8a25aa0f7cdc5163907a66e28a9683cb37145a641d39b8a2ce20d0cdc5131105c66e28a9282d7371451041519b8a2a120a1cdc512dd04266e2897881df371448540df9b8a2dba060cdc5018241e45af40d98b5e0842065cdc505e648645af40bda876036a048c43f0129023e96e8211197e01b40b580ca80ab0e9c108402999a602443e2809100520364063821e80534b7c198808f16be084416e837f0212004c0088029274e264404b9009020608642a68b71047e089c2dc828907522c72014d00904224b7c198808f16be004400982dd06fe0d449a68ee1017a0ea402a8ae3013628dc06d82bd005209fc0ce40bd94fe291417f89ea805300442ae80130a9a089c08a92df0662023c5af821101220b741bf810906a200a454b819902ce27f414485b904b500a62528211256203bc0a18527222e05c43578029072e05442ff8d2a81234b7c198943500260b7404881d306fe086404b8549037e4d34297875901b502462a492df047208fc80482dd06fe04241988011192201cca2e80130a9a0fe421385a70cb206846e28b5f16d219ec04881e3017a0e5c06f8e1a81230244684814b1e6106860d0945a83c3139c1084191838e046c0c8411d823a4cdc275915a806f358401b41db80563d32033d1450ce24d74397872300cd06be181870e8197152428383f9035e1fe400980cb245d06be1fc91bf005a06ba065cfc1067a034c065841d0822335a0d2c1a5042104e680a824704fa04e20e9c0a12841073e0f78210836b1fe4108401b8a16084400d81afa45e1fe2051c5d90ab6097c9bd80a3090a488c67941a383ee0aaa004c00905a906860049030830f00241ec41858012099a0b2c00919410536004832a828300247ff4139801209ca097c0091d1104960048216822f0024151410780121fb2082c00927c103fe00489ee81ef002492040ed80121b1a075c0091d7d02ee004933081430024376409b801219d204ac0090c6d009e67c8026812727f454440878caa325a030ca1b05ea2a5a02bc00919f5013e00984f6804f4b5c28283c3256202540278057004e02ec8b582e300c1013e04a809b120e0f0c95884a519d2013c71384351b8a2d7c4e2801327aa0282027c3c32562026c483809519d2013c49e80130411013e96b84e30ff60f0c958809519d24b5c282809b120e021c0098133009e0b7c0498071048e08ac2f99131002e03dc5af80eb01da3ab47ae8f530bfa0e5a07bc821064103b61b0856901de17f47748f7702a2340a075c1bd1389024e67492d70a0a025404d890707864ac408a934f15fe0b7c00980eb087a0ebc1d88f851eaa15a46e2809281d70b9c78582d71dc205ec6a940bb827a0c0204ac00921ee371496b8505081202cc1e192b1025e026c483811516e22a5c50d8b5f138a02545b7409b80120f0c95884a5002602ec004809b030e196496b801307864ac408a8505002e12949a78057002202cc7e68fb101d6066422f816702e610ec785850106a237140ed89fd143503ae2f68dc5087a0a9a04dc00925ae14141e1865900264ac404d80eb0aca01c421640eb87864b5c2828659069e002400992b1009e050c2b28301157645aa05dc1430a4e116433a40619b8a10f403040a1942a28244e788968137129493682e50902406a04ac5530e5a1c3437a82f503ee06bc3dc409380123bf450489b516b62cf455882c71c8e07444ad8df319f62a2a048ce911cce3a5472d87df1d45023e2788210810b002449d827280db002420c867480c7407c108405d894618f414393e680b316cc108404386e60e54398404183ee0b3a01ec3a90f8a084201bce69067d00d6247821080670eac108402189c648aa008c00921ed003e0098a0a801b03c40e785428013190432290f5006600f4339860d001a00cc00486430c4a188c3208645001e00846398011189a2f0c11c85a1017900860048035047e008201ac0330012109c1ce86430c8219143398c4f017a00441c940218012109c21483f9006600d40108c78806b00cc0048427073a10a401e86430c82191405e8239002203dc1fe8bb523f62ef2010c00918ca317c60682390fbe3082007c6410c8a144c01980090c86189431186410069003601980090c8618943118641001a0084007803598e602d42d08239189900860068bf50066003463a803d187a31cc2fe83f917b601741508009034600842128c5d18da11bc2a3844907e2)) (q (ReplayFast.packedGroup 6 0x46498d80f10aae095a01ec143070207bc046806d006215c41a8818d0c76068401e81e50ce202b4365824f24e6059c19b801303d20bc413a406d870206340fb829a8063006c04b801303421294036803101be40d40b58079022a13341d183c7031a078c56d4031834201b4252808f022a13341dc83a3016a004c81a832b08524d7c01380ab0a9e063404b816b063e037c053817700622b6c0fa82dd076d023e04b808e817f0cbc0a140b580da02d400990350c7e0684013820680db004c036863f206901b60d084a5012e004c33890350e2208540364097812e02fa05ac0b5017f004c10b40b5812e06840098d551116063406f85531dfa02d481a81f7061605ac38687070f121a042198eee816b0b8c1c040ab81560b8c1c080b5111602aa05ac01b0026063405a8097206a07dc9ae80ca816b004c00d8216815702ac00d81e48157004c00d80f3016a02ac27190350c7e030407283d71192025c0a140ab8bda097c0558815017e079c10884ef140108461088814817f437405f825d04230684252832b098e0e8c1e381a3031902ae055851509da4372079c1a1004e145410c40b5802640d412f85ed01be20540d080b50a520b9493680290ab2068429482e5086a17243d093cd25ee18fc079816b0f520c7426c8f20816b004c81a863f04be17b400d81a103ca35cc27782111c5e07bc04180b4843320540d08027051a0ed41f982a7052d085e81a821183ca050c647826481cb03940f7420783de09cc0f280e509de4eea09ec4a50279062606a9158824740d40c4838081c7048c07141a18536068413241fd862e07a4164829a80cf18fc03341e383ee0e020a6c097029904f609e80a683bb059c21a852683a70a9c02c8210837f059c29493cc837706ec16883031a2106ee1938d1683730c6416c8d0e814f149c92285228053004c81a80290c7e1f6c17680a70285068627c81d283070c2410b827d0c3105c631d92b50fb505be14890bc82d3327474d82af1d3d054664e8e9f05a23a4a09ec103059606ec09e414d8c7e3efc33881a11512086497c817082832d44a1e40c181822052087c0550d1d02fe05f8a008183037c12f83a0817b00a405e80b2817f07f412d40bd802640d40c680bd03ee02740f780df1b2e074c01e82ce817b00a41c0409d8052030204bc0b3005305e40cc810f005205a404e8097029a14bc05f8531017902fe087802902d202740a68097037e050405f8d6c829b4b4c29184ab07350506087802902d2334c0089009031a18ec2979245192206fc06f9203073e036c49b82bd0c5e35cc0f785a903c6097c103410f813605e402b81ef03ca043c293852308fa0a941a58125850a0662087ccd3031a128425292ab03a502d62ed8815004e0eec0b780b481eb27a41a540e59ae612440f240e383c2362205fc4ab0a4d029e9b3826480db05ac186401b802601b481a806d00362bf4132408f802640d403cc16b136d01be07280e31ced01b60d38cbf27be0cc4009801b00da19a43158051026e41fc5a8907902060a82036c9c9034e004c03680290136023c2ee406d834e32fc9ef83310026006c09b80519d0e014473f92791d020c0c7414051859a3a0a00dc01b002601bc425401b8a9204540cb8029033a01bc0dc801300360df41bf85010662090407a854d0902144c216806d2669006e08a8029033a0d4400d8079022a065c028835f0305014602391692362029c15e8051048d006e08a801b002600a403781dd032e059c83c80c1031a40d40fb811f224a054203cc19700364bdc0dc8029269a067478583791472404406080468037004c014819d06624b740d38b51011e4e440539335003501be2a4806f022a049465f8967031a1534271812f032e4d340ce82e30a361334174837f017e01e499a406f822a1f1465f806f021e06749c8942d032d01be2a481c100dd02de05b8fa91f5e0b4466d40b7816e0b7c1818ce0816f336416a8faa80df04543e2806f099a18b431a814d016e034c0a082db05b20c6466c414182ae052c65a8319196d02de3e2811500de133431a862d029a18c465f8013047e4e440ce82630af602dc0c6814b05463c5c79583191e3d02de2bd818d05463ebc7d183191f5501be08a8cbf0f8a004c918814128ba4e440378f41033a098c05b925d077902de0a580b71b0235f41818d82828304543e2923101a60cf416a83032761049665f810f8026041681a811b0285029674f8e790bfe3a8a04acef902963e2203bc1251352156c32b83cd07820f4c1e38c9526e2025464a8657213601dc57a844d045200c4085810f0ab604149ef8e3b093608e411a814107de24e41b180a50667007448283bd1b1a23da0a0c33304d623c447488e71ece23aa092c9a90ab6195c04a814107820f4c03b8af50cae0f1c84d93970249050632b83c107a601dc9488edd006213140a0810f032d05062ad8657028109ae3fe82d104d50cfe69282d1212905f60be80ec8677248c1518446866721ac168882a850f04241338286865f14340f4430b9e4e05ac185432b822a4ada193c2df20e90c86289851722a90c6e1fc83b284570fe4115422787f2089a108c42104210c661fd8210860710141084301892a0842177c48904210b7e203821085b3104c10842d5883a0842168c40d04210b36208821085730ffc10842b7882e084215ac4930421) (ReplayFast.packedGroup 6 0x27b428480f10a9a2802078c4ef1cad02be00680e1143203bc057802705161b644f68a0b1402124431d84ef110902be00680e101e2195c6ca80ae81e303c40ea800c81e3006c15580e11432280415a8367061e1df49748a0a81df006c4ea40e18036275406f8a010396259c505883301c2003427781cb0c7617e42c0920f142a45246eb93bb0a520c0417281b31c8903865088967141640240708027054e0364072c3e71f5503860068a1101be280427789671416083c1068da71b46142406c40df801a141c2a640af803628040e484ef01c20d9c5f891568137294400989fb05e6212c4db406da232003202fc01b0cf2017a00dc00d0662003405792dd09c61f5c036809b128e01b4009809b00362c8409b80af0236072471f40cb82a23a7c64e9279056e3a3a05ec8390dc225a42c591e112c102d617a82f3144502b6019813a813702b496f809b16a24df2056c38305ba003405a817500da4bdc71d809b002605fc80880ad2612092205ac37d238a0e0a04dc00d06fa0e0c15980b5034e015c8d8800d016a0df40d380570332227c04d84590a4902be00980bd015e27b205ec0cb001a02f40098a15016a069c96e84e312f61a1c6c484bf139a243408a87230166065c71b89d08197032c0098cd31415032e009806d13f6003496e84e32341030618a898a815f003403692dd015e224c1a18013002225ec009868d1416004c50a8277001a004c9ef8a10817f072408e89cc817b004c03689fa816b003403692dd015f006c28740ad802601b44ff40ab88062802052c895045d02763c9879b23161a6c8fc80af1ab901b6006833100d901de006896700ed01fe5b58157014901b600692dd00da14249c8807e80db4b7c036408d9c76003203fc00d00fe4b742848e3b00cd01b604e808d001a01b496e8509040a32fc4e48983135625dc64788f6811b003404e92dd0a1201fc9ef9279098a01b41028cbf0bf202ac1e6808d20d201440dd9459012902ae00692dd00da14241028cbf0156269c4b98981191e23ca055c2a3015626ba04ec00d27be4b7403f84c500da14241028cbf139202741e68051015a02d450084db041e37aa05ac11b12a60ad483a805912c902b650c811b12d9027600689c925ba142410293df00fe13141d1806d197e014404e80ad0236280427480aa815b073c4a980ab856a41d204ec09d039e256448c82131211027608d8a18812f00ac1df8248811b023413d8035135502364bf8971132a323c476407f801a0cc41c1800d0cd218b496e850905ce0a5400686690c5a133400682d70cd218bc03f87e706624f7c03692dd0a12081433e84f704920a64100927f122a040c1a6813c80ff003419892de80f33f547ec83191fad01b60068331001a32fc03c805705f6003403691550c5a133496e8509028238ec06b83f500c501e6006806d22aa18b4266812d24b201e41be8383036e4bb40cc4079801a32fc17d92df016501b60068331001a4b742848e3b16a2207c033d27900c30184018c1bb006241b2030c1bb1a1d017e0098447026e38fa020c2d5062500f608f805e806f3d9c54a403185aa41a2014c4ef09d62c82011d10f001b06840068023002600c42b8800d12ce00a481a8381028618fc0464029807a05cc014800d12ce40d40188037008204540a6404183424ac40ce8539001a068452984a8806f153401e8041033a0684262800d006e1294a19803d02ee0d6a020d2f7005200c40238193038900f601481a1094a00c49e68527240651540cc937d008e21743e2843d00c500de0d0800d006e40ec08a81f5085e40d201bc1a1001a00dc958857524a500de0d084a5286606840938201001900a6014809d007a00dc143403d92ce003201bc029007a00dc12d863f013a02340fc40378d1200340d08041006e07d4672881511ea037a020c1a1004e0184006403d807a0102030c05904d901061ef825a807b1ccc04e87bf0c7e394c0774037858e00340d086f504f202241a74029870207a481a806704c9003601b818d0c7600340208207008207940068143031a0684056863b094a00a495884c7022a36440df8cc68053068401e8381005200340a1804103ca063431d803703de1294056871f05861f043ad86c90baa0e8c03080890c220e946d4829280c349cc0ee8450807b09a4036800d006201041d781e50286063401b81ef043e02b431d87c122921b243ad803d1182094c2438078808301043e281a0801b02f40d08041001a079400990350a0a02b40f4832b0e5a1c1c3898d0104c9003605680bd03d206840c6803703de087c31d92e90e5e1df4030835706aa01fc1bb84ef252e00349978487094a0a6c9ea84dc80ff07440564061815a01fc0c64041808200c418b801300c240d2047d11705c901860478061015a00dc0c681ef05220b3c272806c811f07a4020c013206a06340478029006e060c1488040811f00a41c0406180c200a405e8013012e0424133808e812f025c056408f806e06341b8820905460a440b84061802640d405580be806f01840099035006e00a405f40618026037c0188037031a15c40a190350702041413f808e806f0a6c05e8309031a07a4030803724320e02056c0310ae102ae01881fc812f004c0a1818d0c760232047c18d024635ca046c1c70ce21cdc36593bf0322096a03cc63b0f7e1e249bb80ad1962))) (q (q (ReplayFast.packedGroup 6 0x2e0068075000639dc64e80071d260014332809508463a3c93386910d3246b48c58799013a002c7328231019615a472c400b800639dc64e92670d261a7c0038e9324da3a64009821d0b0a091c7508ccf022209a493280a1001502760038e93000639dc009822b045e15a42fc85fd1cb202747508e650906333c3a58165022209647384075801a006c0018e77193a03a402d80071d2600142c0865707d6011c2118e8f24ce1a4434c918b0f3208ac11785690bfa396475082310b2239940c2829d0e9638841128e7106463a2c3458e9d03624cac74c8d9900224a02023d20d0019001e0018e7707c2011c0038150808f000c73b8005047208fc0378e651cb20a742c3891f0dce1e6c11585691d1e10a40238e9a808b003403a806f0a163a6c0228e93008f135c2698e2103823a72022c00d00ea01bc36c80050472399411f8e5903ae3a7c9368dfb1d323a3c2b48389008a034c36f873d0dae0c6c0fd8441119a09a402340d3801a01d403786d9000a08e4732823f1cb2075c74f8003201e3a84667848319fe38841108e8b0582112c90e406f800a08e4732823f1cb2075c0018e77053a3a7c9c8800b00de09c48938ea10172397c68f858126463a4a05cc03f04e21b7c8d586d70dfe07ec15186e480eb003400d80031cee327402d80e900ea142c74f8151056e3a3c93c838f101648942c089391d3a04d47508e8b0bfa06ca03ac00d02d248340f64003801a006c00282351cca08ec72c80e50d22462c05c81d7048232740698149028e07048cb819f00563a747458003055201d423991f90cca025421b8e990b024a0a069c0050482034a072c0b9000a090464e823b1cb200e474f8d5d08b6054406ece8f244a035c0a480d2817300141208c9d01ce3922003c00d003610c428480951d3e10b47498c9d058603a40038e65048e0a74229858708563a7423b847103823a8474c8e210d160e4474588bf0646115c1128d0508c5001e74f8e93000e03a400282311cb200e46ae8691235a032c04e8581045e49ac2fe8e991d420e4405c8e71226200446cc40b98172095204ec0050462027472c40cb800a08c472c8e9f0456160404ec1eb21ce3efc0ec8e70812b259c04a8e770ace3a7c64e80cb1d260544003822b0b02160c04e400781d200143c9879b23161a6c6ae80070072347c72c82311cc9032e0068c9d12ce001404a8e7701d23a7c33280cb056e445c7478e9924f2426c64a859b046244c47508e591ce217f48d240cb92ce025473b85671d3e32742118e8f24ce1a643cc822b044e16042fe809d8bda3a8203ac0751d3502560068e9f000a025432b809d0196090464e82b721363a3a065c2350009027604a8005001a195c11a823b192a1dec45080e108460fac3db40958ace3a7c00280950196327411a823b1cca396401c81d701ba03848858ea10b0a027411540e180363bca06ec005046a399411d8e5903ae00e413482d303f61b6c3cd822b04de16147498ccd1d41032e1208004812b001412080ca8113003411f835880eb05740ad8e48809705e415d4005800a34440728f88800b003400980e101e63be404a8e8300ea01cc2148509084e41d406e906328b627fc834818101f6040c7a580891bd6001407a8101046600042c380fd0ace028402541019e96060483a8fcf048a15a407e85810b0641dc15f92cf25a503f611587950d7a06a207ac38720ea08f411b8fcf000215a402285870a5a1e4c11540898112003400980f3012a3a0c07080750a12231a03ac00d002603cc04a8e830092038407a850728b604dc081807481eb038407980951d06143c2629063287a031c06190750a660ae4047906881e7003400d801301c203c47418f8901e6516433780ab03a22a8c08f89d481e70034070850928b103c6006810128b614248c080c3287903867c4907302a605640708ef881cb01ac0ab901901c348247414099856a2c6a041d231011d00d600d8179225a062409280f4803f006c0068aaf003e259c59f808301b22d14906801309c62d1c52a8a0105e600d409f877912a63c9c54480fd013100d659080330069020e006801f12ce2cfc041829111ca2c02041c0830026280400f8a5512ce2cfc10980999a2626ba041c01f12ce2cfc59080330026039201acb21140202ac0f0813a803f004c00f83a301062cfc5a582a3115e2d1a00fc01b1696020c59f82a3155e2804459801f135e07dc44482c70ada1cbc3d981cd277e0dcc87581c3055a0bbc01a85450a321cac34f80e1133e1c9c04c40e18aa2154c2f3401f81062cfc00f8c8116960a8c0f9816f1601020e00d8b4b003e020c5578a010c7e1efc338874d0d121c4407083a3079a07cc15581d3168a325403b90eb135d038645b81ff11de28041888251022a080c0594083803e28045a58b2101c203941d192750106175c4d7937b168a016400d8b4b155e18fc3da85e1168d03965908a010c7e1f6c8a081e1274903865908a01167e00cc162401f9402254c00f80e30135007e00d8953003e2aba057d2792225007e00d802728ae0aac08d801f015e1c3c35b877302bd02be9b38a54803f0aac00f82b5015d007e08d8543003e1cd4362877d053e06ac38493671da21cb41ae87250d7a05b2057cc8f14d5009e07080ef038e28640578a11004e016415380e4804f038450c80ef001a0a2c505863b004e) (ReplayFast.packedGroup 6 0xee40108a2500363fda010c00b0002032c25284c70746008408e810901e6041495b8115013a01c405a8103061a1c343c48d392012016c01b8a6a80430004065800b256e482404a80cb094a0234263401f8002032c00580950a6e0004065811d0212129495b93cd05ca0454760801b144a027405a88270619006e02792b68003006c005853500022174252801f103e0a2200fc01b00be000400585350042070442e81b5098a007a010c01302ca48ba00fc4a5099a020c40f81a48003129400d800b003e023c0108001016e06d40e484c502323cfc0d240018036007c04780210026017c948800b0a6a516402e9391002a018400085a70fd60094048828924ba053c08c90090392065408140218b02004c00d805f00160254011805d27220114030800100ca169c0108025809a207c06280c7030e1ffc2f94023804a02da00fc01b00be004c00f816507e5007e00d800b012a01a4266801f016e00940a080231a66055c74940238a76008c0ab8d36804b009429d833f215d009684890a505a2348200fc00b012a516402e881f00c20314063844b0be6007c03e8a6315223d9c0124065a08201947e94069801614d404a9209098a00b402e8289008a4e4403080c5018e112c2f9801f00fa0084820807900cb3fec6fc8c5314c1007e082814100d2458409f82b514d5006e005853501ca18b406984c9015e4824140805d00c250f406280c710ba112c2fa80648017002c06f81268017037c0b180df012a0c24005801b01be4f3495b8167022a022a00dc0cb003d002e0058a89143a18fc04a801f14aa047407980cb167e04ac00d8b45021a011402e80610aa204fc0c5807309a23c12046c15509de011402e8061084a01ca045c537012502260e8803c80ab01540f0819a80f700cc2a881e1060d01d631f919480e73fe485090ab1fa240fc84985871cbe18040524071820a04240d1809c80030224000406781460002031c1110001018611c800080bf0374000405d84820002028c2350001011611f8000806308c4000402d885a06d2001c0030047008c18182d51935008e65182df1d29008601082cd05724242010d08706064212003c26b0379001600980cb00b900060118001000a051c90481c1019603a40468013000e4b4c41781351c7d001e0028147005602340a480d5045a035c01683f70bee01ea000c001011a259c002801328b205240a3809701aa0b842f74001800a051c085802d0056052406b80d5232e482497b800100ea034c11685f507ee0d2403d81051cf900060028023002603c497b800728b2465c0a4814701d2109c03880730192035406b812d005600b403a862b01a608b42fa8245077e49fc1e2846501a24ae40a18503017a0002003c00500464bdc00980f1032e00140119459000e0234011800528b2032c009838501d2051c015814901ae0354213822d0bea01ec3e08b2f105e22e4010400788522aea002c0050c5601d2002c01300ce00c401180cb03ea138c0028115085e36244fd4005802601144b3800700ce082c011803101960144090808d0bda00140bf9010800b008c065801300be04dc808823d000a3b9c1ee814b1bb5014602280670aea0142018c08d00c60184018804500ce082c4b382eb07ea03841254031837600140dc80310299018603180c707ea0182031c023000e143c022896727220d3c0314067808a02340458099100a15fc1248067104902660458045000e259c2eb80628117011404680230026032c56c808b00ea18ac2bd83cb0852093412492ed13fe06740ef408b808a02340118805056215fa033c22d018a207a02ec4b11401014692c8074808b014402e8045000e007c0e893b914ba03647c64063803e0264002405180ba011400380230026032c0318a01141627344fd8f67027e014405f89d11dfe14a448685ab0eae022c50c40638046032c0318dc114a1018e01180cb000e011409f84f91642074475a405d811a008c009805d01962cbc53184f914210176022808d000e298c9e1801e808b01bc0468013027e008c01280ef008a154402e80a10196129415381291ded008659080130156004c50080210045014625187750a81001e0a880130046001c031813701d2212c028406382a6019c0a8802301d2054c03180e9129d054e01180e92722001c009844e82a3008c00380e90641019e011800701d20c84033414da0be207c6874129a22e0ce2032c09500c902766ad80ee80cb019408281292009009e013809c803712041fb9217094e131a00cc01b0675003600c800c8287006c19940a3814600320a0c01b03e104f600d84ce8277086c006401d8036007209ac01b048504b600d8b2a824f006c1a941258036249a091c01b12450476145800c8237006c223411980362472088ccf30019042600d893e820b006c4c3410380362412080c01b106103f66ca800c81f7006ca2b40f58db20032079d20f001903a6285800c81cb44fc00640dd8cca0032069c6570019032e284800c8143006c551409d803623f204ac01b06c901d68aa800c80df006c517405b80362af2022c01b1565009600d8ab48017006c55740078a0e0032001ce9f001a01140038e93000601bc212842707da00a474d4003800e3a4c64e8003056e0372001c01b193a016c0038e93000639dc03a800b19e2119c24181351d42392474585fd0049)) (q (ReplayFast.packedGroup 6 0xe00e80d30006002c00480e509c6005400f812f004e0bfc006401d803a003c010401d8016003c5a9801d14c500060008340805300040bf402780020402012c0010141008e00089a480430004597401f8002294200cc001166500560008b28801b0004543400380060044019801480070004001800b0136007c49a861700a9000e000801f0032000c4a4801b0016026c0f08903026e048c01e8e4d056e0032001c0010012003c00c801f12aa011c2a487ff004201744818002803f000404d80e30015006600480010032026c0198001001e026c005882f0975000e09b800280330004023801f0ffe152402e8137004200b417b80188043202c88b8d48803f000428780468037002c00080a109f201ba00ac2c50015003e005800f05e6005400d80d900f600042a88009096e007a00ec11f03c20bcc056401b8002006c271854d0051006e007800b003a000400480150016003c17980110036450c38a87091486007e80489a4803700040978100802b000400780170016005400d8b29003b047c32982f3094604fc89b86b30e2a1ddc0b0815f2286021c26f84e101ce0f9429586951aba00e401d81af205d006e00084eb165100561558001002e2ca4005800f0ca60bcc251813f054e44dc098400f800229446e0800a801b074425e86b90ed60102005c0010012259c00782ab0036026c00a800d003a002c23a401d80024b0c04d40158002006c09b80150012003c3ff857700ba445c42580028037002407b8001001e0aac0048967003604bc28f800b13c9006e0008009012a02744b3800f001a0f5400a8f91031e05fc1b68f02802b4024004400f802e0004077800900da280400789fb139a005405f8f67121a04bc4e84019a37e069200bc96700110046000809a8017128c0f0810e8013004c005807500020024425800b023e29440508d01150e0bcc8a183510021002e000800b0012212c04e81152745005600084fe801728644e68009002e000442580ef027e04549d189d1012a0be478680430c023c1a004c0090026002a008c0010095003600080c08017000406789fa8013000457e8a5109d648aa003c4b1000300840798013003e004406b81ad0022035c06a80210002001c0289442800f005400880d70042034c07e84a5081200b4502901b05c9000600087ff000236fc01080f312ce005400880c3003e034c07e84a5015200b405b800d00120074058800680030054005801f0042034c07e80f3005a02dc1d1811b0036334c0918019024a0004127906b0bbe01fa000c0150042004401680c3003e000400d8ce91d56215414780310fd5006e00a802101e6034c07e8011016e00b406180d5003e12949c98035003a001c05d8260802b0044061800b004203cc2528328802300840798011002a008401284a50016133406980010026007c19683cf01da00ac57a814902fa044a008c027094a002c01284cd0042034c18780110012008c00f80fd01e602dc091801b003200740fb8fd91fae0b7c6754027894a002c01284cd0042034c187800100220f3c07280f30026007c1968023244a033406380e115ea207c08b8138804b008407984a50016133404184a500161334011801f0042034c07980fd00020094040939111ae014c03380b703b600640a2833c804b129400584cd004203cc0138cd30049009e01a802f004e00840799131027500d6252800b099a008406980850aea018a017c4a500161334013801f0042034c07980fd027601dc02881bd00c2007405b4027894a002c266802101e6009637487d9028a069401080d3094a0134075802100c21faa011c023004a259c005801f0042034c0798013094a133437487d9004e00bc30885e90bd606b406d80f9009a018423c402f804203cc30480510106169a013c021004600940798967094a002c26686e9028a007c00986130c1601742f481ad0349009600f801300020cb401740238016007c2528023002213342e991d52725008e00f802320124dc2011d2b10017007c01080d301ca004c262800b20660124016802101e6004c00f867d222e48bc172401b803e0084069801301fa006a005c001094a0084069800b060a03fc6748013003e19f4053400b803e004c0998049004203cc06980e5098a03f4005802c803f008406980fd003d008606f802100ba00840118045272200941fa801f006a04d43288027054e3f5c700904b04e200741479009024a093c08d85e1013d00d60108023008a4e4401283f5006e00fc7ac8f7b1f5236840308034807f00840118045272200941fa8001066a0c0c6ce8f571ef2375401f82710c0201847b18223053a075c0ec8d5f1a82449c7b684411f4e041c7d640378042008c0229391004a0fd47d58f7f1eb6369c5fb80611ed20a9c53040359eca0a740eb80b9132d009e02c80d90236259c09140258046008425280c7103e0a52011c0cb094a132426383b91b76008c000801f002640cc7614023894a032c09e84c91b76007c00990332799008601082e524da008c065843080470084172926d279a00b414084c525ee0692010c01f0042120401180fb016d008e065812a80430004010817b0a650086000801f094a149c3fa8189054a0bf47098282803f000492980350165006e2f180268017129488b82e50902445c80d4001801614d400080cb003e332c25292b7098e) (q (ReplayFast.packedGroup 3 0x600980070036002c00084fb011100060008013001500060008309001200940e8863f00221e8c16190090ffe00a2003c06b0003000c009800b000203d40038015003e004c5b2800a802b004c005801509f2006200ac6550026002c1798015001238d490c84a32012008a00ac013002e000c00080f500162cfc5b2801480030034009800b004e008400e80012455007600480030016009c015802d168a03a400e402d804214d480489bd03ee0da49ae83ad1522015c589402b802e2d4a013c4e3003a138c02388ce803b000c02381ec801f004c005802109f2298a006c013001d000e0098017001600740018325008d) (ReplayFast.packedGroup 0 0x60004003804701ea0012003c00d001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30417 : (runProg 6 (evenMask 217) (s30417,get4 s30417 0) p30417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30417 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4203,(R Z7613 u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),(R (R Z5402 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6358,Z1822,Z1822⟩,⟨Z2897,(R Z7020 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R Z7767 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,Z5545,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z6716 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3327,(R Z7130 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),Z4945,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R (R Z5737 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2258 12),Z6826,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3548,(R Z7256 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z652,(R Z5216 u91 91),Z652,Z652⟩,⟨(R (R Z1657 u80 80) u128 128),Z5982,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2613,(R Z6912 u104 104),Z2613,Z2613⟩,⟨Z3763,(R Z7443 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4266,(R Z7651 u28 28),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z5429 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1839,(R Z6442 u116 116),Z1839,Z1839⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7048 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z293,(R Z4575 u117 117),(R Z7787 u104 104),Z293⟩,⟨(R u7 Z1139 7),Z5614,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6745,Z2083,Z2083⟩,⟨Z3376,(R Z7166 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z457,Z4979,Z457,Z457⟩,⟨(R Z1340 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6851 u104 104),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3594,Z7277,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),Z5274,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,Z6050,Z1706,Z1706⟩,⟨(R Z2661 u116 116),(R (R Z6941 u80 80) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,(R (R Z7463 u80 80) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4322 u91 91),(R Z7703 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R Z5454 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,(R Z6526 u116 116),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7073 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4691 u63 63) u127 127),(R Z7817 u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5656,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2166,(R Z6762 u116 116),Z2166,Z2166⟩,⟨Z3446,(R (R Z7200 u80 80) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u43 Z512 43),(R Z5017 u117 117),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1485,(R Z5843 u117 117),Z1485,Z1485⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6875 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3641,Z7335,Z3641,Z3641⟩⟩,⟨⟨(R u12 Z759 12),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1746,(R Z6150 u104 104),Z1746,Z1746⟩,⟨(R Z2690 u20 20),Z6965,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3841,(R Z7507 u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4411,(R Z7742 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5500 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6634 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4731 u63 63) u127 127),(R Z7851 u116 116),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),(R (R Z5697 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2213 43),(R (R Z6791 u80 80) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3501,Z7227,Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5048,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1582,(R Z5863 u117 117),Z1582,Z1582⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,(R Z7414 u80 80),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5362 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z6294 u80 80),Z1765,Z1765⟩,⟨Z2826,(R Z6990 u116 116),Z2826,Z2826⟩,⟨Z3879,(R Z7578 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4227,Z7622,(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5406,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1826,(R Z6382 u104 104),Z1826,Z1826⟩,⟨Z2908,(R Z7030 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z247,Z4503,Z7772,Z247⟩,⟨Z1115,(R (R Z5571 u63 63) u127 127),Z1115,Z1115⟩,⟨Z2036,Z6722,Z2036,Z2036⟩,⟨Z3335,(R Z7136 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4949,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5741,Z1288,Z1288⟩,⟨Z2282,(R Z6837 u116 116),Z2282,Z2282⟩,⟨Z3564,Z7261,Z3564,Z3564⟩⟩,⟨⟨Z663,Z5233,Z663,Z663⟩,⟨(R u1 Z1666 1),Z5998,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,Z6920,Z2629,Z2629⟩,⟨Z3780,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4288,Z7656,(R u65 Z30 65)⟩,⟨(R u84 Z947 84),(R Z5433 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1859,Z6462,Z1859,Z1859⟩,⟨(R u121 Z2953 121),(R Z7053 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z297,(R (R Z4586 u63 63) u127 127),Z7791,Z297⟩,⟨(R u7 Z1146 7),(R Z5634 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨Z476,Z4988,Z476,Z476⟩,⟨(R Z1365 u28 28),(R (R Z5778 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6856,Z2401,Z2401⟩,⟨Z3611,(R Z7284 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R Z5294 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,Z6074,Z1724,Z1724⟩,⟨Z2665,Z6946,Z2665,Z2665⟩,⟨Z3818,(R (R Z7469 u80 80) u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4350 u91 91),(R Z7713 u104 104),(R u65 Z63 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5467 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,(R (R Z6549 u28 28) u104 104),Z1937,Z1937⟩,⟨Z3018,(R (R Z7077 u80 80) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4706 u63 63) u127 127),(R (R Z7825 u104 104) u116 116),(R u71 Z324 71)⟩,⟨Z1202,(R (R Z5662 u63 63) u127 127),Z1202,Z1202⟩,⟨(R Z2185 u110 110),Z6771,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3456,Z7208,Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5036,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5850,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6881 u116 116),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3649,(R Z7351 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z771 12),(R Z5317 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1753,Z6170,Z1753,Z1753⟩,⟨(R (R Z2740 u54 54) u61 61),Z6974,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3861,Z7515,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4420 u63 63) u127 127),(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5506 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6654 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7106,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4923,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),(R Z5702 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2245 43),Z6803,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3517,Z7240,Z3517,Z3517⟩⟩,⟨⟨Z620,(R (R (R Z5053 u63 63) u117 117) u127 127),Z620,Z620⟩,⟨(R Z1603 u127 127),(R (R Z5868 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2576,Z6898,Z2576,Z2576⟩,⟨Z3707,(R (R Z7421 u80 80) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z849 65),Z5370,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1792,(R Z6313 u80 80),Z1792,Z1792⟩,⟨Z2857,(R Z6995 u28 28),Z2857,Z2857⟩,⟨(R Z4062 u91 91),(R Z7591 u28 28),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4243,Z7631,(R u1 Z18 1)⟩,⟨(R u84 Z906 84),(R (R Z5411 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1830,Z6406,Z1830,Z1830⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7039,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z269,Z4532,(R Z7777 u104 104),Z269⟩,⟨(R Z1124 u94 94),(R (R Z5580 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6732,Z2044,Z2044⟩,⟨Z3351,(R Z7150 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),(R Z4955 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5745,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6843 u28 28) u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3570,Z7266,Z3570,Z3570⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5246 u63 63) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6014,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6926,Z2651,Z2651⟩,⟨Z3787,(R Z7453 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4308,(R Z7673 u104 104),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),(R Z5443 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6494 u28 28),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2961 121),Z7059,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4664,(R Z7796 u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1161 71),Z5641,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2145,(R Z6754 u28 28),Z2145,Z2145⟩,⟨Z3390,(R Z7190 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z486,Z5000,Z486,Z486⟩,⟨(R u84 Z1438 84),(R Z5784 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u109 Z2431 109),Z6862,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3616,(R Z7292 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z723 7),Z5298,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z6102,Z1734,Z1734⟩,⟨Z2671,Z6953,Z2671,Z2671⟩,⟨Z3825,(R (R Z7482 u80 80) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4364 u91 91),Z7729,(R u65 Z67 65)⟩,⟨Z1032,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6566 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7083,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4712 u117 117),Z7829,(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),Z5670,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2191 43),(R Z6782 u80 80),(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z3471,Z7216,Z3471,Z3471⟩⟩,⟨⟨(R u12 Z551 12),Z5040,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,Z5855,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z6886 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R Z7399 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5339 u63 63) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1757,Z6190,Z1757,Z1757⟩,⟨(R u126 Z2809 126),Z6978,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3866,Z7535,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4430,(R (R Z7754 u28 28) u104 104),(R u84 Z183 84)⟩,⟨Z1088,Z5519,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z6686 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7113 u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4930,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R (R Z5706 u63 63) u127 127),Z1235,Z1235⟩,⟨(R u43 Z2250 43),Z6811,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3527,Z7247,Z3527,Z3527⟩⟩,⟨⟨Z628,Z5197,Z628,Z628⟩,⟨Z1614,(R (R Z5872 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2586 u54 54),(R Z6902 u80 80),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3713,(R Z7431 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z856 65),Z5376,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R (R Z6329 u80 80) u104 104),Z1814,Z1814⟩,⟨(R Z2874 u117 117),Z7002,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4084,(R (R Z7595 u28 28) u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4252 u63 63) u127 127),Z7639,(R u65 Z22 65)⟩,⟨Z910,(R (R Z5416 u63 63) u127 127),Z910,Z910⟩,⟨Z1835,Z6422,Z1835,Z1835⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z288,Z4562,Z7781,Z288⟩,⟨Z1129,(R (R Z5597 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2053,Z6740,Z2053,Z2053⟩,⟨Z3357,(R Z7158 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z446,(R Z4963 u91 91),Z446,Z446⟩,⟨Z1328,Z5750,Z1328,Z1328⟩,⟨(R u109 Z2332 109),(R Z6847 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3579,Z7271,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5266,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,(R (R Z6936 u28 28) u80 80),Z2657,Z2657⟩,⟨Z3799,(R Z7458 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4312 u63 63) u127 127),(R Z7690 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R (R Z5450 u91 91) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1897 u45 45),Z6510,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7069 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4679 u117 117),Z7804,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2160,Z6758,Z2160,Z2160⟩,⟨Z3439,(R Z7194 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z490 u76 76),Z5010,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1464,(R (R Z5788 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2461,(R Z6867 u116 116),Z2461,Z2461⟩,⟨Z3620,(R Z7298 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),Z5304,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,Z6126,Z1740,Z1740⟩,⟨Z2678,Z6959,Z2678,Z2678⟩,⟨Z3832,(R Z7496 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4376,(R Z7737 u28 28),(R u65 Z71 65)⟩,⟨Z1051,(R Z5496 u91 91),Z1051,Z1051⟩,⟨Z1960,Z6602,Z1960,Z1960⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7090 u104 104),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4723,(R Z7842 u116 116),(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),Z5693,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2200 43),(R Z6786 u80 80),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3491,Z7223,Z3491,Z3491⟩⟩,⟨⟨(R u12 Z559 12),Z5044,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1559,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z6890,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R (R Z7406 u80 80) u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z817 1),Z5353,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z6214 u104 104),Z1761,Z1761⟩,⟨(R u126 Z2816 126),Z6985,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R (R Z7559 u104 104) u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4464,(R Z7763 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5531 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z6710 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R Z7126 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4935,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1248 57),Z5715,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6818,Z2254,Z2254⟩,⟨Z3534,(R (R Z7252 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u109 Z635 109),Z5206,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1637,Z5966,Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6906,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3756,(R Z7437 u80 80),Z3756,Z3756⟩⟩,⟨⟨(R Z885 u20 20),Z5380,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,(R (R Z6342 u80 80) u116 116),Z1818,Z1818⟩,⟨Z2878,(R Z7007 u116 116),Z2878,Z2878⟩,⟨(R (R Z4120 u63 63) u127 127),Z7601,(R (R Z4120 u63 63) u127 127),(R (R Z4120 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4207,Z7614,(R u1 Z4 1)⟩,⟨Z897,Z5403,Z897,Z897⟩,⟨Z1823,(R Z6362 u28 28),Z1823,Z1823⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7022 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4486,(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1109,Z5548,Z1109,Z1109⟩,⟨(R u71 Z2022 71),Z6717,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,(R (R Z7132 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z418 65),Z4946,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5738,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2261 12),Z6831,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3550,Z7257,Z3550,Z3550⟩⟩,⟨⟨Z653,(R Z5219 u91 91),Z653,Z653⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5986,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2619,(R Z6915 u116 116),Z2619,Z2619⟩,⟨Z3775,(R (R Z7444 u28 28) u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4274,Z7652,(R u65 Z27 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1846,Z6446,Z1846,Z1846⟩,⟨(R u121 Z2949 121),Z7049,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z294,Z4579,(R Z7788 u104 104),Z294⟩,⟨(R u7 Z1141 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6746 u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3378,(R Z7172 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z459,Z4985,Z459,Z459⟩,⟨Z1358,(R Z5775 u117 117),Z1358,Z1358⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6852,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3596,(R Z7278 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z6054,Z1712,Z1712⟩,⟨(R Z2662 u116 116),(R Z6942 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,(R (R Z7466 u80 80) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4330 u91 91),Z7704,(R u1 Z44 1)⟩,⟨(R u84 Z1017 84),(R (R Z5460 u91 91) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,Z6530,Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7074 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4692 u63 63) u127 127),(R Z7821 u116 116),(R u71 Z320 71)⟩,⟨Z1182,(R Z5659 u117 117),Z1182,Z1182⟩,⟨Z2171,Z6763,Z2171,Z2171⟩,⟨Z3449,Z7203,Z3449,Z3449⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5018,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1487,Z5844,Z1487,Z1487⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6876 u104 104) u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3642,Z7336,Z3642,Z3642⟩⟩,⟨⟨(R u12 Z764 12),Z5310,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1749,Z6154,Z1749,Z1749⟩,⟨(R Z2691 u20 20),Z6971,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3854,Z7508,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4412,(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),(R (R (R Z5502 u63 63) u91 91) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1975 u110 110),Z6638,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7100,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4732 u63 63) u127 127),(R Z7852 u116 116),(R u7 Z337 7)⟩,⟨Z1223,Z5699,Z1223,Z1223⟩,⟨Z2242,Z6794,Z2242,Z2242⟩,⟨Z3503,(R Z7228 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5049,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1600 u91 91),(R Z5864 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7416 u80 80),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z843 65),Z5363,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1773 43),(R Z6298 u80 80),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2838,Z6991,Z2838,Z2838⟩,⟨Z3881,(R Z7588 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4231,(R (R Z7625 u104 104) u116 116),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R (R Z5407 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,Z6386,Z1827,Z1827⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7036 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z265,Z4504,(R Z7774 u116 116),Z265⟩,⟨Z1118,Z5575,Z1118,Z1118⟩,⟨Z2038,Z6724,Z2038,Z2038⟩,⟨Z3337,(R Z7140 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4950,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5742 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2285,(R Z6839 u28 28),Z2285,Z2285⟩,⟨Z3566,Z7262,Z3566,Z3566⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5234 u63 63) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6002,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6922 u28 28),Z2632,Z2632⟩,⟨Z3782,(R (R Z7449 u28 28) u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4292,(R Z7658 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),(R Z5440 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6466,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z7055,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R (R Z4588 u63 63) u127 127),(R Z7792 u116 116),Z298⟩,⟨(R u7 Z1148 7),Z5635,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6751,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩,⟨⟨Z483,Z4989,Z483,Z483⟩,⟨(R u84 Z1431 84),(R Z5779 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u43 Z2406 43),(R Z6858 u104 104),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3613,(R (R Z7285 u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),Z5295,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z6082 u104 104),Z1726,Z1726⟩,⟨Z2667,Z6947,Z2667,Z2667⟩,⟨Z3821,(R (R Z7472 u80 80) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4352 u91 91),(R Z7716 u116 116),(R u65 Z64 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5469 u91 91) u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z6550 u28 28) u104 104),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z7078 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4707 u63 63) u127 127),(R Z7826 u104 104),(R u71 Z325 71)⟩,⟨(R Z1203 u20 20),Z5665,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2186,Z6772,Z2186,Z2186⟩,⟨Z3458,(R Z7210 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u12 Z547 12),Z5037,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5851 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6883 u116 116),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3651,(R (R Z7357 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z774,(R Z5324 u91 91),Z774,Z774⟩,⟨Z1754,(R Z6174 u80 80),Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),Z6975,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3862,Z7518,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z141,Z4422,(R Z7751 u28 28),Z141⟩,⟨Z1077,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z6666 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3120 u128 128),Z7107,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4924,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1227 84),(R Z5703 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6804 u116 116),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3519,Z7241,Z3519,Z3519⟩⟩,⟨⟨(R Z621 u45 45),Z5054,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5869 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2581 u54 54),(R Z6899 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3708,(R Z7425 u80 80),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z851 65),Z5371,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1794,(R Z6314 u80 80),Z1794,Z1794⟩,⟨Z2858,(R (R Z6996 u28 28) u104 104),Z2858,Z2858⟩,⟨(R Z4064 u91 91),(R (R Z7592 u28 28) u104 104),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R Z7632 u116 116),(R u65 Z19 65)⟩,⟨Z907,(R Z5413 u117 117),Z907,Z907⟩,⟨Z1831,(R Z6409 u28 28),Z1831,Z1831⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7040,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z270,(R Z4539 u117 117),Z7778,Z270⟩,⟨(R Z1126 u94 94),Z5584,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,(R Z6733 u80 80),Z2047,Z2047⟩,⟨Z3352,(R Z7153 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z436,(R Z4956 u91 91),Z436,Z436⟩,⟨Z1316,(R (R Z5746 u63 63) u127 127),Z1316,Z1316⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6844 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3572,(R Z7267 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z683,(R (R Z5257 u63 63) u127 127),Z683,Z683⟩,⟨(R u65 Z1694 65),Z6018,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6931,Z2652,Z2652⟩,⟨Z3793,(R Z7454 u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4309 u63 63) u127 127),Z7675,Z35⟩,⟨(R u84 Z999 84),(R Z5447 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6498,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2962 121),Z7061,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4669 u63 63) u127 127),(R Z7798 u104 104),(R u7 Z309 7)⟩,⟨(R u71 Z1163 71),(R (R Z5642 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z6755,Z2151,Z2151⟩,⟨Z3433,(R Z7191 u80 80),Z3433,Z3433⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5001 u63 63) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6864 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3617,(R Z7294 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z725 7),(R Z5299 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z6110 u80 80),Z1735,Z1735⟩,⟨Z2672,(R Z6954 u104 104),Z2672,Z2672⟩,⟨Z3827,(R (R Z7488 u80 80) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4366 u63 63) u91 91) u127 127),(R Z7732 u116 116),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z5490 u91 91) u117 117),Z1044,Z1044⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6593 u116 116),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7084,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4715 u117 117),(R Z7830 u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),(R (R Z5671 u63 63) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2194 43),(R (R Z6783 u28 28) u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3472,(R Z7217 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5041 u63 63) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1554,(R (R Z5856 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7400 u80 80),Z3670,Z3670⟩⟩,⟨⟨Z782,Z5350,Z782,Z782⟩,⟨Z1758,(R Z6194 u28 28),Z1758,Z1758⟩,⟨(R u126 Z2812 126),Z6979,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3868,(R Z7537 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4432,(R (R Z7759 u28 28) u104 104),(R u84 Z186 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5521,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z6694 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3204 126),(R Z7118 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4931,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5707 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6812,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3530,(R Z7248 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u109 Z629 109),Z5202,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5954,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6903,Z2596,Z2596⟩,⟨Z3715,(R (R Z7434 u28 28) u80 80),Z3715,Z3715⟩⟩,⟨⟨Z859,Z5377,Z859,Z859⟩,⟨(R Z1815 u107 107),(R (R Z6330 u80 80) u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7003,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4100,(R Z7596 u28 28),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4256 u91 91),(R Z7641 u116 116),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5417 u63 63) u127 127),Z915,Z915⟩,⟨Z1836,(R Z6430 u104 104),Z1836,Z1836⟩,⟨(R u57 Z2945 57),Z7045,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,Z4563,(R Z7782 u104 104),Z289⟩,⟨(R u7 Z1132 7),Z5598,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,Z6741,Z2054,Z2054⟩,⟨Z3359,(R Z7163 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z452 12),(R Z4964 u91 91),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1336 u94 94),(R (R Z5751 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u109 Z2334 109),Z6848,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3589,(R Z7273 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5267 u63 63) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6034,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,(R Z6937 u80 80),Z2658,Z2658⟩,⟨Z3800,(R (R Z7459 u80 80) u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u91 91),(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R Z5451 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u109 Z1899 109),(R Z6514 u104 104),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7070 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4683,(R Z7808 u104 104),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5650,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u46 46),(R Z6759 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3441,(R (R Z7197 u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨Z491,(R (R Z5011 u63 63) u127 127),Z491,Z491⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5839 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,Z6868,Z2463,Z2463⟩,⟨Z3632,(R Z7300 u80 80),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z748 71),Z5305,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z6130 u28 28),Z1741,Z1741⟩,⟨Z2680,Z6960,Z2680,Z2680⟩,⟨Z3833,Z7503,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4384,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z5497 u91 91),Z1054,Z1054⟩,⟨Z1969,(R Z6610 u104 104),Z1969,Z1969⟩,⟨Z3071,(R Z7093 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4728 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),(R u71 Z333 71)⟩,⟨Z1217,(R Z5694 u117 117),Z1217,Z1217⟩,⟨(R u43 Z2204 43),(R (R Z6788 u80 80) u104 104),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3496,Z7224,Z3496,Z3496⟩⟩,⟨⟨(R u12 Z561 12),Z5045,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1574,Z5860,Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z6891 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R (R Z7409 u80 80) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u1 Z819 1),Z5357,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1762,Z6218,Z1762,Z1762⟩,⟨(R u126 Z2818 126),Z6986,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3876,(R Z7566 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4466 u63 63) u127 127),(R (R Z7764 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5532,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7127,Z3319,Z3319⟩⟩,⟨⟨Z387,(R (R Z4936 u63 63) u127 127),Z387,Z387⟩,⟨(R u57 Z1251 57),(R (R Z5716 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u12 Z2255 12),Z6821,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3545,(R Z7253 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z5207 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5970 u80 80),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2610 u116 116),Z6909,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3758,(R (R Z7439 u80 80) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5381 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z6346 u80 80),Z1819,Z1819⟩,⟨Z2884,Z7010,Z2884,Z2884⟩,⟨Z4192,(R Z7603 u116 116),Z4192,Z4192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4215,Z7615,(R u1 Z5 1)⟩,⟨Z899,(R Z5404 u117 117),Z899,Z899⟩,⟨Z1824,Z6370,Z1824,Z1824⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7025 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4491,Z7769,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z5549,Z1112,Z1112⟩,⟨(R u71 Z2023 71),Z6719,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3331,(R Z7133 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z421 65),Z4947,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5739 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,Z6832,Z2279,Z2279⟩,⟨Z3551,Z7258,Z3551,Z3551⟩⟩,⟨⟨Z654,(R Z5220 u91 91),Z654,Z654⟩,⟨Z1659,(R Z5990 u28 28),Z1659,Z1659⟩,⟨Z2620,Z6916,Z2620,Z2620⟩,⟨Z3776,(R (R Z7445 u28 28) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4276,Z7653,(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z5431 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,Z6450,Z1848,Z1848⟩,⟨(R u121 Z2951 121),(R Z7051 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z295,Z4580,(R (R Z7789 u104 104) u116 116),Z295⟩,⟨(R u7 Z1143 7),Z5632,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6748,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3380,(R Z7173 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z472,Z4986,Z472,Z472⟩,⟨(R Z1363 u28 28),Z5776,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6853,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3608,Z7279,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5276 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1718,Z6058,Z1718,Z1718⟩,⟨(R Z2663 u116 116),(R Z6943 u80 80),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,(R Z7467 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4342 u91 91),Z7705,(R u1 Z45 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5462 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,(R Z6538 u28 28),Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7075 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4696 u117 117),Z7822,(R u71 Z321 71)⟩,⟨Z1191,Z5660,Z1191,Z1191⟩,⟨Z2177,(R Z6764 u80 80),Z2177,Z2177⟩,⟨Z3452,Z7204,Z3452,Z3452⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5019,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1490,(R (R Z5846 u63 63) u127 127),Z1490,Z1490⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6878,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5312 u63 63) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1750,(R Z6162 u116 116),Z1750,Z1750⟩,⟨(R Z2692 u20 20),(R Z6972 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3859,Z7509,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4416,(R (R Z7746 u28 28) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z5504 u91 91) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6646 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3107,(R Z7102 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z338 7),Z4921,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5700,Z1224,Z1224⟩,⟨(R u43 Z2243 43),Z6795,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3505,Z7229,Z3505,Z3505⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5050 u63 63) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5866,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6896 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3694,(R (R Z7418 u80 80) u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z845 65),Z5367,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1782 43),(R Z6306 u80 80),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R Z2850 u63 63),(R Z6993 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z4056,(R Z7589 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4236,(R Z7626 u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z904 84),Z5409,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1828,(R Z6394 u116 116),Z1828,Z1828⟩,⟨(R (R Z2926 u116 116) u128 128),Z7037,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z267,Z4506,Z7775,Z267⟩,⟨Z1121,(R (R Z5576 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2041,Z6725,Z2041,Z2041⟩,⟨Z3339,(R Z7143 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4951 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5743 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2289 u107 107),(R Z6840 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3568,(R Z7263 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5240,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z6006,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2634,Z6923,Z2634,Z2634⟩,⟨Z3783,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4300 u117 117),Z7659,(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z5441 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6474 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),Z7056,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4651,Z7793,(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),Z5636,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6752,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3386,(R Z7188 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z484,(R (R Z4990 u63 63) u127 127),Z484,Z484⟩,⟨Z1433,Z5781,Z1433,Z1433⟩,⟨(R u43 Z2408 43),Z6859,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3614,(R Z7288 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),Z5296,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,Z6086,Z1729,Z1729⟩,⟨Z2668,Z6948,Z2668,Z2668⟩,⟨Z3823,(R Z7473 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4360 u91 91),(R Z7723 u104 104),(R u65 Z65 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5470 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1946 u46 46),(R Z6554 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z7080 u80 80) u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4708 u63 63) u127 127),Z7827,(R u71 Z326 71)⟩,⟨(R Z1205 u20 20),(R Z5668 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u110 110),Z6773,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3469,(R Z7213 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z548 12),(R Z5038 u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5852 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6884,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3656,Z7363,Z3656,Z3656⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1755,Z6178,Z1755,Z1755⟩,⟨(R (R Z2743 u54 54) u61 61),Z6976,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3863,(R Z7520 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4423,(R (R Z7752 u28 28) u116 116),(R Z164 u20 20)⟩,⟨Z1079,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z6674 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3121 u116 116),Z7109,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4926,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1228,Z1228⟩,⟨(R u43 Z2248 43),Z6806,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3521,(R Z7243 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5055 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2582 u54 54),Z6900,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3710,(R Z7427 u80 80),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5372 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,(R Z6318 u80 80),Z1797,Z1797⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6997 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4068,(R Z7593 u28 28),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,Z7634,(R u65 Z20 65)⟩,⟨Z908,(R (R (R Z5414 u63 63) u117 117) u127 127),Z908,Z908⟩,⟨Z1832,(R Z6410 u28 28),Z1832,Z1832⟩,⟨(R u57 Z2939 57),Z7041,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z271,Z4544,Z7779,Z271⟩,⟨(R Z1127 u94 94),(R (R Z5585 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2048,Z6737,Z2048,Z2048⟩,⟨Z3353,(R Z7156 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z440,(R Z4960 u91 91),Z440,Z440⟩,⟨Z1317,(R Z5748 u117 117),Z1317,Z1317⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6845 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3574,Z7268,Z3574,Z3574⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5261,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),(R Z6022 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z6932 u80 80),Z2655,Z2655⟩,⟨Z3794,(R (R Z7456 u80 80) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4310 u63 63) u127 127),(R Z7676 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),(R Z5448 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z6502,Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7063 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4670 u63 63) u127 127),Z7799,(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u46 46),Z6756,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3434,(R (R Z7192 u28 28) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z488 u76 76),Z5006,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z5786,Z1447,Z1447⟩,⟨Z2454,Z6865,Z2454,Z2454⟩,⟨Z3618,(R Z7295 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,Z6114,Z1736,Z1736⟩,⟨Z2674,Z6955,Z2674,Z2674⟩,⟨Z3829,(R Z7491 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7734 u28 28),(R u65 Z69 65)⟩,⟨Z1046,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1046,Z1046⟩,⟨Z1956,Z6597,Z1956,Z1956⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7088,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4716 u117 117),Z7831,(R u71 Z330 71)⟩,⟨Z1212,Z5691,Z1212,Z1212⟩,⟨(R u43 Z2196 43),(R Z6784 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3488,Z7218,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z555 12),Z5042,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1555,(R Z5857 u117 117),Z1555,Z1555⟩,⟨(R u57 Z2515 57),Z6888,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3671,(R (R Z7401 u28 28) u80 80),Z3671,Z3671⟩⟩,⟨⟨Z811,(R (R Z5351 u63 63) u127 127),Z811,Z811⟩,⟨Z1759,Z6202,Z1759,Z1759⟩,⟨(R u126 Z2813 126),(R Z6980 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3873,(R Z7544 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4444,(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z189 u76 76)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5529,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7121,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4933 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R Z5713 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6815,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3531,(R Z7249 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z631,(R Z5204 u117 117),Z631,Z631⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5958,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6904,Z2605,Z2605⟩,⟨Z3716,(R Z7435 u80 80),Z3716,Z3716⟩⟩,⟨⟨Z864,(R Z5378 u117 117),Z864,Z864⟩,⟨(R Z1816 u107 107),(R Z6334 u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2876 u127 127),(R Z7004 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4108 u117 117),Z7598,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4260,(R Z7645 u28 28),(R u65 Z24 65)⟩,⟨Z917,(R Z5424 u91 91),Z917,Z917⟩,⟨Z1837,Z6434,Z1837,Z1837⟩,⟨(R u57 Z2946 57),Z7046,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z290,Z4567,Z7783,Z290⟩,⟨(R u7 Z1135 7),Z5606,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R Z6743 u104 104),Z2055,Z2055⟩,⟨Z3372,(R Z7164 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u12 Z453 12),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1337 u94 94),(R (R Z5752 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u109 Z2336 109),Z6849,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3591,Z7274,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5271,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z6041 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R Z6939 u80 80),Z2659,Z2659⟩,⟨Z3801,(R Z7460 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4318 u91 91),(R Z7696 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z5452 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u109 Z1902 109),Z6518,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7071 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4684,(R (R Z7810 u104 104) u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u46 46),Z6760,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3443,(R Z7198 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z492 u76 76),Z5015,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5841,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2472,Z6871,Z2472,Z2472⟩,⟨Z3633,(R Z7322 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5306 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z6138,Z1743,Z1743⟩,⟨Z2683,(R Z6961 u28 28),Z2683,Z2683⟩,⟨Z3837,Z7505,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4399,(R Z7740 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1060,Z1060⟩,⟨(R (R Z1971 u104 104) u110 110),Z6614,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3092 u64 64),Z7094,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z334,(R (R Z4729 u63 63) u127 127),(R Z7845 u104 104),Z334⟩,⟨(R u84 Z1219 84),Z5695,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2207 43),(R Z6789 u80 80),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3498,(R Z7225 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5046 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1579 u63 63),(R (R Z5861 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3679,(R Z7410 u80 80),Z3679,Z3679⟩⟩,⟨⟨(R u1 Z821 1),Z5358,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1763,(R Z6226 u116 116),Z1763,Z1763⟩,⟨(R Z2821 u117 117),(R Z6987 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3877,(R Z7568 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4468 u63 63) u127 127),(R Z7765 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5539,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6714,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,(R Z7128 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),Z4939,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5734 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2256,Z6822,Z2256,Z2256⟩,⟨Z3546,(R Z7254 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u109 Z644 109),(R Z5209 u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5974,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2611,Z6910,Z2611,Z2611⟩,⟨Z3759,(R Z7441 u80 80),Z3759,Z3759⟩⟩,⟨⟨(R u84 Z891 84),(R Z5399 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1820,Z6350,Z1820,Z1820⟩,⟨Z2885,Z7012,Z2885,Z2885⟩,⟨(R Z4196 u91 91),Z7604,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4216,(R Z7621 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),Z5405,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,Z6374,Z1825,Z1825⟩,⟨(R (R Z2904 u54 54) u64 64),Z7026,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4499 u117 117),(R Z7771 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5550 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2032,Z6720,Z2032,Z2032⟩,⟨Z3333,(R (R Z7135 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z422 65),(R Z4948 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),Z5740,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2280,(R Z6834 u104 104),Z2280,Z2280⟩,⟨Z3563,(R Z7260 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z657,(R (R (R Z5221 u63 63) u91 91) u127 127),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5994,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6919,Z2623,Z2623⟩,⟨Z3778,(R (R Z7446 u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4286,Z7654,(R u65 Z29 65)⟩,⟨(R u84 Z944 84),(R Z5432 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1853,Z6457,Z1853,Z1853⟩,⟨(R u121 Z2952 121),Z7052,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z296,Z4584,(R Z7790 u104 104),Z296⟩,⟨(R u7 Z1145 7),Z5633,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6749 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z7175,Z3382,Z3382⟩⟩,⟨⟨Z473,(R Z4987 u117 117),Z473,Z473⟩,⟨(R Z1364 u28 28),Z5777,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6854 u116 116),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3610,(R Z7283 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),Z5292,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,Z6070,Z1723,Z1723⟩,⟨(R Z2664 u116 116),(R (R Z6944 u80 80) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3809,(R Z7468 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4348 u91 91),(R Z7707 u104 104),(R u65 Z62 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5463 u63 63) u91 91) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z6542 u28 28),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7076 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4704,(R Z7823 u104 104),(R u71 Z322 71)⟩,⟨Z1197,Z5661,Z1197,Z1197⟩,⟨(R Z2183 u110 110),Z6767,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3454,Z7206,Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5020 u63 63) u127 127),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6879 u116 116),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3645,(R Z7338 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z770 12),(R Z5316 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1752,Z6166,Z1752,Z1752⟩,⟨Z2735,Z6973,Z2735,Z2735⟩,⟨Z3860,(R Z7510 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4418 u63 63) u127 127),(R Z7747 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1977,Z6650,Z1977,Z1977⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7105 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4922 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 Z2244 43),Z6799,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3506,(R Z7238 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z599,(R Z5052 u117 117),Z599,Z599⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5867 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,Z6897,Z2560,Z2560⟩,⟨Z3696,(R Z7420 u80 80),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z847 65),(R Z5369 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R (R Z6310 u28 28) u80 80),Z1788,Z1788⟩,⟨(R Z2851 u63 63),(R Z6994 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z4060,(R Z7590 u28 28),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4239 u117 117),(R Z7630 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z905 84),Z5410,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1829,Z6398,Z1829,Z1829⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7038 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4510 u63 63) u127 127),Z7776,Z268⟩,⟨(R Z1123 u94 94),Z5578,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z6728,Z2042,Z2042⟩,⟨Z3341,(R Z7147 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z430 65),(R Z4953 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u28 28),Z5744,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6841 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3569,Z7265,Z3569,Z3569⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5245,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R Z6010 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6925,Z2635,Z2635⟩,⟨Z3786,(R (R Z7452 u28 28) u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4304,Z7661,(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1868 u116 116),(R Z6486 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4659 u117 117),(R Z7794 u116 116),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R (R Z5637 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,⟨Z3388,(R Z7189 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z485,Z4997,Z485,Z485⟩,⟨(R u84 Z1435 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u109 Z2429 109),(R Z6861 u116 116),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3615,Z7289,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5297 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1730,(R Z6094 u116 116),Z1730,Z1730⟩,⟨Z2669,Z6952,Z2669,Z2669⟩,⟨Z3824,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4362 u91 91),(R Z7728 u116 116),(R u65 Z66 65)⟩,⟨Z1023,(R Z5471 u91 91),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6562 u28 28) u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z3022 57),Z7082,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4711 u117 117),(R Z7828 u116 116),(R u71 Z327 71)⟩,⟨Z1206,Z5669,Z1206,Z1206⟩,⟨(R Z2188 u110 110),Z6776,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3470,Z7214,Z3470,Z3470⟩⟩,⟨⟨(R u12 Z550 12),Z5039,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1499 u125 125),Z5854,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2507,Z6885,Z2507,Z2507⟩,⟨Z3661,Z7367,Z3661,Z3661⟩⟩,⟨⟨(R u12 Z776 12),Z5338,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1756,Z6182,Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6977 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3864,(R (R Z7526 u28 28) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4424,(R Z7753 u28 28),(R u84 Z179 84)⟩,⟨Z1082,Z5509,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7112,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4927,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1232,Z5705,Z1232,Z1232⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6808 u28 28),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3524,(R Z7246 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z626,(R (R Z5056 u63 63) u127 127),Z626,Z626⟩,⟨Z1606,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2585 u54 54),Z6901,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3712,(R Z7428 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R u65 Z854 65),Z5375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R Z6322 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7000 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4074,(R Z7594 u28 28),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4251 u63 63) u127 127),Z7636,(R u65 Z21 65)⟩,⟨Z909,Z5415,Z909,Z909⟩,⟨Z1834,Z6418,Z1834,Z1834⟩,⟨(R u57 Z2940 57),Z7042,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z287,(R (R Z4551 u63 63) u127 127),(R Z7780 u116 116),Z287⟩,⟨(R Z1128 u94 94),(R (R Z5586 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2052,(R Z6738 u28 28),Z2052,Z2052⟩,⟨Z3355,Z7157,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4962 u91 91) u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1322,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1322,Z1322⟩,⟨(R Z2294 u76 76),(R (R Z6846 u28 28) u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3575,(R Z7270 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5264 u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6026,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,(R Z6934 u80 80),Z2656,Z2656⟩,⟨Z3795,(R Z7457 u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4311 u63 63) u127 127),(R Z7688 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R Z5449 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1893 u45 45),Z6506,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7064,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4672 u63 63) u127 127),(R Z7801 u116 116),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5648 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u46 46),Z6757,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3437,(R Z7193 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z489 u76 76),(R Z5008 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,(R (R Z5787 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2459,Z6866,Z2459,Z2459⟩,⟨Z3619,(R (R Z7297 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5302 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,Z6118,Z1739,Z1739⟩,⟨Z2677,(R Z6957 u116 116),Z2677,Z2677⟩,⟨Z3830,Z7492,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4372,(R (R Z7736 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1049,(R Z5494 u91 91),Z1049,Z1049⟩,⟨Z1957,Z6598,Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7089,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7832 u116 116),(R u71 Z331 71)⟩,⟨(R u84 Z1213 84),(R (R Z5692 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 Z2198 43),(R Z6785 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3489,Z7220,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z557 12),(R Z5043 u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1556,(R Z5858 u117 117),Z1556,Z1556⟩,⟨(R u57 Z2516 57),Z6889,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3674,(R Z7404 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R u1 Z814 1),Z5352,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z6206,Z1760,Z1760⟩,⟨(R u126 Z2815 126),Z6981,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3874,(R Z7550 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,Z4447,(R (R Z7762 u28 28) u104 104),Z194⟩,⟨(R (R Z1101 u30 30) u54 54),Z5530,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R Z6709 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R Z7123 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z366 71),Z4934,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),Z5714,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2253,Z6817,Z2253,Z2253⟩,⟨Z3533,(R Z7250 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u109 Z632 109),Z5205,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5962,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6905,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3718,(R Z7436 u80 80),Z3718,Z3718⟩⟩,⟨⟨Z882,Z5379,Z882,Z882⟩,⟨(R Z1817 u107 107),(R (R Z6341 u80 80) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7005,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4116,Z7599,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4264,(R Z7648 u28 28),(R u65 Z25 65)⟩,⟨Z935,(R Z5428 u91 91),Z935,Z935⟩,⟨Z1838,Z6438,Z1838,Z1838⟩,⟨(R u57 Z2947 57),Z7047,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z292,Z4570,(R Z7785 u116 116),Z292⟩,⟨(R u7 Z1137 7),Z5611,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2056,Z6744,Z2056,Z2056⟩,⟨Z3373,(R (R Z7165 u104 104) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4978 u63 63) u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1339 u94 94),Z5772,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u109 Z2339 109),Z6850,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3593,(R Z7276 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z705,(R Z5273 u117 117),Z705,Z705⟩,⟨(R u65 Z1704 65),Z6046,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R Z6940 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,(R Z7461 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4320 u91 91),Z7701,(R u1 Z41 1)⟩,⟨(R u84 Z1010 84),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1920 u117 117),Z6522,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4688,(R Z7813 u116 116),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨Z3445,(R Z7199 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5016,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5842 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6874 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3635,Z7323,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),(R Z5308 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,Z6142,Z1744,Z1744⟩,⟨(R Z2689 u20 20),Z6962,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3840,Z7506,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4400,(R Z7741 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5499 u91 91) u117 117),Z1070,Z1070⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6622 u116 116),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7096,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4730 u63 63) u127 127),(R (R Z7848 u104 104) u116 116),(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),Z5696,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2212 43),(R Z6790 u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3500,Z7226,Z3500,Z3500⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5047 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1581,(R (R Z5862 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R (R Z7413 u28 28) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z823 1),Z5360,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,Z6230,Z1764,Z1764⟩,⟨Z2825,Z6988,Z2825,Z2825⟩,⟨Z3878,Z7569,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4472,(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,Z5540,Z1106,Z1106⟩,⟨(R u71 Z2019 71),Z6715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,(R Z7129 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),Z4941,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5736,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2257 12),Z6823,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3547,(R (R Z7255 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z646,(R Z5211 u91 91),Z646,Z646⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5978,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2612 u116 116),Z6911,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3762,(R (R Z7442 u80 80) u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u84 Z892 84),Z5401,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1821,Z6354,Z1821,Z1821⟩,⟨Z2888,Z7016,Z2888,Z2888⟩,⟨Z4199,Z7612,Z4199,Z4199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30417 ok30417)
