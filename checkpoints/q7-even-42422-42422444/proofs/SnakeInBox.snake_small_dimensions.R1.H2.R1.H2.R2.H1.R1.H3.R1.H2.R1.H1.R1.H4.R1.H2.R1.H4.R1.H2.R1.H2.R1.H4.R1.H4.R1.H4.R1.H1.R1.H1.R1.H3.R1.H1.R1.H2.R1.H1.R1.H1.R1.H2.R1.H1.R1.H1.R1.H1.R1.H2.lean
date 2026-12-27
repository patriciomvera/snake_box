import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s37731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116987274916986924) (lf 8191246163922941165590) (lf 57349)) (node (lf 6375858207) (lf 1116987273641525292) (lf 6375858207) (lf 6375858207)) (node (lf 35738289045536) (lf 1117009263874179144) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9731907717) (lf 123152819290123) (lf 882806693175001126) (lf 9731907717)) (node (lf 15503646887) (lf 7822338320538517733428) (lf 15503646887) (lf 15503646887)) (node (lf 5973286981) (lf 981901274516242516) (lf 5973286981) (lf 5973286981)) (node (lf 9224480056518695862450) (lf 828743704423596040) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 918817891968155672) (lf 972888576092618814) (lf 1812127763)) (node (lf 3154468903) (lf 8043699250522946633782) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473472877395984) (lf 1103463281693196296) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 3195149) (lf 8191237149027105013768) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 7822284264148849655836) (lf 18143619751945) (lf 18143619751945)) (node (lf 65425170161687) (lf 136351925076026) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510338139) (lf 1130493676490096662) (lf 6510338139) (lf 6510338139)) (node (lf 3342667) (lf 7305586274501646270484) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597573) (lf 918836583665713163) (lf 999900282681540634) (lf 1597573)) (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1035953265466703944) (lf 13624713411) (lf 13624713411)) (node (lf 58830449360938) (lf 1103489672657010736) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112710479126669) (lf 702645109585575960) (lf 999900283755282474) (lf 112710479126669)) (node (lf 12416491657) (lf 125356405981236) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 125358956118106) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2039929) (lf 693629111553441800) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 8043735262827291246616) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 12214681654) (lf 35737416605713) (lf 35737416605713)) (node (lf 46734747664404) (lf 137997836599304) (lf 46734747664404) (lf 46734747664404)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850651272) (lf 954848890426392604) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 136901614297269) (lf 12885491776) (lf 136901614297269) (lf 136901614297269)) (node (lf 141302345490649) (lf 1130500273828397082) (lf 141302345490649) (lf 141302345490649)) (node (lf 112159246352395) (lf 828753600833699860) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 4630585349) (lf 105560230330379) (lf 130854232637472) (lf 4630585349)) (node (lf 55528894275619) (lf 9150620983040286703660) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 954875278705459276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927759) (lf 134706147819630) (lf 7449927759) (lf 7449927759))) (node (node (lf 1433745) (lf 8264916047727113371672) (lf 7969885249331675054128) (lf 1433745)) (node (lf 102815948431523) (lf 98963563561012) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713499443340) (lf 136354877866086) (lf 112713499443340) (lf 112713499443340)) (node (lf 2056429) (lf 7231862342004387381256) (lf 2056429) (lf 2056429))) (node (node (lf 117108257235077) (lf 8412724187497681911832) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187619) (lf 9150620988537844842550) (lf 3557187619) (lf 3557187619)) (node (lf 66526426865689) (lf 137998104789004) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227941) (lf 101164465258508) (lf 3227941) (lf 3227941))) (node (node (lf 120409073868947) (lf 7822230229749414133804) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622809) (lf 126456722931776) (lf 16711622809) (lf 16711622809)) (node (lf 15504007331) (lf 138001997414432) (lf 15504007331) (lf 15504007331)) (node (lf 954846689523597323) (lf 6125012669280108625942) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 13221798021) (lf 15033171979) (lf 891813892295540772) (lf 13221798021)) (node (lf 15369281669) (lf 9150422829054728552500) (lf 15369281669) (lf 15369281669)) (node (lf 12027628456416746422278) (lf 1026932872743518284) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 64877763379250) (lf 1130534361910591562) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 139277) (lf 8412535036313332006936) (lf 999907981276201030) (lf 139277)) (node (lf 97318390292645) (lf 8043645207327418089526) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9150612004428334268512) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 101164197068808) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856673923078) (lf 8043591149838238384156) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179428) (lf 102262098165818) (lf 3557179428) (lf 3557179428)) (node (lf 52232909905995) (lf 137998641659924) (lf 52232909905995) (lf 52232909905995)) (node (lf 3309873) (lf 882806691430170636) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 837764095804915756) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 1116998268758081600) (lf 35738356244535) (lf 35738356244535)) (node (lf 65428391780391) (lf 1130514568150859812) (lf 65428391780391) (lf 65428391780391)) (node (lf 954848888546885643) (lf 7305703369191469744150) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 548869) (lf 98960878764043) (lf 765696601867157530) (lf 548869)) (node (lf 122056462254230) (lf 8412634126500250615852) (lf 122056462254230) (lf 122056462254230)) (node (lf 17181450424) (lf 15435874376) (lf 17181450424) (lf 17181450424)) (node (lf 9076870067985174806694) (lf 1130534359494672422) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 125351842578443) (lf 999900283486847014) (lf 352267)) (node (lf 12416508069) (lf 8486421107193269551156) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 1008922871877861460) (lf 1663051) (lf 1663051)) (node (lf 2007221) (lf 8191020976244990836744) (lf 2007221) (lf 2007221))) (node (node (lf 5570256915) (lf 1026904284635660312) (lf 7969885260326791331908) (lf 5570256915)) (node (lf 7449468967) (lf 116560447045686) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 1130488177992351752) (lf 6107586579) (lf 6107586579)) (node (lf 3326221) (lf 8191327221019652587528) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 8486367050803601473564) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 981886980865081402) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 134702523662358) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260753) (lf 6272586620770541846548) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597575) (lf 1008908580441292858) (lf 7453376403172240179226) (lf 1597575)) (node (lf 3422904355) (lf 8265123224305089069100) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 126450951569480) (lf 14161600707) (lf 14161600707)) (node (lf 130307430383788) (lf 1130525564072607792) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552966797) (lf 8412417942723020161048) (lf 1071950177185021994) (lf 112711552966797)) (node (lf 1515697) (lf 136351522422836) (lf 1515697) (lf 1515697)) (node (lf 981897982089117834) (lf 136354072559706) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 991320) (lf 747672307484590088) (lf 991320) (lf 991320))) (node (node (lf 46732801187861) (lf 954846691403137048) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 8412697182392592056374) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 1130512367248523272) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195163) (lf 5682272791614206427148) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639129) (lf 112163071557696) (lf 12416639129) (lf 12416639129)) (node (lf 17181712606) (lf 1130512368456482842) (lf 17181712606) (lf 17181712606)) (node (lf 9060614155) (lf 891813891221798932) (lf 9060614155) (lf 9060614155)))) (node (node (node (lf 2483200005) (lf 589835) (lf 122052099424288) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 7084369478396991160372) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377247941) (lf 125358016593996) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407076245678) (lf 138002265882686) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 7822230218754297856024) (lf 108863999754302) (lf 1695883)) (node (lf 837765199746654346) (lf 837769591081353270) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 1008926170815397978) (lf 1695823) (lf 1695823)) (node (lf 7986864223) (lf 828753600028393480) (lf 7986864223) (lf 7986864223))) (node (node (lf 117110136348821) (lf 8486529178191163850776) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 7822284280641524072506) (lf 3959840787) (lf 3959840787)) (node (lf 66526426767385) (lf 1130494775330652172) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 828752500785184780) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 6863008545114027376684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576115739) (lf 8265123235300205346880) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778798116) (lf 1103473179177041956) (lf 6778798116) (lf 6778798116)) (node (lf 1008889888475185176) (lf 101165136347158) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 188423) (lf 15436177510) (lf 882795691482005540) (lf 188423)) (node (lf 125906229436549) (lf 8412580087702768582708) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 1117004865827848268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007251) (lf 5534653800828964536328) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 7084387477402337886232) (lf 999917876880851032) (lf 3288604689)) (node (lf 97318390243469) (lf 9150449851752004452406) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 1117015860944126048) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 972878683709308936) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 9150395794262824747036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 8412634134196832010298) (lf 101716973740181) (lf 101716973740181)) (node (lf 51683154083866) (lf 1130496974890811412) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178821) (lf 999900281742016524) (lf 3178821) (lf 3178821))) (node (node (lf 86321998758028) (lf 105564659515436) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592311) (lf 1008918473160097864) (lf 4362592311) (lf 4362592311)) (node (lf 531485236082262054) (lf 1103512761596231716) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 85769423388683) (lf 891813891356016662) (lf 85769423388683) (lf 85769423388683))))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 891797393312579610) (lf 286739)) (node (lf 53328528777241) (lf 8265096202707324796972) (lf 53328528777241) (lf 53328528777241)) (node (lf 4765294659) (lf 1008926169741606984) (lf 4765294659) (lf 4765294659)) (node (lf 2040037) (lf 1130511270018580522) (lf 2040037) (lf 2040037))) (node (node (lf 1400971) (lf 136348770959466) (lf 972868784883220518) (lf 1400971)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 58829979607107) (lf 1026937270387376212) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147447) (lf 6493929528659879837704) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 1116976278525247512) (lf 7969903275824812474438) (lf 14161191059)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1130493675550572552) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007063) (lf 981870486714122268) (lf 119309428007063) (lf 119309428007063)) (node (lf 1107986675685277862) (lf 9150611983537613340730) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1008928926708908190) (lf 1130512368188047382) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 102263910383674) (lf 101166881308704) (lf 1335443)) (node (lf 12013838499) (lf 981879284283686956) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 136347495776328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929871) (lf 134703329247300) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7527046286980775231620) (lf 9150287705672744402968) (lf 972878686393663536) (lf 7527046286980775231620)) (node (lf 1400875) (lf 981883682330198068) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 15033303136) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249018073) (lf 882780298318970888) (lf 17249018073) (lf 17249018073))) (node (node (lf 117108257235091) (lf 125354526933016) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 9150566945342316298294) (lf 12953460911) (lf 12953460911)) (node (lf 1098995421161226388) (lf 1130522262853320712) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326235) (lf 6272586616372495335436) (lf 3326235) (lf 3326235))) (node (node (lf 85232590957989897477251082) (lf 8486511165991677591580) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288703129) (lf 116561118134336) (lf 106115288703129) (lf 106115288703129)) (node (lf 6778806339) (lf 137999715434528) (lf 6778806339) (lf 6778806339)) (node (lf 702645114081869848) (lf 882786895388983316) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 10000343173) (lf 112157300195339) (lf 828753601907441700) (lf 10000343173)) (node (lf 15369281699) (lf 8264961099116549947444) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276964839618) (lf 8265123241897275113548) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7584210993) (lf 1103500669115629636) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433759) (lf 810731503327019032) (lf 130854232637502) (lf 1433759)) (node (lf 26941055131685) (lf 8412553067204515938358) (lf 26941055131685) (lf 26941055131685)) (node (lf 909391) (lf 9150612001129799385178) (lf 909391) (lf 909391)) (node (lf 7919747166) (lf 7969741112153366380552) (lf 7919747166) (lf 7919747166))) (node (node (lf 7822230220957885309074) (lf 1116976278525526040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 8486367067296275890234) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930329) (lf 134702523580428) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162411) (lf 7969741114352389636108) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 8264961094718503436332) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293658) (lf 1008911876761583680) (lf 34088820293658) (lf 34088820293658)) (node (lf 15906676933) (lf 1130500274499485732) (lf 15906676933) (lf 15906676933)) (node (lf 1116976279532273688) (lf 828752501456273430) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1237127) (lf 16644104312) (lf 7305793448880598712356) (lf 1237127)) (node (lf 10847144907794593103878) (lf 9150449850652492824628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457663250566) (lf 125358553464916) (lf 126457663250566) (lf 126457663250566)) (node (lf 2023635) (lf 630578718783406088) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 9150422813661565763608) (lf 909834881834975294) (lf 11879456909)) (node (lf 1062946280693907596) (lf 981884780365283382) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096335) (lf 125351842627684) (lf 7584096335) (lf 7584096335)) (node (lf 3350935) (lf 891787497708175368) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 8043600157037493141532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296319124) (lf 116560715481146) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245001371) (lf 1103490770289606676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 972854491232059404) (lf 3211591) (lf 3211591))) (node (node (lf 2214846487) (lf 864785693971841068) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 112157702848584) (lf 4228341815) (lf 4228341815)) (node (lf 16040911047) (lf 1130500274633703462) (lf 16040911047) (lf 16040911047)) (node (lf 864785690750451723) (lf 1071957876451164182) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 1106053) (lf 864791193341919286) (lf 7305703371390492999706) (lf 1106053)) (node (lf 87046200935750735069642768) (lf 9150539918246993887276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570617411) (lf 1026943867054456904) (lf 5570617411) (lf 5570617411)) (node (lf 58830516477995) (lf 1130534359763107882) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 80999653353768227677749252) (lf 6346382606463792283672) (lf 7969885243834116915238) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 954862084565925940) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385788735498) (lf 116555749605460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 7453160220494521352200) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 8486421091800106762264) (lf 12013756563) (lf 12013756563)) (node (lf 1071953480082866342) (lf 119858981978166) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48933972254741) (lf 1103478674856214536) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 116558702215196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1107986125593821334) (lf 1116994970223198266) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338137) (lf 137999044313114) (lf 6510338137) (lf 6510338137)) (node (lf 3187075) (lf 81368021467156) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 105557948629003) (lf 107764488110112) (lf 1089541)) (node (lf 12013887651) (lf 1008900882047959084) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 8265096220299510841420) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584211023) (lf 134704671424600) (lf 7584211023) (lf 7584211023))) (node (node (lf 81605370723245044590002182) (lf 774702703623634968) (lf 891809487940730928) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 9150593965840568942644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 15301738596) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812229816) (lf 999873890375434248) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321931657349) (lf 8412697165899917639704) (lf 86321931657349) (lf 86321931657349)) (node (lf 864788446912544912) (lf 8486529194683838267446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 1035913683316555804) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614280857) (lf 9150539929242110165056) (lf 136901614280857) (lf 136901614280857)) (node (lf 15504023779) (lf 16443179040) (lf 15504023779) (lf 15504023779)) (node (lf 837753102903230488) (lf 7969885233938512265236) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 11074117765) (lf 1008922871206674443) (lf 828759099465662500) (lf 11074117765)) (node (lf 11611185285) (lf 9150404814656219037748) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 1008918473831350348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974899) (lf 1103500669249847366) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 819738699897421848) (lf 999906881764573252) (lf 1187857)) (node (lf 26391299309604) (lf 9150422830154240180278) (lf 26391299309604) (lf 26391299309604)) (node (lf 6375989319) (lf 1117012562409242714) (lf 6375989319) (lf 6375989319)) (node (lf 17249018081) (lf 7231916385199915925512) (lf 17249018081) (lf 17249018081))) (node (node (lf 1237015) (lf 9150359765465805717532) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 918836583665827898) (lf 12550824099) (lf 12550824099)) (node (lf 136354006204568) (lf 1130525561656688652) (lf 136354006204568) (lf 136354006204568)) (node (lf 3178801) (lf 828759097855049740) (lf 3178801) (lf 3178801))) (node (node (lf 17594132414484) (lf 9150404810258172526636) (lf 17594132414484) (lf 17594132414484)) (node (lf 137451504287914) (lf 1035933474525855808) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892455) (lf 1103489671851704356) (lf 1892455) (lf 1892455)) (node (lf 837755301926486044) (lf 7305658333195195957270) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 9739988966106397196292) (lf 1117012562409111559) (lf 828755801064947750) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 981883680853655604) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 7969624018563054534664) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 8412580072309605793816) (lf 909835981346619454) (lf 1543675923)) (node (lf 3288719403) (lf 100063074910262) (lf 3288719403) (lf 3288719403)) (node (lf 7584096329) (lf 1117019159479058534) (lf 7584096329) (lf 7584096329)) (node (lf 3260681) (lf 1071931485487349768) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346069) (lf 7527109337371195686940) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680295) (lf 9150539925943575281722) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967331803290) (lf 1130534358286712852) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3342663) (lf 7969885229540465754124) (lf 3342663) (lf 3342663))) (node (node (lf 4228112411) (lf 11543314476) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1008922871206674504) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1103489671985922086) (lf 15503777959) (lf 15503777959)) (node (lf 94565113888779) (lf 1071939182068744214) (lf 94565113888779) (lf 94565113888779)))))) (node (node (node (node (node (lf 90117) (lf 819754097556504628) (lf 7969903249436533407766) (lf 90117)) (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 4362469408) (lf 14630469704) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941351) (lf 1130522264866586662) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 684626317392527492) (lf 1117015861950873696) (lf 891813892429758502) (lf 684626317392527492)) (node (lf 127005875298467) (lf 112162266251316) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899512329) (lf 9150566961834990714964) (lf 4899512329) (lf 4899512329)) (node (lf 2040053) (lf 7231790284410349322248) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 954846689523990552) (lf 999917870841004094) (lf 3422740499)) (node (lf 4228243499) (lf 8412634131997808754742) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 7969885227341442498568) (lf 3244301) (lf 3244301))) (node (node (lf 48930482233365) (lf 105563585773596) (lf 48930482233365) (lf 48930482233365)) (node (lf 65424633159703) (lf 8265123232001670463546) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338127) (lf 1130494776001740822) (lf 6510338127) (lf 6510338127)) (node (lf 3178833) (lf 7453160227091591118868) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1138823) (lf 12482723851) (lf 882790193923866650) (lf 1138823)) (node (lf 2617548835) (lf 11543593004) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 125351439925320) (lf 14161584323) (lf 14161584323)) (node (lf 15906676941) (lf 1103490772168654896) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 7822122132363240767512) (lf 1071957877793341482) (lf 95118293049477)) (node (lf 1515685) (lf 126455917625396) (lf 1515685) (lf 1515685)) (node (lf 927853687049044106) (lf 126458467762266) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121139288) (lf 828747002958528520) (lf 8121139288) (lf 8121139288))) (node (node (lf 46731190542357) (lf 8412670144302153367576) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 12214730806) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216432660) (lf 1103489669972656136) (lf 48384216432660) (lf 48384216432660)) (node (lf 3293463) (lf 7969660049559096819724) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1026926274868215872) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668568) (lf 138001058578458) (lf 140752589668568) (lf 140752589668568)) (node (lf 1105931) (lf 828759098391920660) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1409392645) (lf 105562176880704) (lf 107756703432736) (lf 1409392645)) (node (lf 55528894341157) (lf 1116987273641803820) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927727) (lf 138004682702958) (lf 7449927727) (lf 7449927727))) (node (node (lf 1695889) (lf 774702706307989528) (lf 8781623053369664536624) (lf 1695889)) (node (lf 102816082649251) (lf 1116991671688314932) (lf 102816082649251) (lf 102816082649251)) (node (lf 129756131049612) (lf 917610) (lf 129756131049612) (lf 129756131049612)) (node (lf 2105581) (lf 7305649318299359805448) (lf 2105581) (lf 2105581))) (node (node (lf 117110136316053) (lf 1008889886529028120) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 1116992771199942710) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769417) (lf 1103472078054785036) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309861) (lf 76969974956044) (lf 3309861) (lf 3309861))) (node (node (lf 6862900449933387776138) (lf 8486313016404165951532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9150449853405433594008) (lf 12885770304) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1035953273856082082) (lf 138002265882656) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 10201653272) (lf 693636810148102166) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 7231862348606289805445) (lf 15301640203) (lf 972878685588357156) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 864790089333997620) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 1130534362850115672) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 8486322012608304431128) (lf 1071965575314260038) (lf 2214731785)) (node (lf 97318390292621) (lf 8412580088802280210486) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1035951066711900256) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 882806691161735176) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 8412526031313100505116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 1116994970222919738) (lf 3557179412) (lf 3557179412)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 891813890684928012) (lf 3244351) (lf 3244351))) (node (node (lf 86321998758028) (lf 837764096207568940) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356244527) (lf 1116998268758130752) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808136231) (lf 1103500666968145956) (lf 61029808136231) (lf 61029808136231)) (node (lf 10470121500) (lf 7969786155846221561878) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 155659) (lf 918833285130780683) (lf 792718200034033690) (lf 155659)) (node (lf 35736342749213) (lf 9150503889449974857772) (lf 35736342749213) (lf 35736342749213)) (node (lf 17181450416) (lf 868424) (lf 17181450416) (lf 17181450416)) (node (lf 16711999717) (lf 1130500274902138922) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 7517061131) (lf 1071957877524906022) (lf 614411)) (node (lf 11208532105) (lf 918833287546896436) (lf 11208532105) (lf 11208532105)) (node (lf 50032947060803) (lf 1008922872280514644) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023543) (lf 675614713043927048) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 1035911484024619032) (lf 8191246189211708604484) (lf 10134659219)) (node (lf 7449600047) (lf 8043735279319965663286) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 134699301470216) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 864776897476165660) (lf 119307280507029) (lf 119307280507029)) (node (lf 100617327796375) (lf 8412724206189379584058) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269373646) (lf 138001058545686) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342673) (lf 6493947549655459119124) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 1035930177937129530) (lf 101166075904032) (lf 1204363)) (node (lf 6644129827) (lf 8412697176895033917484) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 126451354222664) (lf 15235342531) (lf 15235342531)) (node (lf 1957999) (lf 1103512762401538096) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 8486204919017992585240) (lf 101166881423408) (lf 6346382602072256233604)) (node (lf 1450121) (lf 8265123228703135580212) (lf 1450121) (lf 1450121)) (node (lf 1679437) (lf 125359358771296) (lf 1679437) (lf 1679437)) (node (lf 141303956299993) (lf 792708304429383688) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 83417800140907063963435012) (lf 9150539907251877609496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191824) (lf 8486484158687564480566) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 1103492968507588616) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 828744804203675660) (lf 3244315) (lf 3244315))) (node (node (lf 50031738707987) (lf 8265123215508996046876) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 8265060184905422045248) (lf 16711622839) (lf 16711622839)) (node (lf 17181712600) (lf 1130514567479771162) (lf 17181712600) (lf 17181712600)) (node (lf 136348502523915) (lf 972878684514615316) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630683653) (lf 1138760) (lf 891820483057057824) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 7822239241346715402292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 13691076684) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040706222) (lf 138003608223806) (lf 16040706222) (lf 16040706222))) (node (node (lf 1302663) (lf 98966247473176) (lf 111063023042622) (lf 1302663)) (node (lf 837764100167843978) (lf 7822257256844736544822) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 647243) (lf 9150593986731289870426) (lf 647243) (lf 647243)) (node (lf 7986864191) (lf 7231871349203642138632) (lf 7986864191) (lf 7986864191))) (node (node (lf 117110136283269) (lf 1026904285038542872) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 105565599039546) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930389) (lf 1130496974353940492) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 7969732107153134878732) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 7084369473998944649260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 981890279399964736) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531914428452) (lf 1130494776941264932) (lf 55531914428452) (lf 55531914428452)) (node (lf 1008889888743620632) (lf 82467533094934) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 319495) (lf 1138794) (lf 891802890870964260) (lf 319495)) (node (lf 8412526040113556504708) (lf 8486367063997741006900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113263053914246) (lf 1117004865827897420) (lf 113263053914246) (lf 113263053914246)) (node (lf 2007219) (lf 5682227753418909384712) (lf 2007219) (lf 2007219))) (node (node (lf 270353) (lf 837753098406936600) (lf 1071975470918910040) (lf 270353)) (node (lf 130304007577741) (lf 918834384642572342) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 1117015860944175200) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3260675) (lf 999900281473581064) (lf 3260675) (lf 3260675))) (node (node (lf 711652314142883974) (lf 6863008536317934354460) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 8486421110491804434490) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154018330) (lf 1103478675661520916) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195205) (lf 1071957875780075532) (lf 3195205) (lf 3195205))) (node (node (lf 10537304204) (lf 8043645201829859950636) (lf 10537304204) (lf 10537304204)) (node (lf 4362592303) (lf 1026932871938015304) (lf 4362592303) (lf 4362592303)) (node (lf 16040911075) (lf 1130534359360454692) (lf 16040911075) (lf 16040911075)) (node (lf 1116978478823964700) (lf 909828289865531414) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 548883) (lf 98963160465419) (lf 972862187813208090) (lf 548883)) (node (lf 53330676293661) (lf 8412670155297269645356) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033730115) (lf 1026940568519524424) (lf 5033730115) (lf 5033730115)) (node (lf 16644882660) (lf 1130512369530224682) (lf 16644882660) (lf 16644882660))) (node (node (lf 1663115) (lf 136348502524016) (lf 7305793449980110340134) (lf 1663115)) (node (lf 1450151) (lf 8412670159695316156468) (lf 1450151) (lf 1450151)) (node (lf 99739700883462732043010058) (lf 1026937270790029396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974951) (lf 828744803935240200) (lf 974951) (lf 974951))) (node (node (lf 10403111059) (lf 7822338305145354944536) (lf 8191264204709729747014) (lf 10403111059)) (node (lf 11745452199) (lf 954863183674900534) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1103473177297993736) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 119307280490633) (lf 1008892084880998428) (lf 119307280490633) (lf 119307280490633)) (node (lf 1107986675685277846) (lf 1035930175990972474) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 123160269275294) (lf 1130514567211335702) (lf 123160269275294) (lf 123160269275294)) (node (lf 3342687) (lf 7969687075554907602964) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 102262098051083) (lf 891809487940616224) (lf 1597587)) (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 136347495825480) (lf 1613893) (lf 1613893)) (node (lf 62129856929839) (lf 134703463465030) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385035) (lf 6641602569237720039448) (lf 999900284157935664) (lf 385035)) (node (lf 32438747504683) (lf 9150566944242804670516) (lf 32438747504683) (lf 32438747504683)) (node (lf 5167947789) (lf 136354475212896) (lf 5167947789) (lf 5167947789)) (node (lf 17249018041) (lf 891787497707929608) (lf 17249018041) (lf 17249018041))) (node (node (lf 99516339626131) (lf 126454038577176) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 8412724203990356328502) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070629994644) (lf 1130525561388253192) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3178785) (lf 828747003226963980) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 1008892085552283676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 8265096213702441074752) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181492323) (lf 137999849668640) (lf 7181492323) (lf 7181492323)) (node (lf 774702701744422923) (lf 972858889278570516) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 11074084997) (lf 112157702848523) (lf 7305658340891777351716) (lf 11074084997)) (node (lf 125905692565667) (lf 8412535051706494795828) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284410613892) (lf 981896876067078220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584202800) (lf 1130525565414785092) (lf 7584202800) (lf 7584202800))) (node (node (lf 1695903) (lf 9150395792063801491480) (lf 891820490707484740) (lf 1695903)) (node (lf 26941055131661) (lf 8486340043499488362550) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1035947768177016922) (lf 5302214727) (lf 5302214727)) (node (lf 7919747134) (lf 765686707604766728) (lf 7919747134) (lf 7919747134))) (node (node (lf 7822230218758660702340) (lf 1116976278525575192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 864793390150582330) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007636) (lf 137998105034764) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195179) (lf 828755799320117260) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 8412535047308448284716) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 1026926275271098432) (lf 34088820228122) (lf 34088820228122)) (node (lf 15906676901) (lf 134702523777060) (lf 15906676901) (lf 15906676901)) (node (lf 774704900767711243) (lf 7305649325995941199894) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1368199) (lf 16643981323) (lf 7969876235535350530084) (lf 1368199)) (node (lf 10847144912192639614982) (lf 918833285130944564) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 126458065109076) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 7231754255613330292744) (lf 2023603) (lf 2023603))) (node (node (lf 11879456905) (lf 7822284261949826400280) (lf 972885277557686334) (lf 11879456905)) (node (lf 1062944631225090188) (lf 1008906378532159542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510190665) (lf 1117018059967381604) (lf 6510190665) (lf 6510190665)) (node (lf 3178761) (lf 909801896486092808) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 819740901202378780) (lf 1253401) (lf 1253401)) (node (lf 1098977826827436180) (lf 8265096210403906191418) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 120410684874907) (lf 1130512368053829652) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227975) (lf 999876089398935564) (lf 3227975) (lf 3227975))) (node (node (lf 4228128799) (lf 9150449846254446313516) (lf 4228128799) (lf 4228128799)) (node (lf 4228341791) (lf 1117004865827602504) (lf 4228341791) (lf 4228341791)) (node (lf 16040911015) (lf 134702523793446) (lf 16040911015) (lf 16040911015)) (node (lf 11543830572) (lf 891795194289569814) (lf 11543830572) (lf 11543830572))))) (node (node (node (node (lf 1138821) (lf 12214951990) (lf 101165405028378) (lf 1138821)) (node (lf 87046201075363972919820304) (lf 119858310889516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570650179) (lf 123152416637000) (lf 5570650179) (lf 5570650179)) (node (lf 60480320979018) (lf 134702523875376) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000833945388945089052676) (lf 6715317487938654404632) (lf 828759099868315690) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 9150539922645040398388) (lf 12416589989) (lf 12416589989)) (node (lf 120410416455883) (lf 1117009263874359380) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130743) (lf 7969669054559328321544) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 918817894384107544) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (node (lf 48384216547396) (lf 1130500272620437512) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227925) (lf 666609714825691148) (lf 3227925) (lf 3227925))) (node (node (lf 972861642219094152) (lf 8043735265026314502172) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719541) (lf 1116994970223247418) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338081) (lf 1130493676758532122) (lf 6510338081) (lf 6510338081)) (node (lf 3219847) (lf 891794094777696276) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 12885426187) (lf 108863999754272) (lf 872488965)) (node (lf 15235113123) (lf 9150593961442522431532) (lf 15235113123) (lf 15235113123)) (node (lf 55531042054213) (lf 8412670172889455689804) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960551) (lf 138003206307928) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187979) (lf 7822194189957278826520) (lf 972874282441359408) (lf 1187979)) (node (lf 90068884532267570048622602) (lf 8486529193584326639668) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 136354743648356) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 6272631650169745866760) (lf 2056411) (lf 2056411))) (node (node (lf 99516339658901) (lf 8486484142194890063896) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466419) (lf 1026920777712959542) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1130484879725854732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326241) (lf 8191048000041778364428) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 1116978477548781596) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526425) (lf 119859653066816) (lf 12953526425) (lf 12953526425)) (node (lf 15369789635) (lf 16845832224) (lf 15369789635) (lf 15369789635)) (node (lf 864774700399067160) (lf 8191246162823429537812) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 13221601413) (lf 14630838362) (lf 7969786163542802956324) (lf 13221601413)) (node (lf 15369347237) (lf 7084387492795500675124) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964839556) (lf 9150593979034708475980) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811091) (lf 1130525565549002822) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 7822239225953552613400) (lf 1071964475802632260) (lf 1140957193)) (node (lf 26391299309580) (lf 864791188845625398) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449731143) (lf 1117012562409291866) (lf 7449731143) (lf 7449731143)) (node (lf 17249018049) (lf 7305703361494888349704) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 6715425576528734748700) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 12482838586) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007576) (lf 1130534357749841932) (lf 136354476007576) (lf 136354476007576)) (node (lf 3211569) (lf 7305703363693911605260) (lf 3211569) (lf 3211569))) (node (node (lf 17594132414476) (lf 7084387488397454164012) (lf 17594132414476) (lf 17594132414476)) (node (lf 137451504287898) (lf 1035933474928508992) (lf 137451504287898) (lf 137451504287898)) (node (lf 61029808365607) (lf 1130511269615927332) (lf 61029808365607) (lf 61029808365607)) (node (lf 864776894657298443) (lf 7969741119849947774998) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 79791760533807327459983364) (lf 123152416636939) (lf 828759099599880230) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 98963160629300) (lf 15503515811) (lf 15503515811)) (node (lf 5973286983) (lf 8265123246295321624660) (lf 5973286983) (lf 5973286983)) (node (lf 1859795) (lf 5534689829625983565832) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 864774698452910104) (lf 972886377069330494) (lf 1812111379)) (node (lf 3288719399) (lf 1116992771199664182) (lf 3288719399) (lf 3288719399)) (node (lf 12396644405983100600336) (lf 136347495825514) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3293449) (lf 7305793433487435923464) (lf 3293449) (lf 3293449))) (node (node (lf 18143619768329) (lf 8043618171436002656284) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 119859250413626) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020317460381850) (lf 1130488178931875862) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162443) (lf 8781623033578455236620) (lf 3162443) (lf 3162443))) (node (node (lf 6375596059) (lf 981879282807144492) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 1035944469373550664) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1130511269750145062) (lf 131407143526599) (lf 131407143526599)) (node (lf 94567328989228) (lf 7305793441184017317910) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 155653) (lf 837768496066019380) (lf 738675003700281370) (lf 155653)) (node (lf 14966579355) (lf 112161729380396) (lf 14966579355) (lf 14966579355)) (node (lf 12953518256) (lf 15033172040) (lf 12953518256) (lf 12953518256)) (node (lf 131407143297191) (lf 1130525563401519142) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 1117015862219309152) (lf 909828290939273254) (lf 106507)) (node (lf 8486322024707295297670) (lf 8265060178308352278580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 8412724220483030745172) (lf 48933166948361) (lf 48933166948361)) (node (lf 2007269) (lf 7305577260705321746440) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 10201137176) (lf 1071975465952673854) (lf 5570224147)) (node (lf 7449468971) (lf 918834387058524214) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103464381204840456) (lf 6107603027) (lf 6107603027)) (node (lf 3260685) (lf 8191246156226359771144) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 8043645193033766928412) (lf 48929945329673) (lf 48929945329673)) (node (lf 531458844581576742) (lf 8486484160886587736122) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 12913153249393756454942) (lf 1130496975025029142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211601) (lf 7969669061156398088212) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204359) (lf 12483387450) (lf 999883785980330010) (lf 1204359)) (node (lf 2885984291) (lf 11543642156) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 125351842578504) (lf 15235326147) (lf 15235326147)) (node (lf 15906676909) (lf 1130512369932877872) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 85772107743256) (lf 882798990016888874) (lf 112710479093893)) (node (lf 1351817) (lf 12080463924) (lf 1351817) (lf 1351817)) (node (lf 981897982156300426) (lf 14630600794) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991350) (lf 7305604282303086018568) (lf 991350) (lf 991350))) (node (node (lf 46732801155093) (lf 8486457120597125791768) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 136351656640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307530437) (lf 1130511267736879112) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326231) (lf 8191020978444014092300) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 119857237147676) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719513) (lf 1116998268757803072) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101313240) (lf 137999044558874) (lf 15101313240) (lf 15101313240)) (node (lf 123154362793995) (lf 101165002375188) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 2483134469) (lf 105560632983563) (lf 108856349278240) (lf 2483134469)) (node (lf 55528894275589) (lf 1116987273641852972) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 119860458373196) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040902862) (lf 138001863180350) (lf 16040902862) (lf 16040902862))) (node (node (lf 1302667) (lf 9150359763266782461976) (lf 8781650074967428808752) (lf 1302667)) (node (lf 6862972516324592599178) (lf 1116991671688364084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062962225558880396) (lf 16643981418) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007277) (lf 7453223270889304653832) (lf 2007277) (lf 2007277))) (node (node (lf 99516339626117) (lf 1008889886931681304) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 1116992771199991862) (lf 3959873587) (lf 3959873587)) (node (lf 53332287234073) (lf 1130493675819008012) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 891789696731185164) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 810742498443296812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 12885819456) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 138003608223776) (lf 1876069) (lf 1876069)) (node (lf 981868287690473483) (lf 7305604289999667413014) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 1105927) (lf 15301959780) (lf 999900283352629284) (lf 1105927)) (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 1035940071595622476) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056437) (lf 1130534363252768862) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 819738702581776408) (lf 972888582535184458) (lf 3288473609)) (node (lf 95119232770189) (lf 8486367065097252634678) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1035951067114553440) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 891813890416492552) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 8486313007608072929308) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140413874196) (lf 7822338323837052616762) (lf 29140413874196) (lf 29140413874196)) (node (lf 50033349713947) (lf 1130493676355878932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 909828289194442764) (lf 3277119) (lf 3277119))) (node (node (lf 10537353364) (lf 9150422824656682041388) (lf 10537353364) (lf 10537353364)) (node (lf 4362592315) (lf 954875276826345544) (lf 4362592315) (lf 4362592315)) (node (lf 65427854647335) (lf 1103503965503078436) (lf 65427854647335) (lf 65427854647335)) (node (lf 981870490002604060) (lf 101165136592918) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 286731) (lf 954862086109429812) (lf 101165404782618) (lf 286731)) (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441873584) (lf 917576) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892581) (lf 138001058709546) (lf 1892581) (lf 1892581))) (node (node (lf 1155211) (lf 136348502524010) (lf 882796790993633318) (lf 1155211)) (node (lf 1368229) (lf 9150503893848021368884) (lf 1368229) (lf 1368229)) (node (lf 58829979623499) (lf 9150593983432754987092) (lf 58829979623499) (lf 58829979623499)) (node (lf 991351) (lf 6051207670890045292552) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 83569997840408) (lf 7969903274725300846660) (lf 10403094675)) (node (lf 11879702699) (lf 8265096208204882935862) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 137997836353544) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 101715094462601) (lf 9150449837458353291292) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 1008908578629353530) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008928926708908190) (lf 137998776123414) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244383) (lf 828747003763834900) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335435) (lf 102261695397895) (lf 101166210138144) (lf 1335435)) (node (lf 11208532131) (lf 8486484153190006341676) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1117019159478976584) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7526974222789667537028) (lf 702645111867277336) (lf 882806693846089776) (lf 7526974222789667537028)) (node (lf 1515657) (lf 8412697181293080428596) (lf 1515657) (lf 1515657)) (node (lf 5167996997) (lf 126458870415456) (lf 5167996997) (lf 5167996997)) (node (lf 16712130777) (lf 101164196823048) (lf 16712130777) (lf 16712130777))) (node (node (lf 83418980732527781374738436) (lf 119856968712216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 981884781439172662) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1098997070630109380) (lf 1130514566271811592) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277083) (lf 7305586270103599759372) (lf 3277083) (lf 3277083))) (node (node (lf 85231410240267290920763402) (lf 981870488190664732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297241) (lf 918839884616663104) (lf 136901614297241) (lf 136901614297241)) (node (lf 6913040483) (lf 1130525562596212762) (lf 6913040483) (lf 6913040483)) (node (lf 702645113813434392) (lf 999900282278887444) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 4630814725) (lf 123151745351691) (lf 972886377069330464) (lf 4630814725)) (node (lf 11611185315) (lf 100067638165556) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 13691125836) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 138004682096702) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 8412526029114077249560) (lf 118759604551742) (lf 1433735)) (node (lf 837765199679471754) (lf 102266795671606) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647239) (lf 8486529214475047567450) (lf 647239) (lf 647239)) (node (lf 7986733119) (lf 7305658325498614562824) (lf 7986733119) (lf 7986733119))) (node (node (lf 6641530511650192507012) (lf 1026904285441196056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 8043645209526441345082) (lf 12550840499) (lf 12550840499)) (node (lf 123709622493337) (lf 1103478675124649996) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309863) (lf 828753600296828940) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 9150566950839874437184) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778552356) (lf 1130496975964553252) (lf 6778552356) (lf 6778552356)) (node (lf 83572212711448) (lf 891795194289324054) (lf 83572212711448) (lf 83572212711448)))) (node (node (node (lf 581639) (lf 1106032) (lf 972867685371592740) (lf 581639)) (node (lf 1368103) (lf 864790091615698996) (lf 1368103) (lf 1368103)) (node (lf 1035941177349128326) (lf 119860995244116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2056439) (lf 630578716770140168) (lf 2056439) (lf 2056439))) (node (node (lf 401425) (lf 102264782405656) (lf 1071978769453793374) (lf 401425)) (node (lf 792728653582860428) (lf 954863182198407222) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6510207049) (lf 1035953265735155812) (lf 6510207049) (lf 6510207049)) (node (lf 3293443) (lf 1071957875511640072) (lf 3293443) (lf 3293443))) (node (node (lf 819738705199775878) (lf 7084369465202851627036) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973625493) (lf 918836585679126586) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033282596890) (lf 1130500273425743892) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227973) (lf 882782497342472204) (lf 3227973) (lf 3227973))) (node (node (lf 1302559) (lf 8412580083304722071596) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 1035940071326974024) (lf 4362592287) (lf 4362592287)) (node (lf 15504007367) (lf 1130496976098770982) (lf 15504007367) (lf 15504007367)) (node (lf 810742494416699403) (lf 972878684648833046) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 548899) (lf 98963563118603) (lf 828753601236353050) (lf 548899)) (node (lf 53330676293657) (lf 954857686116761644) (lf 53330676293657) (lf 53330676293657)) (node (lf 5570601027) (lf 119854284357704) (lf 5570601027) (lf 5570601027)) (node (lf 61030076801099) (lf 1130514568553513002) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 136347495825419) (lf 7969876236634862157862) (lf 1155085)) (node (lf 12416508041) (lf 8486457135990288580660) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 1035944469642133588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974903) (lf 7231799291609604079624) (lf 974903) (lf 974903))) (node (node (lf 12013723795) (lf 8265060162915189489688) (lf 8781560015069509140550) (lf 12013723795)) (node (lf 16040452267) (lf 954863184077553718) (lf 16040452267) (lf 16040452267)) (node (lf 981901281160872082) (lf 1130494775062216712) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 119309428007061) (lf 1116978477548503068) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076626847213796245654) (lf 1035930176393625658) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177917086) (lf 1130525562327777302) (lf 122610177917086) (lf 122610177917086)) (node (lf 3285391) (lf 765693303332274196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597603) (lf 1116994970222804999) (lf 972874282441244704) (lf 1597603)) (node (lf 11476983971) (lf 8412724198492798189612) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 116561923440716) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584211047) (lf 138001998348358) (lf 7584211047) (lf 7584211047))) (node (node (lf 385055) (lf 6715389545532692463640) (lf 1071957878195994672) (lf 385055)) (node (lf 58827831877675) (lf 1008905279691817012) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336164282380) (lf 126459138850916) (lf 42336164282380) (lf 42336164282380)) (node (lf 141303956054201) (lf 909801896485847048) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670547) (lf 10201464856) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 1008906379606097974) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1103512759717183496) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 693631312589963276) (lf 3211553) (lf 3211553))) (node (node (lf 102815008792731) (lf 9150593952646429409308) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 8412670166292385923136) (lf 12416622745) (lf 12416622745)) (node (lf 7181459523) (lf 138000118136864) (lf 7181459523) (lf 7181459523)) (node (lf 810731504870522904) (lf 999880487445446676) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 13221568645) (lf 1117004867103031372) (lf 828755800930730020) (lf 13221568645)) (node (lf 125906229436579) (lf 819754095341912116) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 9150566957436944203852) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974947) (lf 1130534361507938372) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 6863008534118911098904) (lf 909834889216999492) (lf 1695919)) (node (lf 24741897609229) (lf 837769593363054646) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1035947768579670106) (lf 6375989323) (lf 6375989323)) (node (lf 7919616062) (lf 7231889363602151653384) (lf 7919616062) (lf 7919616062))) (node (node (lf 7822230220957683957892) (lf 6641602571436743295004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 864793390553235514) (lf 12282388643) (lf 12282388643)) (node (lf 123159866671256) (lf 1130512367516958732) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244331) (lf 765688906628022284) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 819749697295401004) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 1026926275673751616) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369543845) (lf 138001058660388) (lf 15369543845) (lf 15369543845)) (node (lf 810733703893778460) (lf 7969732112650693017622) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1630343) (lf 16644137080) (lf 7969885242734605287460) (lf 1630343)) (node (lf 10847144912193109417990) (lf 954862082686779444) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899528773) (lf 14227947604) (lf 4899528773) (lf 4899528773)) (node (lf 2056419) (lf 7305541231908302716936) (lf 2056419) (lf 2056419))) (node (node (lf 96766755176584) (lf 105563317338136) (lf 999906875724562494) (lf 96766755176584)) (node (lf 1062946280693858444) (lf 1026920777310076982) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583932489) (lf 1117018059967430756) (lf 7583932489) (lf 7583932489)) (node (lf 3211529) (lf 972852292208803848) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768341) (lf 9150404801462079504412) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296204436) (lf 8412670162993851039802) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1126021967331868874) (lf 1130514567077117972) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260743) (lf 1071933684510605324) (lf 3260743) (lf 3260743))) (node (node (lf 6375612447) (lf 918828887084433452) (lf 6375612447) (lf 6375612447)) (node (lf 4228309023) (lf 14227767368) (lf 4228309023) (lf 4228309023)) (node (lf 16577781959) (lf 138001058676774) (lf 16577781959) (lf 16577781959)) (node (lf 11543863340) (lf 909809593067487254) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 1204357) (lf 1116992772475125814) (lf 891813891624452122) (lf 1204357)) (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 6644392003) (lf 123152819290184) (lf 6644392003) (lf 6644392003)) (node (lf 60480320978986) (lf 138001058758704) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 81000834017446539126980612) (lf 6862891440528599253016) (lf 7969786166841337839658) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 119858847760436) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 1117009263874408532) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 9150503878454858579992) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 125356540198966) (lf 35737416622125) (lf 35737416622125)) (node (lf 48384216547348) (lf 134702523547656) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 972878684850667668) (lf 8412670146501176623132) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639157) (lf 918839882200711232) (lf 12416639157) (lf 12416639157)) (node (lf 6510288929) (lf 1130494776270176282) (lf 6510288929) (lf 6510288929)) (node (lf 105562176487435) (lf 972858889278324756) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 1409359877) (lf 1026926274868150283) (lf 118759604551712) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 1026915280557473836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 8486457149184428113996) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076833871) (lf 134705074077790) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 94568200896536) (lf 7305793455477668479024) (lf 1187975)) (node (lf 90068884532267569981440010) (lf 1026919678603984948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 15435907174) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 828752500516749320) (lf 2056379) (lf 2056379))) (node (node (lf 117108525703317) (lf 981868289167409176) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421747) (lf 1026920778115612726) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865737) (lf 1130485979237498892) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178789) (lf 8781343810401557757964) (lf 3178789) (lf 3178789))) (node (node (lf 120409073885339) (lf 1116978477548830748) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 123158187999296) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 16844832800) (lf 15369789603) (lf 15369789603)) (node (lf 918817895927611416) (lf 7969903248337021779988) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 11074183301) (lf 14630469643) (lf 101166076117028) (lf 11074183301)) (node (lf 12148056197) (lf 8043618184630142189620) (lf 12148056197) (lf 12148056197)) (node (lf 1630279) (lf 8486529206778466173004) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 1130534361642156102) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 100065759117336) (lf 909835988728627270) (lf 2214731789)) (node (lf 24741830492172) (lf 7822284278442500816950) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449862223) (lf 8486529217773582450784) (lf 7449862223) (lf 7449862223)) (node (lf 17248821441) (lf 7453277314084833198088) (lf 17248821441) (lf 17248821441))) (node (node (lf 84022336846697872777953286) (lf 7084360458003596869660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6863008549520194945170) (lf 981886979388538938) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1117015867454554264) (lf 1130485979774369812) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244337) (lf 7969786150348663422988) (lf 3244337) (lf 3244337))) (node (node (lf 15944663597068) (lf 7822257251347178405932) (lf 15944663597068) (lf 15944663597068)) (node (lf 137451504222362) (lf 9150620994035402981440) (lf 137451504222362) (lf 137451504222362)) (node (lf 56631493189671) (lf 1103490771363348516) (lf 56631493189671) (lf 56631493189671)) (node (lf 918820090991050763) (lf 765694404186161174) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 9740205138888510980100) (lf 123152819290119) (lf 7305703377987562766374) (lf 9740205138888510980100)) (node (lf 12282355879) (lf 98963563282484) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 8486484175180238897236) (lf 4899528713) (lf 4899528713)) (node (lf 1859763) (lf 5682263782215928414216) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 864774698855563288) (lf 999907975236206654) (lf 3422724115)) (node (lf 4228259887) (lf 7822338321638029361206) (lf 4228259887) (lf 4228259887)) (node (lf 12396716463577138528272) (lf 1103458883646619656) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3326217) (lf 7453367386077380771848) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233367) (lf 9150422815860589019164) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638307581975) (lf 123157785346106) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 137998775877654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195211) (lf 675621310113693716) (lf 3195211) (lf 3195211))) (node (node (lf 4228112407) (lf 1008900880974020652) (lf 4228112407) (lf 4228112407)) (node (lf 4362584112) (lf 116555346772040) (lf 4362584112) (lf 4362584112)) (node (lf 131407143526567) (lf 1103490771497566246) (lf 131407143526567) (lf 131407143526567)) (node (lf 94565516541963) (lf 7453376400973216923670) (lf 94565516541963) (lf 94565516541963)))))) (node (node (node (node (node (lf 286725) (lf 864790088797028363) (lf 747682203089240090) (lf 286725)) (node (lf 14966579351) (lf 8043699245025388494892) (lf 14966579351) (lf 14966579351)) (node (lf 140750441873584) (lf 15301640264) (lf 140750441873584) (lf 140750441873584)) (node (lf 135805189808295) (lf 1103512761730449446) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 221195) (lf 125351439925259) (lf 972878685722574886) (lf 221195)) (node (lf 11879637157) (lf 8412634130898297126964) (lf 11879637157) (lf 11879637157)) (node (lf 5973286921) (lf 8486511196778003169364) (lf 5973286921) (lf 5973286921)) (node (lf 2007253) (lf 7969660047360073564168) (lf 2007253) (lf 2007253))) (node (node (lf 3422773267) (lf 1008889885857742872) (lf 1071978764487606334) (lf 3422773267)) (node (lf 4228243495) (lf 9150503894947532996662) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 1130485978969063432) (lf 6107586627) (lf 6107586627)) (node (lf 3293453) (lf 8781541966586139164680) (lf 3293453) (lf 3293453))) (node (node (lf 48930482233353) (lf 8412580074508629049372) (lf 48930482233353) (lf 48930482233353)) (node (lf 531458844581576726) (lf 981886980462428218) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123710025195727) (lf 1130500273559961622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244369) (lf 6051225691885624573972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335431) (lf 981886982677020730) (lf 7305793443383040573466) (lf 1335431)) (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1117018059967332424) (lf 13624729795) (lf 13624729795)) (node (lf 15906480301) (lf 1130514568956166192) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 8043483061248158040088) (lf 972870983906476074) (lf 112711552835717)) (node (lf 12416589961) (lf 12080513076) (lf 12416589961) (lf 12416589961)) (node (lf 981896882577490058) (lf 14630649946) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121139288) (lf 738665108095631368) (lf 8121139288) (lf 8121139288))) (node (node (lf 29139004465157) (lf 954846691000483864) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530389) (lf 1103490769484300296) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 50031738724379) (lf 123155772080156) (lf 50031738724379) (lf 50031738724379)) (node (lf 136902151184567) (lf 7822338327135587500096) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589668568) (lf 1130511268944838682) (lf 140752589668568) (lf 140752589668568)) (node (lf 126452897726475) (lf 882806691967041556) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 4630618117) (lf 1105992) (lf 118753161887776) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 6863008549512073887796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 123158993305676) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040902830) (lf 138001997414462) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433739) (lf 6715425574329711493144) (lf 107764488110142) (lf 1433739)) (node (lf 783720904639398026) (lf 7084387493895012302902) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 129756131000460) (lf 16643981424) (lf 129756131000460) (lf 129756131000460)) (node (lf 140754267570412) (lf 7969732104954111623176) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 117108525670533) (lf 9150593950447406153752) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840803) (lf 864793387868880954) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769369) (lf 1103473177566429196) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 972854491231813644) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539944263818) (lf 9150395803058917769260) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576115755) (lf 136352327729216) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778798148) (lf 138004682096672) (lf 6778798148) (lf 6778798148)) (node (lf 981868290979348504) (lf 747680004065984534) (lf 981868290979348504) (lf 981868290979348504)))) (node (node (node (lf 73735) (lf 15435874315) (lf 1071957877390688292) (lf 73735)) (node (lf 125905692565637) (lf 8043645206227906461748) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 1035940071998275660) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007267) (lf 5460866824533992112136) (lf 2007267) (lf 2007267))) (node (node (lf 139273) (lf 9150404799263056248856) (lf 999910180299456586) (lf 139273)) (node (lf 130303739125901) (lf 864791191127326774) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 123152819372128) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 909828288926007304) (lf 3227907) (lf 3227907))) (node (node (lf 100615985504407) (lf 810733702350274588) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557064724) (lf 8043699252721969889338) (lf 3557064724) (lf 3557064724)) (node (lf 51683154083914) (lf 1130494775867523092) (lf 51683154083914) (lf 51683154083914)) (node (lf 3350935) (lf 972878683977744396) (lf 3350935) (lf 3350935))) (node (node (lf 10537353356) (lf 7822284272944942678060) (lf 10537353356) (lf 10537353356)) (node (lf 35738356211759) (lf 13690830920) (lf 35738356211759) (lf 35738356211759)) (node (lf 531485236082262086) (lf 1130525563267301412) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 85769020735499) (lf 882806692101259286) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 548875) (lf 954862082686615563) (lf 84666556350490) (lf 548875)) (node (lf 35736342732825) (lf 8043735273822407524396) (lf 35736342732825) (lf 35736342732825)) (node (lf 1597507) (lf 16643981384) (lf 1597507) (lf 1597507)) (node (lf 2040039) (lf 138000118300714) (lf 2040039) (lf 2040039))) (node (node (lf 1269899) (lf 136347495776267) (lf 891803990382592038) (lf 1269899)) (node (lf 12416589991) (lf 116560312827956) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 8486529211176512684116) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 6124994647185017716744) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 83570400493592) (lf 8781623064364780814404) (lf 12013707411)) (node (lf 11879702695) (lf 8412670160794827784246) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 666609712812425228) (lf 3244303) (lf 3244303))) (node (node (lf 119307280507017) (lf 954848888547246108) (lf 119307280507017) (lf 119307280507017)) (node (lf 828762948696850582) (lf 1026922977138868282) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123160269373598) (lf 1130511268676403222) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277151) (lf 693635710636474388) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 102261695397899) (lf 891803990382395424) (lf 1597579)) (node (lf 11476967587) (lf 981879283881033772) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 7517061192) (lf 15235375299) (lf 15235375299)) (node (lf 7584211051) (lf 16845832254) (lf 7584211051) (lf 7584211051))) (node (node (lf 7527046280383705464964) (lf 702645112269930520) (lf 891813893100847152) (lf 7527046280383705464964)) (node (lf 828759099600830600) (lf 8486484157588052852788) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 15033253984) (lf 5167996941) (lf 5167996941)) (node (lf 16712130745) (lf 74770951700488) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 981884781841825846) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109332) (lf 1103500665089097736) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293467) (lf 693631310576697356) (lf 3293467) (lf 3293467))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 9150503900445091135552) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 1130534358689366042) (lf 7181475939) (lf 7181475939)) (node (lf 702645106632753163) (lf 1071957876316946452) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 9463472261) (lf 13690830859) (lf 999907975236206624) (lf 9463472261)) (node (lf 12148056227) (lf 8043600170231632674868) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 136353133035596) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407076245678) (lf 1130512371275055172) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695879) (lf 8486313005409049673752) (lf 122058139484222) (lf 1695879)) (node (lf 1417261) (lf 8043618185729653817398) (lf 1417261) (lf 1417261)) (node (lf 778319) (lf 1026940568922259546) (lf 778319) (lf 778319)) (node (lf 7449862207) (lf 7453232278088559411208) (lf 7449862207) (lf 7449862207))) (node (node (lf 7822122132367603810436) (lf 9150611964845915668504) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 8412580091001303466042) (lf 12148170915) (lf 12148170915)) (node (lf 136903762026649) (lf 1130500272888872972) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326247) (lf 7305658327697637818380) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 8043600165833586163756) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293674) (lf 8412724209487914467392) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789637) (lf 1103478676735262756) (lf 15369789637) (lf 15369789637)) (node (lf 83571944325144) (lf 972859988789952534) (lf 83571944325144) (lf 83571944325144)))) (node (node (node (lf 1122439) (lf 917515) (lf 1071946878650138660) (lf 1122439)) (node (lf 10846928735012479320070) (lf 864790092018352180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126457193447558) (lf 123159530176596) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023651) (lf 828739306377019400) (lf 2023651) (lf 2023651))) (node (node (lf 9731940489) (lf 8486340027006813945880) (lf 891820483057057854) (lf 9731940489)) (node (lf 1062946280693907620) (lf 12214403126) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7583948873) (lf 1035953266137808996) (lf 7583948873) (lf 7583948873)) (node (lf 3318163) (lf 882780298319216648) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809030) (lf 7822239228152575868956) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098979476296319140) (lf 9150503897146556252218) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245066907) (lf 137998641905684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162439) (lf 909804095509348364) (lf 3162439) (lf 3162439))) (node (node (lf 2214846491) (lf 864785693569187884) (lf 2214846491) (lf 2214846491)) (node (lf 34638576148527) (lf 112157300195400) (lf 34638576148527) (lf 34638576148527)) (node (lf 16577847527) (lf 1103478676869480486) (lf 16577847527) (lf 16577847527)) (node (lf 819749693805658123) (lf 999900282413105174) (lf 819749693805658123) (lf 819749693805658123))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769595577647158) (lf 7305658335394219212826) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 954857686519414828) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 1117012562409111624) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 136348770959472) (lf 7453376409769309945894) (lf 42334217805837)) (node (lf 1515687) (lf 954862084163272756) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385855918090) (lf 1035944470044786772) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7986798647) (lf 7305586267904576503816) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 8412634115505134338072) (lf 8191327255104513048646) (lf 14161207443)) (node (lf 16040452263) (lf 9150539923744552026166) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1130496974085505032) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 119309428007049) (lf 9150503880653881835548) (lf 119309428007049) (lf 119309428007049)) (node (lf 1107986675685179542) (lf 102262098444346) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 101165002129428) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 1116994971498381370) (lf 12348538912) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 1008900881645305900) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 8043735291414593568844) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856897071) (lf 138002266783818) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 6862963498122637312024) (lf 882802288551772208) (lf 647199)) (node (lf 90067113590792198824411146) (lf 1008905280094470196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 15301689444) (lf 130305886871749) (lf 130305886871749)) (node (lf 16711884985) (lf 972852292208558088) (lf 16711884985) (lf 16711884985))) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 9150593966940080570422) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1130534357481406472) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 9150611967044938924060) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 954868681233039424) (lf 16711622837) (lf 16711622837)) (node (lf 7181459491) (lf 138000520839200) (lf 7181459491) (lf 7181459491)) (node (lf 819738704393715736) (lf 7305793440084505690132) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 10000375941) (lf 1008922871206674439) (lf 7969759141945038684196) (lf 10000375941)) (node (lf 12148121765) (lf 819754095744565300) (lf 12148121765) (lf 12148121765)) (node (lf 1026937276495052932) (lf 8486511192379956658252) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974931) (lf 1130514570432561222) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 7084369463003828371480) (lf 972885284000301124) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 837769593765707830) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 119854284488794) (lf 7449731147) (lf 7449731147)) (node (lf 7382745150) (lf 828759097586614280) (lf 7382745150) (lf 7382745150))) (node (node (lf 7822230220957885309060) (lf 7822194192156302082076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 9150449853951027707962) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454554264) (lf 1130514566540247052) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309867) (lf 7969759128750899150860) (lf 3309867) (lf 3309867))) (node (node (lf 144131132739452940) (lf 819749697698054188) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 102816351084699) (lf 9150611986836148224064) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074083391570215076) (lf 137999715647524) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 810733698323546123) (lf 828753600967917590) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1122313) (lf 119856096477274) (lf 8191246171619522560036) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 12080185396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 14227996756) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 7453115184498247565320) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 8043645190834743672856) (lf 1071964470836232254) (lf 1204243)) (node (lf 1433647) (lf 100062672257078) (lf 1433647) (lf 1433647)) (node (lf 7584096333) (lf 1117019159479009382) (lf 7584096333) (lf 7584096333)) (node (lf 3227913) (lf 999873890375680008) (lf 3227913) (lf 3227913))) (node (node (lf 13745439023113) (lf 7084387479601361141788) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 954865383100809274) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 1130525562193559572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3293511) (lf 7969876222341210996748) (lf 3293511) (lf 3293511))) (node (node (lf 2080595991) (lf 954857684640268332) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 981901273039798344) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577781927) (lf 137999849865254) (lf 16577781927) (lf 16577781927)) (node (lf 1008900880973791243) (lf 972859988790198294) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1335429) (lf 864793387331960843) (lf 972878684917268506) (lf 1335429)) (node (lf 87046201075363972785569808) (lf 125355869110316) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13356277955) (lf 1117015860944044104) (lf 13356277955) (lf 13356277955)) (node (lf 60480320782378) (lf 138000520953904) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 95118293082253) (lf 7084252369413516525592) (lf 972878685991010346) (lf 95118293082253)) (node (lf 1450149) (lf 123157382692916) (lf 1450149) (lf 1450149)) (node (lf 120410416439491) (lf 123159932829786) (lf 120410416439491) (lf 120410416439491)) (node (lf 136356019617974) (lf 8781325793804024987656) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 29139004465171) (lf 116558433779736) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 126456051843126) (lf 62126769446959) (lf 62126769446959)) (node (lf 396363501956268052) (lf 138001058430984) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 972878684850667656) (lf 8486457122796149047324) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 101717107974297) (lf 954868679756546112) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332622901280) (lf 1130496975293464602) (lf 53332622901280) (lf 53332622901280)) (node (lf 9060286475) (lf 828752501322055700) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 2483101701) (lf 105560230330375) (lf 122058139484192) (lf 2483101701)) (node (lf 1351717) (lf 9150611975841031946284) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 954875278302806092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449960527) (lf 138003608961118) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302673) (lf 8043555118842196099096) (lf 7969876242132420296752) (lf 1302673)) (node (lf 102816082665643) (lf 1035926877858742324) (lf 102816082665643) (lf 102816082665643)) (node (lf 129756131049668) (lf 15435956326) (lf 129756131049668) (lf 129756131049668)) (node (lf 2105595) (lf 738665109840494600) (lf 2105595) (lf 2105595))) (node (node (lf 99516071190661) (lf 9150566928849641881624) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 9150611981338590085174) (lf 3959857203) (lf 3959857203)) (node (lf 48933972287513) (lf 1130488178260787212) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 765688905285763084) (lf 3195173) (lf 3195173))) (node (node (lf 120409073901723) (lf 6715425585324827770924) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184537) (lf 125357211287616) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504007363) (lf 138001863180320) (lf 15504007363) (lf 15504007363)) (node (lf 954846692946640920) (lf 693636808134836246) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 882806693040783396) (lf 13221666949)) (node (lf 15369412773) (lf 8412553066105004310580) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 1026932872340865100) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 1130525565817438282) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 8043600154838469885976) (lf 972886383511928902) (lf 3288473613)) (node (lf 26391299260428) (lf 105565330604086) (lf 26391299260428) (lf 26391299260428)) (node (lf 13893198023) (lf 1026943867457142880) (lf 13893198023) (lf 13893198023)) (node (lf 141303889002688) (lf 7969786148149640167432) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10256524826167014998022) (lf 7822230220953321111580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 1008908577555415098) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1130488178797658132) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 101164465504268) (lf 3260721) (lf 3260721))) (node (node (lf 17594132365324) (lf 8043618180232095678508) (lf 17594132365324) (lf 17594132365324)) (node (lf 1126002723126591642) (lf 105560633327680) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 65428391780423) (lf 1130512369127571492) (lf 65428391780423) (lf 65428391780423)) (node (lf 954848891969896476) (lf 828759098526138390) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9740205143287027277830) (lf 123154362925152) (lf 101166210334758) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 1116991671688036404) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964745) (lf 981901274113589332) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 666607513789169672) (lf 1728691) (lf 1728691))) (node (node (lf 5570207763) (lf 9150449835259330035736) (lf 1071965570347876414) (lf 5570207763)) (node (lf 7449485359) (lf 112162400469046) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473472877428752) (lf 1130480481410842632) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 3178765) (lf 7969876220142187741192) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 864776895194464284) (lf 48929945346057) (lf 48929945346057)) (node (lf 65425170161703) (lf 125356808634426) (lf 65425170161703) (lf 65425170161703)) (node (lf 1826911) (lf 1103472078725873686) (lf 1826911) (lf 1826911)) (node (lf 3244363) (lf 828744804740546580) (lf 3244363) (lf 3244363))) (node (node (lf 6375596055) (lf 94565114118188) (lf 6375596055) (lf 6375596055)) (node (lf 4362584096) (lf 116555749425224) (lf 4362584096) (lf 4362584096)) (node (lf 127008828350631) (lf 1130512369261789222) (lf 127008828350631) (lf 127008828350631)) (node (lf 1116987274648551468) (lf 7969885235038023893014) (lf 1116987274648551468) (lf 1116987274648551468)))))))
set_option maxRecDepth 524288 in
private def p37731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2401a823501aa0bdc1868315095236746d08daf1b5601ac137808b09ae1d343c8871301da0fcc05c52a185260e421a4c34925424a8e1518da2a543366c1688da1253f0aa46d1434987e20f9438c86790cda1afc1a4929d8726102457343498e321afc1a48ae723530aa420543498cf219b4159c29707310a1e1e883d306920d1419f82b3050e0b3c6d28d210e3236348d48d53253235bc6de81750e3236346de81f1253235bc034815d0e3a1c843cc87950e2e1d2c94e91ad009237dc1458dd6a3530b541698dd7053a387a143cda51b7a1c646c680e302f60a1a38cc20323510a1e94d8067059e01e437986f50f321e6c3a28719235a37dc94e8d5305aa0b4c6eb82871c3d4a7604786bb0d7a4a646b7812b039a071c0e480bf003a02aa94cc08f0d761af494c529b811e1aec35e803b007a354c6b79299821a07840e4529787460ebc52a5295868a0fc41e85293867e0f42948cd9f0c2e36aa947c5050cc144f689e8d08a51b17c4327528b85f20bec6f65289882e005a935c4d909aa49aa943c0ef247d467605f80c5233935966b281751b014a16069864aa5070cfc1b05263a4c635ec0f78d7ca4eb07b46da81ef03e2367c8d48d84a407480c03587110e9602e432082768ea31e643a85261a4ea49846a5528182f601e293fc6bb1c2a457c709527d844e178c13b527b8f2e1d2293ccd851ad2345c93bc17702b949d616b82d31b9949ce39b92718f2e1bda92fc06b24bd49be30b8e00a4db1aec26b84db24d738048af8dfea4d301a405c920902c5499e07680b897b32f6431a8bdaa4cb0a8c177526383e207dc6cc526185a2351292fc03d00f1497670085e31cad496e3cd8700a34b4694194525985a237841518e36a4af1aec6ce8dab0bc6457c6d452558c6a330a929c5df0da9494602c80aaa49f022403582272452493615c874724971e6c3a95207a40e1d22924c06b2451491e272921aa48b07bc0e880b90136490e38587990dfd490606f82d7065148fe046804f015548f635e862f17251b8e01d86ef00fa09c437980150dc61dbc231523b89ae136c72b51ff8ef21bc605c86f10e291bbe3a2874d0dc61bbc379877723fd48e638780b8a46f03b417f86bd0d7647f46cf8e131a2e136c3288cd5172a06a4374c0b90e161c3c37186e90de61dcc8ffd1ff00f948d63cb8772a4670b9416452318e9a1e443bb522f80d601b46ff522d84e248ae11082cca453089c138522781d636da912c41708d1488e2f18462a44300c4166521f8d76135c26d921d9c4e457c71251a9811e46a290dc6bb0b2948668af8e5aa42f1c7c0ae521582024812909c079000a0572900d2010171484604c8327241f1c043adc79b0eb5483690480b8a40b481405c520b8f2e1c7a5edcbdf0c762f6a904c71f240f1e5c38752058e22480e8a9815ca4031c4c19587618dde1d828ffc00908c547f604380891b3d37566ea82d11c1947ee3cc871ca39f01a48e751f980d200fc071817b23ef01e48fac0b92347468c37951f3852e3832396c7950e59376e6ed8d1108f2377a8f8c6bd046a0b328f7c5d908d147068e08744a3db07dc0ae51eb8f321d128f4c79b0e51479e17a91e5845e0b328f1c6bb22be12e472e8e55082211d48ee8e6523c313842ca51df8f321dba8eec4cd00da07ec8edc0b90e1e1ba43b98460a3b31e6c38651d78e6608628eac6bd0d76474e04781c6a33f467c0e8808d1ab5474637186f300f1473e08091cd81721c3c8e5c6e90e3e057a8e4c26f238f1c843ca874aa38b057403c91c38e3a47063cc86f2a37f1cd48dec79b0e3146ee149840ca37303542ca51b78e46089c13791b58dde1d328d9c5af0c3546c63a680b90dde1c4a8d4c6bd0d7646a28d7c08f235146b6113826ea357165473251a98226072a8d3c327234b02e43ac91a38f321c2a8d0c6bb01da0c9c3ac86e30e1602e426584cd2331467e0e681cf03a235e46ad919d80ae02aa8cdc6bb09b213548ccce5d22be39828cbc52b02a5465629a86a2948329048c9c6930da5464612f915ca31f1af435d918d811e072a8c5c4e50b291a3e34786a4a3131a3436951878a861a8a8c2c3370819460e05084c6a303069c0ec517f8d120d2c1b8517d81aa164a8bdc69b0d061b6c1d386b8846708cc01b43b982761a0c1a683b906e145e609e81e4a2ef084c1ff51758d2a1b528b9c687069a050c1b851718d7a0f6c1ee8359058d45be340916d806200cc2e1516b8142079a8b4c313058d459e3118449097d459634a83e90709458e00e803308a545861b5810f029944fe213913ea2bf024c26f84270951457634483af06dd456e085814c87bf1af41ef5159817e030c2c6515789ca081c2c6515580ea11aa8a9c7950e414546236914f8bda17d4340514d869a0dba8a5c0c9019e00da119c23104661a028a4c07509be11aa8a3c1110a29451626584fea2871e643c151418622193289fc09309be128289ecd2d0ac634ca89dc6dd0d8d163e03a841f08d9162e2c780d30b1544e61348255006d1a9e34885470d4d44de2468566a26b0c541645133846a0b12898c48d0c3d19a633b8669225f189c363512d80be07aa895c48d0ad944a6088811b03c9449e34686a4a24b046c0e251238d221a9a890c50d0a1e00da318c6310c6602e288fc34507c20f3a88ec23506260a1288dc32305b1446627a84f918b5) (ReplayFast.packedGroup 6 0x166c28052ff81a60344915c5f30c9d47c606880c50d7a46b4137922b1b0902ce8f8930301664b0607180ed1b6d02ce05982050e3207b403392ff060e471495d817b1ac2371494c8d41010a4c1c3a6879125814c1e06880c50d7a46b4137922b1b69471603392130f221d341378011000e4712981c0b3040a07b406880c500ce1af497f8307260e4c0c6e2817b24261e443a691ad04de48ac70b521380ce1bec3919212a60f4bfc18380b303da034403380e301b6350494c92e11ac236d40bb80f9235a471c0ae5303a5fe0c1c05981ed01a6034403393030f2a1c443a5826f04ea00342ec80b90c9e4c1626e919aa6074bfc05992f92605481e9038274a607034c06886cf2603192c6e352ff816607b4033929b1b7a038c0bd80790de61e6438e8160a5fb1aec35e83e5159d4bee6e1915f1b814be639081ed00ce05ec0b052f78f2a1d9297acdb505c236c2977c1ed018a019c35d86bd02f6057410b80f725dd02ce05991f18e32363406891f0a5e7192c6cb51d1a3a21c2a978d2e11a794bb635d84d509b2364c8af8d908167034406280670d761af41be929b1b7a038c0bd80790de61bd43cc879b0e161c7438092ed01660bec1808e1f1c1e0d2497082cd059e354c018809925df07340e452ed9b7a05ec0f6806725da35bc07c815ea5db36f407182051c9607b403392991aa6021495f52eb9c3e0df46c352e986422d4a8ecc0170172476437247578f221d5a8f2c6bd1ba2382c04891e4a5cf042c97252e3a5c636ba170c22f05c14b96038820702d54b8e1e58e188edb1e5c3b647798ece1de2970c08d0d7a0b8c16452df899249b470492dd8622192a397c7910e5d4b6e92180b8a5b31c3405c5143817214048a1870aa5af038c6d952d581f603e46ce87191b054b4e70583cb1c3d4b4604892b085c31af404882e105954aee0bb92baa59f49cc10b52cd80ce036c04c807b259749c438152c982020572963c3cb056d4b16666848d18b94b0e04482b6a5631af495852c18e264afe26780b8a57b019c07181f1042e05749058736a57706046be52b98f161d9c38452b78eae1e4438351878d1a461a928c08d01e20ba492846f18de21e2a958c23506260b32957c7910dd947c638c80d3040a192c6ca91a38d9e365a3fdc47d07e702e48d1807a863b1c4c05c42b39b4a1c646c64287867e0d8a0e3c6bb0d7a0a1c15987fb07e61c6418e8e1f1b1a01a46de81f1038e034406982051c964ac470782cd23e200d41178df70952375c17d8e490116135495752b1a5624ad63258e4ca563137495c41c78e320c746c68dbd03e201a470f87fb0d761af40e581c7006200cc08681eb2562383c95a92b71c9a4ae426484d70952392295cc2f9011203a405c870d1c5e1e6c3a982970572089c6fb52b79b7a1afc32584e91c9616a42cd8caea56b387c70782f901aa4ad418b8df7252e493a95ac31925670a5c71752b18e3236340f886bb0d7a0d2416682e50152035417b83151bae12947268e490116135c957d1f9255b38bc955c2ad1a414a866eb82891c5d1bde1668e0e863b1c6435f831d25421fec33c866d0d820e641c9827d23e20a241d182ef13c10c763fd86790cda1b041fc89e106420e641c9827d23e20c72190c3f90d7a0c821f9c6bd1b4a1bdc95583f906430fcc19052ab8d7e0acc6d286f72543102c926c6bd25551bde37b80d1056636846d282fd050e19e4336837704fa36741c8806b0746493418a8daf1b3207cc1fd80e91082469c36784db1b5a491c6d443d5867e0f524f0c6bd13c20f944f7524d80d6367c8fe8227249a46b237bc2b3050e1bdc9508d9c8def36943fd86bf0d7a47c437b92ad13c20f944f783a3080d4ab636092ac8def369436086f7255b0bbc1448da2a5570fcc5a946f78d7a1bdc4f052a185661afc136840b25411fee3608091011a0bc43fd52a99b5e4a9e3678daca5434a846cc52a580d61af48d6826f2456367a950cd9d00d60acc6d08da505fa0a1c35e81f307f603a45a98841064e469c1f8875d09921e5c3a482750c9619046d7431d85120bba159c287056619e4336831d1b4a4a9419983f305524a82952c31d1b4a0acc33c866d07ca0fc44f789d507464a8237bc3f113a90fce1f883e515cd0c761548719056619e43368393063a0ccc1f989d4863b19e4336839305660c7457383f387e238ba18ec2b307ca38ba159c6790cda1af44f0833316a64a7c38c82a907264aaa143c2b3050e0c7494f432187d22b5218ec6790cda1af438c82a907262b5418e92a916a50c7635f840885670a1c33c866d0d7a4a9c38c92ad063a387c19082b316a50c8635f840a863b1af435f92a5255a1c6433c866d0d7a0c74159c3e905662b5218ec321063a0b3c1a487190d7a20bc4168d8d1c1e0fcc16882d31bee375c6a9822705424a6415e8d211ade1d5494d81770f2e1bdc03c52ad8e3219e433686bf0d7a101c1c98b5325572b54954c3e91c5d4a9e6d082870d7a1afc5cb8323254b102c5a9529da4524a5e2ec86448ccb38bc1f9c289051e375c1688e1e8693023c35e82cb059200c4068918e868f088416542878cf219b4143834907aa0d1c1a2833f07e61c641f28665253a0a2494b839915cd4a7638c86790cda1afc94e46658cf219b4332929722ba0e4c52a46658cca19e45368ae7073a0dba1f9c2cf0d761af46cf80910596)) (q (ReplayFast.packedGroup 6 0xd8c52d4465859e019c97082e51be2372c17e803f064e01e4938875c87df1b846a480b31b3a01fc0bd80e303da034406286bd042e119439c83ef07961e546f6875f05924b8416783271be11b860598d9d010e01fc0bd80e303da034406286bd03a2085c232873907961e546f6870505920b3c01d809888d7021c0f680d301a24b849288ded1b960c0c1e5822508ca073c6b3919d059e0adc32587531c121e6c93692d888cb04040439281035908b6059817b01c607b4033837d1b4a040411681cd2396085a116c0b306fa369404386f701c605640f680bf018a019c988846b007200ec01f80411aa6375c72280ab015a494416784b925d6392417d84cb234d01fe0bd80e302b202cc0f680bf018a019c116846506fa369404392df26221bdc2358039007600fc0208d531bae3914056925109724bac72482fb099647d403f446b81663694080808702f6038c06980cb018a019c35d807b0de61e643708017081e12a4724841708d6391a37bc0d1018a1af411082270ded4b7e059837d1b4a04040bd80e303da019c0e692df0432472e8e58736a623034c065847d0906391c72292f9883e11aa96fc0b302b2082435d8dcca5af038c95dc06700fd4a0635d87290f361cd410c8dcd8b2e162a232c22d07d237da116c17b01c602cc0f68067045a11946ce808725921c7439087990f2a1bcc3888dcd01724a046e5928b807e01e2940c0e3017e03140338079007200ec6a49251015637c4172928a9c6b00ec9404dcd9bee0fec96f8df088cb05ec07180b303da4b542328da11c6a366c1708dcd1b3d38d60bd80e3016607b406980d100ce088c8e2921306121e446d7874d257511960f692d508ca05ec071806725921c743cc86f31c6a353c01d8078a5ab05ec07182fb238938d6033817b03da4b2439087950e961c743cc86f301c6034c0688e35238a01e41848007007e468c95dc273256b1764327528183a202628d1ce1905c237aa71ac17b03da038c6e6c301238908b611680b303ce1196033817b03da1194964871d0f321bcc39087950e9605ec07181ed01a6034403391c500f20bec1808309000e00fc8f2827325c217643278e1888cb05ec07180b303da03448e282fb060236849708d9e845b02cc0f381cd02f6038c0ac81ed01a6031403386bb1b3a021c08092c90e3a1c8438f87990f2a1e5c37987110e5606b40d7822d1c02457c25284b91bfe37ec23e804100f508b604381ed0cf219b41cc8df706420f8c24780b8816707b406980d1018a1aec35e82050166468c116846525ae37dc7028db324d64a046f68349059a0b3c0188035039212a40e68e01011637341fd8df125f24b843ca8d490e0a02626e6c17b24d64b5c10b92bd0e724b543ca8d670e0a4a6404c8d4888cb08149688465242e373471a52178d7e02246da85a90b36218271ad2d1045a468c0f680671c6a383c6da80e302f64aec05c870f256a1e5c0029216a5774b4406980d10616192c70c52b5a3464b446da817b01c6474271ad1a30e3207b406280670d761af407392b5257605ec6dd8dbd25de3584181803b021a02e40e4870b039a1e6437f809905a638d295ac0e7045a468c0f68067256a001494d815d06064832987c06723ed4c2e18182f91c3d4ad60f680d301a2019c07391d101720c0c18292b4a3a3019c8e852ef9a824a646b04465a5a208b48d1820503da019c7258dc51c2e038c044830308ca02e4385870f0f321e5c399871f25de0fec71f828f1c51119610280d301a21aec9858e5f22be396c26d864b1cc908b68d180b3040a07b406980d10196031403386bb06ee08b47028e4b1b8a4b44071817b1c2e38fc04483030512379c01f91f900f21bcc3cc876f2616397c8af84a91cb600d42078421050a394c2ec847908c94c2e06980d109a6135c72d8e650c0b181432743e78c2e397a116d1a3016607b406980d1018a019c35d86bd045a4b5c6fb8db302f647bc93592811bda0d2416682cf006200d40e484a9039a380404583e70f361c0404c8d4925c237c41fd82fd234d0f9e386873501720f9c10b5281816649ac8f791a31b6605ec6fb92d703da019c044830323ed49ae01d803d1a924a646b351ef8d7649aa116c22d1b9b137497f919a845b468c033822d0ede1e643798dcd007e47bc9408dbca3df373401f822d0ede1e6437992d12346019c8f78db52503038c94051f3861638628f7c22d0ee61e5c38781ed00ce022418191ef0172038c0768e35851e36da6e6c22d0ee61e5c38781ed00ce47cc1448dcd1bae36c404483031c6947ce11687730f2e1c3c96881ed1c1a0a340448dd723df019c1818dbb1c6b038c05c4ddb87f60cb2116c22d1c6a0a3406980c500ce01dc35d8de122be12a46ef840f0842376c2304dcda5a238341448dcc9c6b019c1bb822d23de4b4471a91f2a3df034c06880cb018a1aec724915f0952391c01a840f23de0a1271ac089234607b418191f9052e36ea116d2d12346068c0e381ed011608b430b8e0f1b6a0c2c706828923f23732116c37700ce4c2c11685d9244a4c343028ddf051238d2986cdeb0512390a116c0d301a2032c142864f045a37aa985c08b25a2468c0f680d301a24c34327808b25a2019c2ec92250c0a391c6e0930b1c254c367268dc71c324c2e18191f8a61311e423151a38e3208146ca8d8d0166360c97f91a2a607) (q (ReplayFast.packedGroup 6 0x102c96880b30d761af48e5866517962d545ef82b51c32367c70786cf0356069c1f88e17040e36140bd92bc8ccb4b441fd86651c1d472e03f92d101a603443258d8f0d7e102c05981ed00ce472c8fe86bd24022d545ef863f25c639328e5c3fb1c9a1344059807f25a247f40f680672349467e91d8e5d09a639828cdc70b0171398e003807c9c6b0fec1e589da9b1f4c2c17e8e0e80ff034c068864b00fd36361138acc8def034406286bd0442089c945422d87962e0a03fc07f02b30564184830b1bed056670483071c9901fe0738159016607b406880c500ce1af403f8e091b5e371c7268e652336021c05c870b0f321bcc39e822d1c320b341648221045e0b3c6f5803f04122b3412481870bb217147218e630d6e184a116c0b31b5e021c0f68067233602e4386879b0ea61ca406980bf018a1aec1e58227056e0b3c8cf81ad0362004c2b18e6122be12a472e84211caa11e48ee407f81ce056405986bb00fe38147258dad045a385c1e586f709ae136c6c5d2191cbd1bde1168e17044e02cc6d6808703da034c06280670d7602e4386870f0f361e5c3a98773057a185c72f915f0952396c20784210bc64c24729422d816636b404381ed01a6034406580c500ce1aec35e82cd006a08842548e5f09ae2b342ec85e308da396a03fc0e700fe362c1168d8d0d9e1bda6c6c4dd03da019c0438acd0bc61b3c2ec80d301a2032c06286bd1c8e383c166803508e5362e05986cf1b4901fe35f807f0816137405981ed0112362c6ce8da51b32368411383fb25a901fe26e80e7016607b406980c500ce1aec03f81c71b3a36348fe8d9f252202e430b915f09521c3c92b8da9081e10843cb8da70ee64c226c6c0b303da034c06880cb018a019c35e82cd25c200d41108d3f010a2b342ec85e308da36a203fc4dd01ce01fc0f680d10196031403386bd010e02e4385870f0f321e5c37987491b1636346d98db525ea0b341048031260e05cc1bb816c9b1b137407381ed00ce021c05c8d8b0e161e6437f86cf010e034406286bd1c1e0b2497082cf1c6a354a6c5c0e7018a034c35d84dd03da019c04380b90e1a1e6c3be8d8b0952103c8af870f0f2e1dcc6c68db31b8211f49114d8d818a1aec06984dd03da019c04380b90e1a1e6c3be8d8b094a12ac8af870b0f321e0c3678e470b3611f427d4d8b810e137435d86bd0d9e39242b18617170e126438ec3cd0d921c721bfc37f06f30de433046318d761af43188dbc8c7b185c5c346319b860f2c30b8563170d01fe0ac807f016607b406880c500ce1af46bd8d831b2a021c31892ed0c7a361416680352592365c1848d8b159a039406d92f11b0d362e06980cb0bb2178c2398d90959b46c4138463d80fe034c06892f300fe360c18081591b2a4bb40598d7b010e07b403386bb0d7a18f46c985630c2e2e1c36483cd1afa038c05c870d0f361df424c871d88361074330463d816635ec04381ed01a6031403386bb22be12a46c8840f0842178c6c7847908c61dcc3cb870f0172038c6be415980fe081c6c68d7d02b2362c1fd82a91b0d056603f82071b0618c40598d7b010e36341838d7d01c619e4336839903da034c06880670d76056413885d90c7a193c6c38d970bc636448af8d9309ae02e4385870d0f321e6c37f87530e3a36141e58617057918f631880b31af6021c6c681ed0d7e0c6c205924d2592365c31e92d48c63034406286bd0442089c1668d8482b3019c03f82071b1a02cc6bd8d831afa038c0ac8087060e19e4336839903da034c06886bf0e9a1d143c887990e261d6456692eb08160cb4926863125e52b36103807f1afa038c0598d7b010e360c6c6830703da019c3a687910e2602e43a487970eaa1c1c06980d10e3a361411383cb057a18fc979471d8166081c6bd80871afa038c06880c50d7a0b2497082cf1c6a34f20acc087060e07b406980d1018a1aec35e91f10e9a1d243c887970e261d8c05c83f70796361416680350952364c26b92f280ff07b406880670cf219b40ac807f0e3a2b3496f830706fa0e6497e930101b6472c9838d410e924b843cb8db50ec60fba989c6cf1c314c060f6837d060e4bf404380d301a2019c983874d0f221c4c05c930125f71aec26b84db25f5472e1be92fd0d7e102c23291cb15cd4c4616782c8a5fb02cc6cc52df80fe36f296ac30900ce039405c870b0e1e1e643cb87590e920cb4138862d0bb22f62964c0d301a2192a945c2cd1b692b3603f8dbd0e3a056433c866d07322b32940c2a91c7d472e1be8307239549b611383cb059e0ada8e5c08724da37040f6806701ce13348e5526d810e07b403386bb22be370c24780e7239702e438787970e924c1a566c37d07ca1af4566471d80fe36ca370c3e9159911ae1f492fc88cb1aec35e8ae107e22d32116c6cf1bed0826033928a80ff01fc0bd80e3016607b4033822d04124b542328da51c3e040496492bd0e3a07340e887992622354c379807b24a200fc6eb446583da08b4104817b01c60c1c8e24209845a0564059820900fe05ec07181ed01a2019c6ce8df702024b2437092bd0e3e35240e681cf0f2e359c3b1919d08ca37b418183ef87960fda116c1590166082403f817b01c60344033822d1b3a37dc1bd86e11a920fbc0e681cf1ace4674232846b016636746fb8ded0796359c6fa86bf0d821af420582ef06da) (ReplayFast.packedGroup 6 0x457c72d84db0126021c70b92b11c0a0c242f180e71c9607e497686bb22be0e0472d52ed8d76457c23e8e5a8bc326e42f0928181ca4a0471452e18bc62e4a8f1c30d25c117864dc8e5f1c9606ac4dc8e6509ae021c03381f9061602e4386879b0ea6178496893011c2d17860d589b91cca135c04381f900ce0c2c05c870d0f361d4c70285e11c2e185c1e58227057917864dc8e050356399426b808703f2019c18580b90aca478c71483798ca20de22edc6150cc10de6048830b01721c3c3cb87490d7a469416782cb04422b3413785e10bb60de28f1c0910e1a1e6c372870b0f321bfc4dc808700ce1af418692e105920b346ac82cf044200ec245d32b0132122c0d2c1a5002d26e607381ab260a021c0fd89b9264a4bb49968e4d060a019c05c870f0f2e1dcc38587990f06478a997c09300ce1aec23e93310c5a4cba998c47d00ce119a997c4fd0956118420784a6a65b1b3c14b8e42a5db039c0d59305010e07ec4dc92ed1c9a0c1403380b90e1e1e5c3b9870b0f321e0c99291e38d76457c8f18e46a5db06ac99289b903f6021c1e586cf25d94ca621092f381e2131a976c0e71c12089c18186bb22be024c982806701721c2c38687990f361bcc3a982b725da38b48a182d30842356c25c84a6a3c7019c23e91e2a5db0aa472151e381261aec2c0846109f6103c25584a69373478c4dc8e45a5a2383a4dcc1ab23c639349928093260a07ec04386bb265a26e406a82f7061a12a49798df71c3e10842f180e525da39124dcd32d0356478c726932501ce056435d80930d7a0b3401a84a709560b24167866d22be19d4304930503f6021c03380b90e161e6437f878326564ca4054858109fe18bc31a923d034e26e2996ce0f23c7478c06a82f7265a0c3496081ab0d764c948af80930952108498281fb010e019c05c870b0f321bcc367914380ce39748a18e54a65b06ac98951e38356039c8f192d12625177e2ef8660a3c706ac0ac9325260a07ec043806701721c2c3cc86ff0d9e478a995c03b01394ca66a48d5508fa4c9e2f18380a3c7024c043807f0d761af470c82c9059a0b3c01a822f094e37ac25591e3007e02746ad53258356158c7298e48a51317842ed86609ca71b3c73041ab8d764a240d5809322be138c2548e5b0842394c0208479010e019c07384cd0c960bdc72581f925a94bc6033837fa52e2b320d5d2891cbe15940d5808700ce039c26592f105ee0c5c18a8e051c96385c11381f901721c34387879b0f2e1d4c3a482bd235a18641bf52f1a5e2192a990c4cb00ce105c990532380ce4c8623e8462a5e34a2472f8e4b2512139c72d847d082e032426580e7010e019c0fc92f11c2e0c0c05c870f0f2e1dcc231931d8bb2191a978c0670d7a4ac41668e05045e0c1c95e8de6a5db11e41c0528983561afc35e85810b522df271ac2d31c69477603d8e6382e605aa6e0c0671cc506ae0d481ab2512370404386bb25da024c27184a9081e4bc417b91dd25e54bc698b92eda5e237062b186bb0d7a0f2c9768027004600a406680cf059a3702944ce4b010e1af41e58e1701224ac418a931f059a381472f8221045e0c1c6f3803f00ce039c2658acd01721764386864f0f36139c37292891cb54c5e271864aa5db158c0d480870d7a0f2c98b92ed01224ac418a82cd04424c7498fc6bd01220c5416680350d76138c254531d80ce395c70084e701ce133c183864f263717645665317879606a498b5319862a192a98bc4d90ac6021c03f86bb0d824c5404984e3094a12a401a840f0842131c98b808723bb039c23e91dca62f1af417b82fd01ae0b340788e0aa62b019c35e8dc31c2a038c04892b1062a0b3423e8e01045e0c1c6f092bd817200fc95e530da626385a984c6cf1cbd01fe073807e87cf1b3c1f347158e2a02e2980c3cb0d93185c2b286c905794bfe6ca85631b254bf697e8303060a391c3028e4ca5fb4b447078e130c0a47c297ac7970dcd4b7e8f892dea3331aec8cc52f38d76391c725915f25e3158c72452eda4fe158c70b52df9c1e0c1472651cb8952472c2108e44a5ab02e495ec70b0f321bcc03e52a189561292945c17702bd02ce033817b02bd01fe03f8293016548ee033803900f91b2636586c8a447071c9488daea433185c24c51f387c2085a8f8c30323e5472e38587990de6019c8a1c04108f201f26e0c4a91c2936fe2cd914297b3373428046e9a4e21e1a332c3030796004c00a81b309220af2059c0b300fe0a5c70e40b380fe4bfc059438180ce1ba2059c6651b7a2f6403f92d11b1e199405991fd03da019c35f86bd1b8e4bec05c870f1b3236d4205879707962d4c3b9861707012f663328dc700ce02cc03f866525a2363c6de91fd03da2f646da861725f602e438787970ee60e0697d80d3018a019c35d863b1b86457c2548dc1081e108423184791b7d0dee1c0837b0cc12f668fe81c71b6a07b41e58bd90ea61e6c38692fb01712f6635e82bb06462e5a364c22b045219821e6c6c9079a1982332c07f0cca0fec959466580fe034c068864b0d7e102c3328bd925a2363c05991fd03da019c8d080b300fe4b448fe81ed00ce18e48d34bd980fe4b445ec8e0f05a24a825ecc32301a60344325807f25a202cc35e91cb16a64934971828117b1472e06980d10c9601fc968862f1c320b4498646658d7e01fc06980d10c96)))) (q (q (ReplayFast.packedGroup 6 0x13340d2808700ce1aec35f86c10b52494c05c8303060e4c547028ded1b66478c2cd84c31a9212bc628525389c60354266870d0e1e1e6c3cb87290ee606ac98e9322835707e40d280870026105c0d983cb2629069607381ab0d7601fc0d285949bf702e4385870f0f321e5c37987731bf61182722c1ef1b792db635d8b6b812612a2114c63516d5069611481ab09ca391c11481ab09d2393427084c90afe021c03386bd034a0c145b68e491c3e185c3288b97035202e438787970ee6494c9904d8d8e1e1e5c3b9870b0f321e0c23e86bb2642178c6f8858b0ca236325b6c293045206ac0d284e116da39240d584e90cda139433a86090452393435e86171726178c6fb4b6d845206ac2748e4d034a0c1427084c9010e019c0d480b90e1e1e5c3b98df70bc64c8472441a5845239140d584e9034a11f41148e4d09c2139426480d50192068c33a866d0d7a182438082c9059e122c0d48b6b0bc64cac6f84b6b8d7a2db2245cb6b010e019c2458e27246f19448d24b6b85fe0c246f8470180ce01dc7058ded0bc648da0d2c2291c8a08a40d584e91c9a138427284c9010e019c33a866d0c121c045ca8b6b034a478c6f68309267249d48ff41a5834a07bc6a04b6b8d82025425784c316d52e5635e925d16db48f45ca4b6b8d7a2db431d8b6a8e0308a40d584c9010e06a40d392f30e020694992d1e31c1d069611481ab09d2393427084c91a9606946a452f3845206ac2748e4d09c2132470a8e01034b0c240d24701807612bc04d87010f361e146e6528986fa2b5630b8ad48453039c114525980e60c3c06b523b9b6a478c6a046c98ea61b22114c6bb035601fc8f08228a457120c27d4ddf81261aec254842100521294360830f25e6035a114c1ab00fe1aec11484c90b29181618b86049a8b0fec5a942299a8a0c0c0fc81ab010e01fc03386bb01721c343cd8753045248ac3648ddea45708a40d5807f0d760aec2ca4dc1861e192a4dcc067263510660fc808713710aee27284e91cb908a66a28303010e07e403380b90e1a1e6c3a982bb0d9208a438787970ee61c2c3cc87830de60f2c0d5857f08fa370415e82931c4e4cac328846309fa106489b521b80ce37ee004807c9b1b165c28046c987960c0c04386c88bbf1b2c3304229857611746a28303010e07e403380b90e1a1e6c3a982291c0208ae92e8d8c845318ac336845d0cea18241e58303010e1af42b28617057a2e4c11582290bbd0aee0d58dfb057639848dcc4e9232f0c5c9154dfba32e3514181808703f2019c05c870d0f361d4c1e58dfb1c02389c1139259056d465e0d59197061e0aec730883189d2192a15dcd450606021c0fc806701721c343cd87530e161e643c186f3079606ac03f86bb0d7a11f46e684ab091a12bc91d88310576165416780c309d202bc6ad5197835637ec7308e0389d24b726fdcd450606021c0fc806701721c343cd87530e161e643c183cb035601fc35d8dcd091a0af42ca822709d238226e6c6bb08fa373427d4d45835637ec6a2497f87f625fa6fdc6bb00fe47826a2c1ab00fe4bb499b9335061607e40d5808700fe019c35d80b90e161e643c18d4525a24cec5ecd2d10d760a4c705865108fa2f626e5c07f2435351699a81ab00fe1aec99e8d451b96377e8c58e569b9706ac0fc80871bbe15946e54ddf80fe1aec8c58dfe9b970c2c03380b900fe1aec8dc809100fe1aec35e82c9059a0b3c110822f23161c3c3cb87490e161e6439e830b00ce377c01f824704e209bc19e92889a8b0244185808703f2019c05c870f0f2e1d2438587990de601fc35e845d0916380492e827104ea0884003837706fa0b3403c8d93019a4c92245c08700ce02e403f86bb082e122c8dc80910e1a1e6c372870b0f321cf4379808700ce1af416482cd059e007c0188221045e372c01f801700f2091c03e80fb02e60d7c23f84791ace380c8cb8dfa89170244033807f0d761af42f1859501aa0b341108acc834b02440438067017206ac03f86bd061a0b848f182c9059a0b3c11081a5248e395c386879b0dca1c2c3cc86ff010e019c6ef8d55007e122a0d2c08700ce02e4386879b0dca1c2c3cc86ff1a8a00fc99f8e011a92105c0d2533f80ce20aa6a2c70d0f361b9438587990dfe021c0338de11a8a105c01d81a5834a026299ec30b010e07e403380b90e1e1e5c3b9807f0d7638546f693392677462c70953398bc64c8299ac1ab25da01fc99a9337a48e467a99ace1901224ac40ac81f9010e01fc03386bb01721c2c3cc86f32466462c72e523388fa024403f80670d761af403e803b007e16546ad8deb01aa48ca8d1c70f0f2e1d2438587990de6386404892b11c12056403f80670d7a468c186822304120b341378173004e00c41bb837d02d2365a999c37d23894cb626684cb1cad4c0617e83071be14a3618a928ca45b019c35e8dff1c26024418a922ca5db1aec03f928189d216524dcc1010bc30df493441ab835626e42f093010702392a415c5e315990e06940808703f20f2c732830525da1aec8af8e5b09b620ac714838126571af4328863b172d20ae35d915f25da399472d84db060a019c05c870b0f321bcc38787970ee61d241498e65060a396c26d807f00ce19d433686bd1c0a182411385e304ee20ac231837706fa00246ca807b264b05cc0b75301835626e473286bb0bc2) (ReplayFast.packedGroup 6 0x39141e682cd045e12646fb8e1f1bae0bec95e44998c5608b40d2808700ce4c0498a80b9082e1c340d5879b0efa12648e5c5b30c39391627180d5045a021c0338ddfa616370690d80b8879b138c116808700ce382c70782fd24a602e2116c07f079a08b45ecc4c9099a134426591990c0a377c72b41078796041a116c22d03f239121c0c595244908b65ec83cd00fe0e0411691971b82392c9238e469b834b440d2807f0d761c762ca863d8d761af472d8e171cca457c1e5863d1cbd08b6043806717b20f34187838125fa02e4386879b0efa4b440d286bb0d7a49b41168e0f1c9a391c8af871d1c910e065ec83cd25a20694043807f00ce472c6e092df01721c343cd877d0702383c72692191bbe39221c0c70d0f361df41e692d100fe1aec2ca81a5010e399470b83812432397a6e0cdc10799472e5ec83cd25a2069404380670d7649b496f80b90e1a1e6c3be822d1c1e393490c8e490126472a116c57f0d9e08b2936c3cd061e2f643255219882e4862903c6bb0d7a2dea5eccbd9240e07e491284e51c8d481e5ec83cd25a2481c96f81a5010e019c35d86bd01721c343cd877d24da383c7238e4d22be13947248e4b0e3b185c99d871d170d49b61e692d1240e4b7c043806701722f640d286bb0d7a4cac367926d07962e1c30b863b170a17e472d84e11cad49b670b84e51c252f661e68bd903f24bca5ecc3cd25a2481c96f81a5010e019c05c926d0e1a1e6c3be8bd91c9639342708e49082e4cea5ecc3cd25a2481c96f808700ce02e4386879b0e521c2c3cc86f324da11f40d28bd90796468e0d9800500f92f669688e170e161e643c18bd9234549b690383cd24da4bce1478e2e88cf18ec233526d810e019c05c847d034a1aec35e926d07962d72936c6cf2345481e1e692d1034a021c03386bb0d7a13a427184e7244a481c7238e131cb6395c1e58303020f2e1c05c86190d9a1c343cd8729020e06ca912c1f903f6392a903c08700ce489405c920724da0c0c717526d879a4b449038e0ca44b138c1e6830f24374c740d55207851e0f320d5c70f0f2e1dcc386879b0e524c8499181ab1c91393e90380b882130c048d641078212041c330441d81721c3c3cb8773263a48921e6c3cd083a13246e5441d883a37dc1e6807f0d7616540d2808709ca13a42708e471c9a39242f1841726424cec3b88dcd8f361df220ec41d0992133426884cb25ba466220ec3cd00fe1aec20e85949aab024418680d698a3024c252449780ce11f4979441d83f20f340d2808700ce139427484e102b202e4385870d0f321e6c3c1877d083a37fc7008e09082e4cd46e6441d810e07e403380b90e1a1e6c3be87530e161e6437f84e109ca035406481a50d7a107423e82bb1cae393c24b84930c2e00246aa441d810e07e403380b90e1a1e6c3be87530e161e64379866d09d219d4272860909c2033c0d2841d1cae393c90d8492883b021c0fc806701721c343cd87290e161e6437981a500fe1aec35e841d079606cc5c280f7000a04042f1807b1cc6365a20ec08703f2019c05c932723450f360d2808700ce1aec62883cd1aa610747258df71c8e07ec03a915f1c924b740ac8e4d01721c343cd877d24da4cea6a9c6bb099e132c6c5441d879a314496e8159264a4ce435d915f010e07e403380b90e1a1e6c3be81a52612354c20e530980ea021c0fc806724db103c00a931b08d9354e984822c883b1c343cd877d034a021c99e91a28837019c05c870b0f321bcc03e800715990f3662881a5010e019c35d80c901aa13249368e4b1c8e07ec8af84e71c92056472680b90e161c343cc879b0dfe1ca43be933b0012004c20d841d0366354c1e68e0e9aa71af48f182c91aa60b3c257809ca67748642498e0f095e478c6a9526d899231440d2808700ce1aec0fc926d02b202e4386879b0efa4c948af932b26764cf4984d21926114cf63678e5f1c2e124c8f184af1ab14cee6288067034a49b4264808703f2056405c932526721c3c3cb8749019e103c00a846f0bb209c2995c70d0f361d4c39481f9010e46648d1866526554ce670293378d9e3822995c70d0f361df439481f90992030c06481a5010e46648d18493079612ac25684af036239546ad81cd00b602b2992ce5b0d9e3972936c1f90992035406480870d7a138c2738e571bfe0c1c05c870b0e1a1e643cd86ff0e521d4c3be8e4f092600243328d559c26478c1648d55059e0272727c3070186032404384ab095a12bc7278d5523c6016c709926d015d31460438067099a11f462892dd02b24cac72581fb264a02e2995cc5125ba0564266808700ce07e499580b8a66b48642578ded23c63522995c067099a11f496e93258e1e1e5c3b992f2845b1afc2d481a50d761af47328dc72346166c11652f388ba1184233840f082e2db492e8e6098a311f4266808700ce31447258df703f64bcc72681590bc602e438787970ee6119a979c0d5099a0694043806709c6392420b92f3263a4c82979c7710ee61e6c3cb877d0e1e124c05c84af060249d69928d5298a3133422e808700ce07e4628815909d602e438787970ee61c343cd87290e161e643c186f303f2032423e84cd034a021c03386bb08c2119c20780090026129c03d81b3035e12ac1e584fb234608442f18db2a4a7019c386870f0f361e5c394877303561182628c4e303f2)) (q (ReplayFast.packedGroup 6 0x1aec35e8da90e32072c6c8810d1ae6375e01e8dcb82ee01e26c6c10700fe019c35d86bd0e3a36ac38c81cb1b2603dc086928b1ae92f6608384e90efa138c26480c900fe1aec35e871d1b56380431ec7190396364c07b85e0883b0c44083807f0d761af431e841d25a2367c5ec808f23aa072c0868d8d24b2370607881ea9b1b041c6cf87191b0a1aec35e808f00fe072c0868d6902ee00f40e3806709c6139c5ca8d531b1712443b7c47d0ede01ea66ad1df0de52e16083807f0d761af46d28e0f011e2e1220ed2dd0c7a0c4408380c909c613a42738cd51aa62e543be83070116132418880670839354e083807f0d761af46d48b851c253356083807f0d761af46ce8b851bd92e56083807f0d761af46d58e15170b48840e5477d83fa08046ca87191b591c7698e870180ce022c8ff93208ccb37dc72686bb0cea19b43048e470bc6334a31ec0db01c648ea083c0e7020d125e1fd8b4c89171654725446588d61192236c3fb08c9119e35d8d8a879b0ea41c84381a43e38b21a3c4c9263e4a34996422da4de38220d5c2cb059e4692083c107099a13442658d5325da46620d2c6bb2439041e08381ab034a01fc35d822d08da0d1c968866507021b3c38e4381820e0d1c96892df010e019c0d281ab045a19940fc80b90e1a1e6c3be87530e521c2c3cc86f303461aec35e8466868f11b403f86bb0702041c0ac822d0356069404380670d7a0f347268df70cca194438080910bb2469456682cf068d0f360838159010e019c05c870b0f321d6411681a50d761af41e6865117120f9419643cd891602440838159010e019c05c870b0f321bcc0d281ab045a0f3403a846d2332382424b807d09064be472a4497810e019c05c870d0f361df439481a50072002400280070076124c0d784971ab612ac0e682cf0161122e08381590d7611b403f8595091511b611681070356069431e92d125be19940fc846c8ccb1aec7268e471c1e19448af8cd488db021c03380b90e1a1e6c3be87530e521c2c3cc86f325a2041c0d581a503461aec35e866509ca11b2332c6bb0d7a3974709865107962e2231ec22d020e06ac0d283cd09ca489435d81a50356041c11683cd22be056406a80c9010e019c35e863d1c9a39243288cd7234a185c16782c91c1d18f60d281ab020e0f3427280d501921af424582cd059208841679339092f021c03380b90e1e1e5c3a481a5234e09bc1bb846a8917021c03380b90e1a1e6c3be87530e521c2c3cc86f3020e06ac0d281a30d761af4236c63d0d9e119e8cc8e1925c619946e08b8909ea124a1e6c6750cda39743048700845b08b408381ab1c3e389471683cd1b96119a1e6c22d09ca119a083c1ab045a069404380670d761af424b83cd25a2465c6c784e909c6139c9128e571cb6391c0838e12879b06ac03f86bb172a0e040d58497172a021c1e68e471bee4a3417d8e0f044e4bc21e6c1ab092e18ac0d2808700ce1aec35e82fd01721c343cd872908da0f2c5c381b30022122c5c285b30799122e2f889b91bfd11b604380670356125c17e80b90e1e1e5c3a48b951b1a384c24580750be2120c236841f1c21363618a928d0c9e17649164b95810e019c06a84e909ce48946ff8e47060e02e438787970e924c746ff8067245248b224bc62b045a069404386bb0d7a387c71281f922be139c9468e270c0a382c9698df12602089c5c389b90c322e141e6c6930bcd06ae1e6807f0d760e040d5849725a24b7c0d2822d1b1a0f3423e808700ce1aec05c870b0e1a1e643cd87830efa2e547268e0f0ca2486443b84fd254239225cac1ab092e4b4496f808700ce02e4386879b0e521c2c3cc87830de606941168d8d079a11f403f8b95079637025cac6bb1c32194428086cf0b2e164470b4497845a06ac1e6845d034a021c03386750cda05643048497172a02e224bc70f0f2e1dcc24b47018ca21c0224cce2d08cf1b3c71441ab879a465c03f86bb070211f4116808700ce06ac9858dfa835708b423381ab26020bec6fb41ab879a11f404380670172122c98f8315256a06aa245c0871bda4a5c20d4467845a387c705931f09310f3611681a50d760f34968848b1b1a119c0fc92251c9a383c270865119ab392430b8cd688cf069411683cd25a2122c6c692df08fa021c03386bb01721c2c386870f0f321e6c3cb86f30e521dcc66a8dc107963934328846719ad37060d2808700ce468a6c6c6bb0d7a4b4c7168b870c5e2e2266ac6bb1c1e382c70c865119ae1b3c31d8e172642138470a448b89d2489427180d5045a021c0338ddf09c60f3496880d5045a021c0338e0f1c160bf46e043cd88ba08b40d286750cda0f34304848b172b07e472687010ca2387a380c6bb19ae18ec66a448b845a0f340ac848b0562021c03380b908ba19b433a860908fa375c3808e051bee382427083cb1b1a2e526ebc2b102b21c0499b8df68e03021c03380b90e1a1e6c394870b0f321bcc0d281a3083601f42f180051c9a4b8c0d9448b8d8208b406a80c90d7a068c23e83cd0e020b24166822f05ea0b3c01a845d010e019c05c870b0f321bcc3c18dd71c8a13ac24592329c8b11f422e86bb094e12ac25c84fd0ca2450a380c45d0cda19d430487011c31375e6f891e51c5a088c99f43cd89d248941e6476f8de61e643b78460879b138c06a80c908fa08b404380670d7a) (q (ReplayFast.packedGroup 6 0x2240bb91ef23ed26e615d83e706fe3574047871900fe4b0435d86bd039600940868d73062a00cc9808d8f0be611cc5ca82270112019c2ec89b9245213543a68d951aee1e441be8177242535ce980864f0be237fc20e85f39b2217cc6b94d8f9ad217cc6c24d5da602041c03f86bb1b5636742ca81071b524a346cf822701163684072877d1b5a133c9784d538ac219821bfc3e7232e0f9c1bf8719083a0aec96086bb0d7a023c03f81cb021a4c04325831507e62f667008b959b2635d42f9c37d02ee471220ec10700fe1aec2ca877c87e7105c269808b26021aec35e808f00fe072c08680f70e32019c05c870b0e1a1c3c3cc879b0f2e1bcc372871f0e920fcc20e84a59b064a2c6b3441d8d761af4047807f0396043407b871900ce089c00b803d1aba0df48d643f38d761af4047807f0396043438c8d691b0a10746f6437f87ce041c6d591970576041c6d0807f0d7616540838d9d0c960c546cf822709a6022c17e80e500ce1df41bf43e78576041c03f80670d761af406480d5099213a427380e70efa0f9c38c81cb00620434166871d07e6395c6c88d73011600f40bb91f687e70aec35e80d501921aec03f83e7039600c438c80cf07e617cc252471da616363c70544a58cf219b41428297072510760bb925e87e70aec980810709d21df407386bd01aa032435d807f07ce072c01882cd0e3203dc0868b9501122f621f3c10709d21df407384e7099203546d08dab1b520bf438e42bb820e071c03f80670d761af420e82bb1b4a0acc726808f03964a6c019810d1ade05dc1f38089060a185c724915f0952391c26484e101ce392c23e81ff07e50f9e15d8b85061a383a15dc41d00fe1aec36082bb07ce4b441878d530dc6024c25284a9265249621f3c2bb020e01fc35d86bd07ce3914049915f095236a401981ca9c8b0f9c20e8159057601fc35d8e451aa6165472e514380ce365c70c8e0903fa0df48db8dde9cbb0c34083877d1caa1c84233c6cf08cd1c8635d86bd011e01fc0e5810d01ee1c6408381c700ce022c26b86171bda35a46c2817706fa057439087950e2202e40718db49cab041c3be86bb0d7a023c03f81cb021a03dc38c80671c3239946ef8089260a1c843ca871101ce02e2722c10700fe1af46d486e300ea024418682c9066a035a1f3c2bb00fe1aec2ca841d0576041c03f86bb07ce024c2548033231e4aa21f3c41d08ba056415d8107038e01fc8cf876f1aa60c34986808907ce370635d86bd011e01fc0e580f70e32041c3be8d971c120df407392689aa71aec35e8dc08dc7041c91145e1811249a215dc293020e178415d877d083a056437142bb81aa032408381c700fe0aec92384e11aa6185c72b46e381ce132406a80c900fe019c35d86bd0dc61c640e5803101ee04341668e110912457c93f8dff1b2235cc044837d02ee4812708c4c9020e071c0338b95011202e438787970e3e377c30b8e011b2636346ba4ddf80ce365c6bc8d8d1c112e5626480d50192019c03b8b951bda3614045837d0172482493c46e381ce132406a80c9020e071c03386bb0d7a36a46d7915f252236ac17091e30592022c6cd8d3f059e02e401f84af248602722f0c41d0dc60a4c116c6bd01aa032435d807f039600c4166810d01ee1c6408381c70bc213841168d8b83fa365c6c9863d8c2e3612116d1f101ce132408381c700ce18f46c5808901721c3c3cb871f045a019c2f18d971af236361be92768c7b039c26480d50192019c3808e611c022e546c9863d1ae9178638c845d0d7a035406486bb00fe072c01882cd021a03dc07384c9020e1df427585e1020e1df48f880671cca385c7028d951aee18f6044822706fa05dc90145e1a3e2039c08381c700ce18f46c5808901721c2c38787990f2e1e0c3b9932f1b2e17847044d8b9c32178c6f6463da3e2039c0339313011218f2371c293020e36bc185847d01ce13240e38d9d0bc61b8c94884e1254d1b8e083806723c61b8c69f476f820e4aa231ec0b90e1e1e5c3b99330883b041c03f86bb0d7a0c44073841d1b4a023c8ea81cb004a04346c681070566369435d86bd011e01fc0e5810d1ade05dc94d80670992138c2738e491c8e105c3b7441da5ba107408384e90efa139c26480c901ce0c440338d5301120c0c05c870b0f321bcc6ef441d820e13a43be84e30992032420e80e7062201fc35d86bd0c7a2e546d5808906061c640e58d9301ee2dec1f892688c7b18f4968810709d21df426480cf0192039c188807f00ce1aec35e8d8b0e32072c01880f7021a38442ec93210e021dd418187951b0a35a4390928a9c2319e43368285051e0e4a6c5c63d25a2041c274877d0992039c1888d9f06061c7231ec10709d21df427184c90192039c188807f0d761af46c58e01172a36ac18380890c79362e08384e90efa1324064831100fe1aec35e8d8b039600c41668e110606384e1838dec9c23039c188871c9b17041c274877d0992039c1888d9d060e1c7220ec0e70622041c03f86bb0d7a10746d2808f23aa072c012810d1b1a041c1598da50d761af4047807f039604346b781772536071c03384c909c6139c7248d8b1c8d370604791d5039600940868d8d9b82035a20ec0e725ba041c274877d09ce138c26480c9083a0c0c044831100ce02e4385870f0f321e5c379871f1b1a377e083807f00ce) (ReplayFast.packedGroup 6 0x19b435e8107078e488c0fc92251c9237dc7078e4d248e185c3048e470cca178c0d48b92878f0f1c6d28e030ef90f1e701922486ff25ac1f48976857701fc35e8d151a0e4a2469b41ab8792159436585da834b1b341e38d52820f06ac08381a524450ace35f85a90565069615581a485671aec35e83cb0d9e2e0c2cd8dc6834b01fc35d86750cda1af468a8d211a5a34dc1e58617170e44f4923860925c234a2083c1a505663664075810725b90ace96e81ab034a13a408382b306fe0aec0758dc486ff03ac6e142bb8796158c90342b381d636f2115c07f01d634320d5c07f1a2e0a9c70641a5834a0c0c1808df6834b384c707410789ce48bc27484c923fa01fc05c8107035606941158d09054e368a115c4e900fe08ac116c2ab1a4108ae1bb807f08ca44f41538e370ac638fa0d2c4c909ce48bc05c870f0f2e1d240648311034a4a946ce41a58992139c91780b90e1e1e5c3a484e90cf219b40d28391235a37dc7008e050ac611920d2c4c909ce48bc05c870f0f2e1d24386879b0e5213a403f81a5079608ac153826f1a2908ae0088227036638042b18e0483571afc1548408834b01fc1538d20820f1c443ca878f099238546cf8e171b6a158c2cd858480ff041c03f80670d761af415d81a51b4a387c159808f03964b040188033035639248af84a9094e391c06a84c909c613842558b85059a4b7c7268e4b011207fc2f980b88357041c0d282b31b4a1aec35e808f00fe072c0868d6f02ee0aec960929b038e022c0d58df725a2383c38e86171c9a08ac98781ff2372392a115c4c909a6181472341ab820e069415981ab03e236f20d5c2bb034a387c08382b31b4a1aec35e808f00fe072c0868d6f02ee4b0492f86f30f321c2c17d808b00ce02e426484d50915069615d810700fe1aec0d581a500e64b4438e822d04561aec8af80930912041c03f86bd06fe46646d481cb006612a4270846686ff1aec049807f00ce1af41f9837f03964b04019810d0952129c26484e10956126423585f30172022490b8e168be71c2c3cc878308fa129632884fc88d7019c70c8d971af2022401e81770ff50dfe08380671b4247f46d780e509b602e438787970ee60dfc5b6840f0842369c23c846087e7041c03f80670e3236848fe8daf01ca136c05c870b0f321bcc1bf8b6d006610846d3804108f24772116c4e3232d069635d81ab020e01fc0d2822ba3c21df20d2c2bb26021aec0d5915f01261224083807f0d7a08ac0d28da91bfe039438c81cb021a17ca115c2bb03564c0411586bb012601fc35e83f3039600cc11684a887e74c041158489020e019c6d78da11b3a495c26d80e506fe2db42108da708f2106c377800d04e10dfe270876e84571aec8af810700fe019c271931f16da00cc210918f1b4e36846d48d9d1b3e010423c80e500fa1bcc3cc8745253906ae08381c706fe06ac96886e30e32362c1bf81ab25a21b8c35d86bd011e01fc0e5810d05764b0438c91f100ce08ac6c98d751c2a00f40bb808923a202e426493050b2a397a115c37f03564b4437186bb0d7a023c03f81cb021a0aec960871923e2019c045822b0172132426a84d7235508ae08381c725a21074033870b0f321bcc11586171bae35a2115c70b0f321bcc0338dd71af106ae115837f0576041c03f86bb02b206ac38c83f303fa1df48c58d9087e70aec1bf822b02b206ac35d86bd011e01fc0e5810d25821c645ec837f02b20aec11581ab0e3219e4336839907e6132c1a4808b0d761af4047807f0396043407b92c10e32019c05c870b0e1e1e643cb86f30e3e377c252846b24d6360c6e58d6688d7022c03380b90e1e1e5c3a4870b0f321d6437f82cf020e071c19491a70c5a11ac5668275091a001c111837d013a36041728d3c894b019c6c38d6d1b1a37c21f9c6bb0d7a023c03f81cb021a03dc38c8721228506ae083807f1b5e1b8c6d08dab1b52367404584d70356491c3be41ab81ca024408381c700ce1af405c870b0e1e1e643cb86f30e920fcc6bd837d1c9e09bc316822103550fce072810707e6042c6af925f030236621f9c0750122041c03383f3041201e46cd8039008208bc01b841f1b4d0fce03f80751cc508ae1bf82bb020e071c11592d10dc61c649608d8b23e21b8c35d86bd011e01fc0e5810d01ee1c6422e919f020e071c03383f3011602e438787970e3e10742528617251635e2252c067251635a220ec63d1b2d0fce0338e151b2635d4044817723990f9e7138e0b0c2e38b2115c37f057605641f3822b045a1072115c2bb06fe05641f386bb0d7a023c03f81cb021a03dc0188719258226e42ca837f02b20aec1f3808f0e324b0435d86bd00fe072c07b810d08ba467c0338d5d01721c3c3cb871f094a0dfc15d815907ce1c646ae86bb0d7a023c03f81cb01ee4b0422e919f04560fcc1a482cf17293576336845d0cea18240458e6124ba219a5cac45d0cda19d430480671b82469c8d285e3247a0f8472743f39c4e4bac6c3808b24d108ae1f392c108ba467c03383f3261a3954044822a93731af406a82cd1c210f9e22e919f020e36bc6d58d9d07ce07cc6cc43e78bc6022c0838da101ca019c56682232546366a1bfc3e7232e0f9c20e83e700fe1aec2ca82bb07ce0dfc6ae808f0e3201fc96086bb0d7a072c0868d73062a4c0403389b91bda49ac6c18d671c0a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1a170c46503f2021c1fd80e9249a123c20e806901721c443ca876505c2185c20c8dec85c307e47048e1906fa0fba15dc6bd07ce4b4c97441ab820e056415d81ab09310aee35f8107081605641f983cb05760b846e386311b890b861fd849885771aec35e8b4d16a6158c30b8e648567041c0ac930103f2021c35d82b31c02389c6e183fb01d20aec7298e5f0b2a13241bc42bb9c4e370c1fd8e610d7e102c35e8e1507962d4c3178b5485671afc083840b02b24c040fc80870d760acc17081ab057636cc6e3859500d64bec04886bd01aa0b2416780ed246d0e0630a83c9158d0aee98086bb07f60aec2ca8e090cea19b427286090bbd0aee07483fb03f2021c35d82bb09ae16541bcc06b01221af406a82c9059e469a15dc3fb03f2021c35d859500d6024435e80d505920b3c8d041ab820e05640d5846b06f20aec99c43798be6371215dc0ef009e01bc35f840b0cf219b415d86cd01d2159426b806b03f2021c1bc42bb81d201ac98081f9010e3994982856301720aec236870f06ee1e5c3a482a104de088c6f541ab8d7e102c0f381ab1b8e1b3c6e241ab8d761af41fd83810d9e06ac6ac43818d7639946ad856303a22612170d30103f2021c35d8df1070238b43678e2905c21652138c06b04e10b860358db701221af406a84e5059a389411080eb10550ade04886c10d7a479c16442b38d7e041c2058159260207e404386750cda0c6417082b3068e01bc254808d01de035c272922f0c121b2c1e586650e1a1e6c3948753056e004411381b30d92382215bc2b7057a0b4430b82a51bd51b2e70c8db507f6177e3288bda8953041c0ac86bf08160b8436086bd05e2079c254876f020e056435f840b05c2079c25483cb0d820bc4371822700d64c040fc80870d961e6c38685de8d970f2c04387530d920adc1698d5a89531aec35e8e191b6a352c1fd81ab83a226144bb81ab13150d1e03f86bd1a6e345c686861707963512159c10702b21afc20583f30d96125c98084a905663812170d3010d761af41f38df11c164b4c716882d170e2d4c36783e90d9238a43cd8747248e49f4712415982b21af418a809105920b3c083930103f2021c1708e011c4e370c03583fb01d20d1c8d342e1820e056418a92850d82024418a86bd05920b3411782f50442009c167930103f2021c03f834705c213a406b80ef0f1e346a170c6bf08164c040fc80870d761df43c780ef01ae139c2d4922f0ff636cc1708e048ff7021c0fc93010bbe1c3c3cb8749263a09c23c7c07f1a2a3434076806b07f6469a3bec6bb0d7e1af46db8e290ac616a42cd8bc907ca2e0a0acd2c902b11dbe6d98e351a910fce35f810708160fca0acc10702b21dba041c06f01051dce07692be8edf38541e58e270d7e102c6e183fb0e431af45a5471f8e2202e2366c46d05760e640c680828d971b0435e82f103ce1b2c1e586cd0dc6158c6e28e351ab11b8e35d86bd169a277c1fd82d31a811b3635d86bd1b6e353c71481d10ac625ea365c6bb1c16352c6da8e1703a20fec2b18984892f01fc35d86bd1a2e346c686913d0796125a0acc1591bda0f2c0838df10d761afc35e840b1b660fec5a6856325023812332c4cb24cd17ce2b182ad057719e433686bf0722101c2324159820e056498086bb0d7e102c15d9281095303bc03581f9010e0fcc1e582270bbe1c343cd87290ea60adc167923f095207340d881ad02024bfa2efc4cb017203b491344a981de01bc91f81e5021606240b543f38d7e16a435d8e0b1b6a385c170c3fb0ac6166c5e442bb8d7e041c20586bb0d82130c0f392810d820bc435d86bf0d7a16a415d83cb0952158c4bd8b6717062d344ef80970426350215dc6bf0b52382c6a58db51c2e12bc1fd859b1755056603f8d1707961aec940848a820f1af408380c501a207b40ac8da51b563674045806b060e4b249118daf05c2478c16484d71b3634fc1678045095e06a406e8d9882b30fcc0ac807f1a5a0a9c71b41598bbe056433c866d0be60e6415d82e123c6079c155808700fe1aec68a8d071a6e34346888cff00d60df426b804503a203744b99245091a25c215dc6790cda17cc1cc85df057518f630b92e88be7177c0838207055611aa159c5630565177e96481068bb701ac1be8e4e89531af46ac8dc503a212bc4bc448b8d7e16a403f86bb0d7a44f46998d0d0b362e0a1f9c07f04590aee15582ba878f0f2c56a42bb80fe345c1e582ba820f4a7c03f822d010e0f1c35e810701220c3416482cf23c60b840fc82ab00fe34b403f8d3709ae345403583f287930f242ef446b80fe34dc233c6cf1a650f1e35e810701220c3416691e300fe19e433686c109860f1c6d28dab1a12367469f8467095e0e646bd837d15fd0f1e083846b09ce13a436091e309860ac435d83c71c9249d472584af0ac63112235c30d0c950f1e04383c7020e024418686bd05920b3c16691e305c248bc996846b08ce122c7008d931aae0c1c1be810101c249a2245ce030cda19e41cc922f010e478c35e8091061a0b3411082c9059e0b8424581010952158c19984648953396c6f38d59082e011425780e1013a005c97a870289171b0426186bb0d7a4bfc69e84af16ce0fc4580446b80fe0fcc69644678062009c33c866d054e0e440b843f380fe34546888cff060e011425780e103534b6c04e41078cea) (ReplayFast.packedGroup 6 0x9be035826e813b021404e42b981120ae20d7c087035d06ce04381b288c701b42314099810a026224ac08b09291186036846088d301b423441b1810e06c2139c06b04e509de035827684eb01ac13a416380d2058a0afc06902bd0586034816082bb01a40ae44938116124a04dc08501350af604482bc8dcf1e5c37347218f2e1d0238dc7970e351c763cc919a8e331e643bd47138ece1e4a388c7670f151c3e3c887428e1b1e5439c46e58f361b92385c79b0ed51bb63cd873e802f1bb400b46eb8dd6005a373c6e7002d1b96372801688d7038c033846a8def0f2c0fc830307ed042603581088dc7040403491ec8d9b02448b446cb80ba4582250c093094102c604680b0815f023405743738d120dca251c0930945129e04984a6850b01cc14242cd81220b32162c09105890b1e04882c68593024416446c9812244ca165c09105950f6e35e83da8a5f1a1c29745778d7615da2bcc6bb0af115ee35d857a8aeb1aec2ba416980e205a20b8c07102e102b604680ac81570234055416b80e205aa2ebc6850bad14ce34385328a5b1a1c29645318d0e14c21b8c68906e10dd6344837486df1a241b746b98d061ae21eec6bd07b90f6635e83d88ccb023c89241c5811e07120e1c08f0385072604781c88afb1aec2be446f80ea11ba238c07508e118fe24480b88c7b1a248a64631884e452230cc0732239185603f8d308c0b01fc69645f380fe34a22efc07f1a49160e03f8d1a8acb01fc68b44a980fe345224cc07f1a19125e03f8d06892301fc681448f80fe3482245c6230d8d11ce0b9846688db16ec218446ba59e01e2233c10b02db01c40b6441d8b061b421f9c0e524bd05be038816e87df189c17743c985fa03a41fd8326878f1d6c3a943818c4e12fa1bdc773099e166c38587990e661e0c10e832309fd0de603a8472868f0b5c12342b78d6e156a116c0c30b250886397874c838f1d243cb8762834b42141be8fea82b31d9c3c041078f321c9a05cc1a51c6e0694717810702b20694114808b034619e433687190726071c35f840708ca123c05c92d105161c74110871d1c3a36ec0fe806901d20fec6ea91a68443022c38c8d7d1b0e0e041fd837a8173041c0d2815904520a9405c41cb810a037c16b8045013106960838159034a01fc69682951c020a846f082231c924c0438c8d9300d20df413787450f321d6433c866d0732389c0d181c70d7e1af42058dc301d20fec5638327056a0b3c1a48e14834b0ab40d240b98d7e102c38c82210cf219b41cc81a50116068c0e3930108ca123c248848d070207f40e580d1017e0adc6db8db31b620df437b93070e9a1e4438986ed0172037c97780f904590ade0fe93010e32088415b929906f203a41fd80b9234e1c2c1678799069248fc39981cd078d0ade1a382b707920fec93091a68793353c6e88e0b05aa01140d441cb8e3208849808381011e1aec35e81cb01ee04341e48db31b6235841be8223009209bc1f3c017255e1d321e4c6bb0d7a023c0e5810d23aa07340fe93010e3208841bc80e907f602e48d3870b059e1e641a48733078f085c0ba8d6505a235a21bcc2211be235b46e892eb044647241bc43818e3235f46c38d8103e603a41fd91a7059e0b441a48d84834b022c0d181c70e32023c03f86790cda1afc6908d1b1a0e0bf403481fd081603b468681a507f60d2495882cf0732469c247846c86f74b44036883f1b220dec20e41a581161c6403f8d1b01da341c686806903fa0fec0d28d0301f205d41c082051a6613548e6438180fe1c64683806901161aec8ea81cd042e1ce43ca87110172132426a85951a65069603f8d171a361aec36086bd2532043467f82f1231e0b4c4f089eb040a276c30c81a51a650de607c817502b9056603f8159051e0a4468f422d8092005a115c033003a115a114c07f1a3d056603f822d020e0aac0ac422180d201ac6c141598346071c38c808f00fe1af468a8d2d1a1a341c18381f306fa056469b86171a2e0c341668031231e08142334159811601ac03f86bd062208ac26580b90e1e1e5c3a4815904ee088411382cd1a2d0566188931c820f01fc08381591a120a546d1415982b24acc08341598d7e0564205810725a208a47138dc31c2a0fec1e58720868f03a406e8d4e8453041c0ac86bf08160a64968807f1a36125c8dc834682b3041c03f83c7020e01fc1c08379020e0a4403f8d3700fe4b4468b83cb0c2e1afc35e8b9704520a3c140840902b10de6083830f1062041c03f8379078f0a446904381852234b21bcc10725a20a441bc437b89ce18121bcc07f1a2e0f2c2454321812244d2083c1071b4601fc1568d08820f041c15942e180fe4aaa15dc6950cc10ace03f92ac83570c5432741598d7a0f2c31e410782b2041c98081f9010e19e433686bf0d7a102c15980c501a206ac7008e271cc2370c03583fb01d2394c72f82070732364c926837d158e0f2c31f862f1c2a4c4490041ab8566034406286bf020e102c0ac807f0d7a06ac10382bb05920b8468682ad1b750b8616786790cda0e642328565260207e4043832107f603a4926848f070218541bc8d8306f60b821c0ce0906f301ac8d343218cf219b41cc86bd1be238b497582e106420f943178ad685c311942b286bd0702493215dc6790cda0e6435f840b26021af415d82e11b6636d46e38d7d06fa)) (q (ReplayFast.packedGroup 6 0x171a802c6c3098d3e561a8813706e53e362c0856685e3189c05482f09f170fa41ff4f8780b602c27a9c4071e7f0c6c3294f319d92420423c908290d721ac14d4d21811a0244312826505e521ae04680910666209612b82ec8feb095c1ba43cf9a4201f214dc82505361fd41f883cf056a21aa1e7c345079d3cbe12182d89e530d141f88e52959b0b5c7a9481d8126023c2bc481b81260234566429b9036207436d829b0811206e72f881a90eb0fc46f04803887a171a3eccf971f1a074478c429b877a21d414d87d90fea0ccc046809105da08fc1d786a50d224a0c4014e5f8d221a923f1c33d0fc5205e19e8362900b023404781e885370a6c3ecc81707760ebc3dc8805067a3d1c3ec87e382420d8a14dcf4705361f8a3e6c24325050a6e01583bb00360ebc0a68e65011a023c79882b51cbe3cfc14d8f291e5e05d43e64e5f87760ebc015801b029a3cc404683cb1cbd0a6e16982d503aa402c14d90049e7f02340478f0d05a60b547c5829b1f0d3cc60488f311e7e07440e98f949e7f3cc404680911e2a073c79f5143891a186a89ec11d03d14026049808f201144d60948362a26707a408e8362a24b16bc15a911d891a1882804c50b0af517ae2f586809f13069c80d4f31811a02440478f31201207547c4481987e20f9440c4f8f868a3e3a811c5af0b91400e046808f1cc3397c7304feb8a0a160489b4f998d220e1a72fce5f1f32074c7a14e619cc2403a7dec6890d8d3e3e0d383d09f0716042b44f47811a023c0f34e65805603140b84e638a0a1472730cf8f03aa3cd272fc1cf03a23c6a72ec1d31e8d209e2c088269cb7470c0ae4e5780b602ba72ac63b2325394e15a83ce847708e411d86809c9f022417c831c9c97410c0e8902284030c1c10092389c93088c1234e47827e0dd2722c4ad09663dba71bc48321ad38d627384709c5f014c0414e2d8a0a15a2714c5af0b95389e19183fc9a9335242304e25807612bc04d4e1f8ac6124a70ec05d02a5380e0228e029c331e643814e13a59602624bbc04b12ed384607280789c1f04648c64e0d80d24732705c22505aa4b0a704c5bf1c0b1a7434043c785f20c9c1e392c29c0712bc16b809d241e0ca2700c651065937fe101811302e136ee26f8dba9bef07c490681609be31a6c1d086b89bdb18746f5c2b107b1379e32a86d085d70bac07880ae9bc30ad431790a89bbf0d4c1ec4ddb8b5a17226ebc5510b4d375609d83709ba3095c1b74dcb82860ec41b84dc78db61b1a0abc10d038505460ab801d02a1371631786d29b87021c045856a9b83142c2964dbd89d219326ddc42706f136de35d86c69b6b0214044845b84860b72228c4510042116a6d9c4b908b536c602d84b90842114a6d6c67d0bad369e285852e9b4b0d341ef4da38a1614c26d0c3e507a50b6e042808905b5366e1a683729b3302a40f54d9787620dd26cac4490a61364e34691949b230cf41f483869b1f11242eb461f8c5e187a6c6c1bd0aed362e19d83628ad716042b54d87810e022c6ae4d858d1a1a8a6c1c1470a6136062de85bb006d35f628585749af7198c3634d7982920dca6bbc13d0a5d0b6e19182da9aeb04a40ee4d7384be0dba6b7c6850d8d35b634386c69ad308bc1634d67811602246af4d658666101a6b0c087010a076e10981da9abf16bc3104d5d8a0a15b23bbc06b0eee48d48da9239001a09c26adc05b01591dc692d87709ab3118c6a9ccd500f9353e020847908c6352666a807a9a8b013c0564d418406044c0e146658c4e13122b7c56f0cc934fe06180c10c952e4e04c8b93043134f608c834d038511ae1fd81f308d534de0fe837d02b934ce0708047096602721f3c3e704e134c601f807c8c03157c2c645fb8bf618043404d2d8abe1652694cd2902ee06148014d299f0605fc7de4d25885610a43404d21a38209c20d2c1a52195347e085818902d51bde97b86f69a37088c10491c104dd345e1a5836e9a2b133c38e4d118076120c259807b1a1b4b2c04d4d098b5a172a683c0db007601e2681c35307bd33fe0a78157021e0dba5edc59d09f52f6620884609757042c0b84b97806645525cac21901362e4e92d8734970f109422b4b8589ca0de25c1c4e508e12d9e243859d25762d56939821896a7107c5a6c4e522a90ae616a82b88f2b1e543794ad78966026a56ac45308ae2b3631184c2958f167410c49eb883e45524f0c03508a926e61a283d092f71c748eb4979806209aa4bbc519025925ce0e6815482c71d2c8a9816292d749c403e483f8822118a418c10b02d120b63c184fa905700c408a837104d51fee2ea84568f3749c495d4799a4e201e23cbc1ef039e00f42354795a3f602ca3c9c5d50f23107c22b42b9808a089404c92b70571109621284230d011e3e0fd871c8f170cf41b0476781be011416b87668f03042c0b5477d8a0a10dc28d477ba4f604221cbd27b04dd0e3e1c78673072d1dce16784ab015d1dbe13a876ba462118a1bdc0ed06f51d9e0429210835302140d4476580d62b323b1c06b1c9d1d6e03a91508e03134c38046ef80da1bba3a9c1f123f11d3604492c68e93039c9154745899e4c0a3a1c57f242d1d0617e8dda8e7f022c90c4419860e106239cc085259902ce0f880b28e5f133499147298602493a393c07f227901f6033807c80f3019c03c407b80ce01ea0d6c0870359) (q (ReplayFast.packedGroup 6 0x90c1b3484385ae1fca081c86d0206210c4b985aa9ce70c04924497380ea25cc23e8d6f00ea0aa424390c092e711f403a8d6f12e63a126b7c48721bd25ce4b98075090e0a8c83a49739ade1b6403a89731ce6121c8264e7385f61d4c89387aa9adf01d403884871ffd25ce36c84ef224e224a421c10310da01d4038806f0bca35bc7428e9705463b0c11185ab0dba0aa47598edb01d639cc1fd897309de210a739c06f00ea3bc26b7c5e500de11ec26682a31d8e16ac039806f1da2088c0388e9b0dba0aa475b8edf01d63bd44b9c2fb03e201941be83fb04de1e748d845e580ea01bc772847b1dd1160e7498ee91d5a067c92144a985ae469222fc2fb04460b5c0d4809d08be1c0c93d827089230b4c16b8eba820b00a400c86870d0a115a081c973092201bc6b781031dd611d40ca86b71e0214ac2ac4103892221b44b98d6f00de168423a8103032a15341148d1d0bca3b8a081c06f005200640828103045241dc771410580e601bc0148019095241dc7654103819e00a40818e730b0614ac08285df96da02e22c1c58300de177c3634e738006133405e807100de00647448e951d621adc0f880eb2452188c31285d3015e3b040228e72820701c403781031d123a5475881f101d61adc266806f00ca3e0476a808906021c7437f9229019e02f403780290032188c31285d3015e128c7608e731dfa0b54257809c9f0303340378027058e18941739229010a39ca744c52b2425040e066806f004e3e0435e82cd020615922c1c02500321a24744410382060aa42c14103844e022426680cf019601c40378029004a03b47c0849716da18148c79263082e040a7c0cfbd004a00646b681529d131a1c0a9463f819e01bc0148b6d0c7e18122c1c06f0b0634643634d6f92e601bc03a92471dc925ce241807f10da12442ee8075005200647c085a11d1206542a6921b08ae484c6b7424b8052006422b85c501c601d40398071004a11f47f4908303e21fec830803f0446082437a86f90dda1c34125821906be25ca744c86d0bba12447c085a100fe01d401480191d1241dc90d4e89892221b42ee8f810b42400474485351f76038c03f807500e2009400c8153029e1a241b681cd0d8e484c23e8ffb20e207c47dc500180fe01d401480192002442c295845708a60654827510b88fa40ea800c47d20953e0603a90011f0141de295845708a6413e3118104a0033a2403a8071004a0064071847d22164384800852b032a07c40a9814f06da07347dc90769f77152c919448b8d0a122a7dccb5504113a2603f807500e200a400c8e890a56115c22986850c461b1c2d08f8102f611f48004f8188fa413a744c07500e211f49188ffa9d0b01d40399207213135c624390748923177442f8e8900ea01bc74284871f723a0c6b88fbb09221684927806f00ea3a140388f811f723e6c0bd8fa90d6e48ca929c7bd09ea1f3a744c47d1d11493e2a685e4a49b183422b4e899d1201bc0388e7b1d0239fc9218e87248f1adc922d12710e10e0e2f18309247248d4234801324d20e0c351524382fa1f0a744c06f1d1201c46808491033621b42d0854d1d06179690986c68bbb165c4364105804a00647de815282070bec03292d923c21b942f285dd02060414330523f860e4cca91ec6a90ffd401e0f89006a47700ec8fb52379fce05ec81c50119fda05ec81e47fb805200643fd4f379e6e40440e98f449e6f07540e78f36a4671aa43e8523182f6412a917c07500e23f340bb8f9a9bef0df41838df6a45b15c42c8522b8c4e02a426352298c260aa415185d91db23b04913c22323c148960ca852b0ab9488e0ca855aa39f105c2494ea183ee473a73ec5050a3539ae7358e7f1cce074473e4e6b9cd639b40e98ea09cd707540e78e6a8f4301bc042808b0f4239bc25c8ee6a443486c7724d59802a001c6ac521f8876148a90ec07103313a0e03a8e8308fa120c7db4e8380ea01bc74284751d0547e6038806f23f121b6423885f09f221b290dc47d0906434a90cc6f323be118290bc7710135484e01480190ba2115a908c47d21c1483631286c6a41304942914d4f8822353a903c07500e601bc23d84871d994816385843ea4071a4c900c6350da147fe774817d1d2547e68f891f91d0201c403791fd82ea3a4a8fcc07123e201bc75651f1a3e205ec0c08f7ea3e33e5c0bb8fc882c7058c13b51ef82f640fa8f6d0e10bc643b28f3c3e922e91f5607c8e0c8f5b1f543d651e580ea01c40378fe91dca05ec81d51e38c4a09946d6cdad06dd1dd637c877508fa1184004807aa3c30bec3b246ef8dde09c28eec67b0cfe08f28ebc35307b5475610191d1831e05aa8e6c41108ee11828e4c223238b0c2413851c189f625ae4b58786a373013c07780828edb132c2568493087e1db43bf51b7a2960de28d6c4e706f1193e06180c10c9d46ae21084a0a347158c0d951a180d207fc18e499d885e1a024b1c0bd0176108402f8036919b15c489f480d89c610bc25147df874610223dfc16b07311ed63da87bf115204944ce47bf824204a449147b5919a258c0918a928f5b1eb43df81290f691f5640687d5024a1f7a406c123024220328cfc6bd0d8d466e34d83ab0d71147e21d851f0cb6172a8ccc43b232f16bc2e3439f873e45fa8b4c4390b8d45867c691518cb6186a8a6c1e703ca015c057500b8b5a) (ReplayFast.packedGroup 6 0x40e037807100e63a3c06780cd0c9a1e9c74f40bd88fa1c9a032c10300ca05dc05e406580ca040c05e8175032902f672787c280cb393c081806502ea02f4929415b8086160a05ec19b0ea61adc72780bd0892156205ec10300ca05d4727819b0bba1f2401480190f2a115a032ce4f03361d4c15b815b004a393c0cd87530206133423e8105017a01cc037802900323aa424c8e6d05523aac07682fb00ca115405785c50ba217541678ea70d8e012411185a104923ae438787a32341019623e806f00ca012443f406580de11f473684b91d6a105c35b80f900ca459c2ac4065811601bc0398ea905523aac17d806f00e63aa403286130bb20a8c1f38ea6872f1d1c138415b804a11f472781030ea603340378027012a010c07083971d6a12bc0ad84c30c4e0b1c1548eab0546117a0adc06f00e63aa40328029003211543de85d51d4e056c76d445f80de12443f94397804a1d4c1cb847d05520a8c0378eab012a3a9c17a8842872f033c01484b70945056e11182fb0f9e117c381815b072d393e0cd886d0aa23a121f3c22307cd2e562b881c490ff0a8c75347d183e21f42438d2c30eae393a3fdc47d00491eb60ea81cf1e71066e081819b02ee1d4c3d6819b004a11fc35447ad90e20f043e1419b82061eb40bc811d00e201bc0cd47ad82060474038806f0f5a066a3e8c0e91c191eb6037810302ea3ada3a9c103023a47e43a947958a9a1f0a3a9c06f00e2040c08e81990f851c8687690e70c2e4282389c1f10be703e40af45e583fe057a276c2d704460bec3b383f307f21c0c390927b1c9209bc1af837707850fce16b8098843f07fc0ae420b85460dca05bc3230805009603a8025207602dc154903281fb145c22940b7820601d403880251f9a03e4039902f023a1c4c91783f30de647ec69b9044804b040c389803d00ea01cc03880e30302009410584ed016a02dc0f881f31fd23f647f08483090e17741f98ffb1ffe1bcc37a86f90dfa1adc8f591bd0dda1c34388821f0bca145c096801101fa09bc7cc88830a9a1f422f2c07100ea01cc7ec802900321fec22984571fa612ac2e2822309fe0c8c12444ed8e26040c0c080e3007a1774760420b804a1c4c0718103007a01d403885dd05522e547f44025820607540e687130302038c03a80bd00e601c40328019090600947f48fd91e5a3fec05680ab09720b3c1548ffd1fc23bf404584cb07e61bcc37d871d0ec2082c1934025839a040c389848303aa01d405e8073003200948418f4f212602b405582a9097212f483e90970116132c2768eb120a6423c17e875289db0aa49324025820603e40e6871309063a940ea818100ea00947b182a91eb61e541f94025819600940e2871300ea01bc2f98103023a02f40388019015a02ac31384ed24a20aa41ba85e51c660664436921b0d8e1eb42d084b90a4a15d2276c4ed1dfa02f400c80ad03e2120c0c080e300ea12e499990ee89db3bf405e8019015a02ac31381f1090e0604071807500de17cc25f81050d8e3c0476a84cf09da132c27791132222168443f4f0181164ccc87c4efd80ea0bec18390b89dab07c40c080e3007a01948fb4ea5839e07340c080e300ea02f4039807100ca006479b9017203a3f1481380ad03e212e481482a90116132c80c83f305f647d25cac1f11da91c960f880e31da91c4e03a806f02062e547818eb310da165c037807500e23a5c0f880f902ea057c90587370e4a1c4c69385f3019602f4012801901d608640e681d5039e39d475280ad01560714313855f0d8e168478284cf0b0934060ea8d009d6302f400c82e501553a0e04482270dc9340606e809a972b01bc03a80711d2e05e429a811d0337066c3e147bb8c4e02aa2c1c1d51729092e33d853082071eec125807500de34041258102832b01d40378eb108ea3aca081ce830b06065408182b69db70aa475541038f76092c03a806f0206340677286b588ea3b8a081c1030afe1ad442dc6c30b511c9e038806f08ea3a5235ac7bb0b06340408187270d8e1ad474247278afe033c065806f0052009435d8b6d231e1c9c42d4d0180de009400c86890d0e34040ca81529d9b3b3423a8eca8f77120c3dd4ed582f63b065aa80788f9f0b5c04e47bb88fa092c2c1810300ea434c7db8ec1209601d486986b71f6e06540388ffb0afe05ec3e885a90dba0aa43dd87cf217a3b0e32883fb23113b0635b92229d770ddc3b1424b8b06491c1254e858a6a1aa443847a785f6178c3d387649bef01c403781f503fe3a2a6b8c6f109fd35be111826e90bf0ad488f45e78c6a179a3d0c63507d2464a125c58300ea01bc125852b07073a0423e8fa88497040c12584d90052006422984ab00de160c2bf807300e211f47648e930f4207fc75680eb0b36217c2d486b10ab214d403281731bee0e0c438424b820601d47d4903b0b3601bc03a8ee523ca092c81d47a588f2435a2c1c10300e601c403785830bca1e946b784d91ae23b7c74d8ed101da0bec3d182a323423b1c8da822304de0df477a4d7188f635be03a806f0afe3c0c2cc85a510bd1e962f2847d090e01d4742857f00e243047ff84cf05f60a8c6b885a5209a166c3d2875287070e0c8c4458380e201bc154858300ea01c40378d6f21be3fa40bf819f0f8535be038806f08fe067c80887c28bcb01d42f2847d1add3a26113876492e7)))) (q (q (ReplayFast.packedGroup 6 0x13dc62552a785ae0d9a952ccaf198613e460552a38842129a65eccc32546182c65e858124054a8e27b8c688adb068c2b64a2f945e333c3de8b2ca54311242988623005219f42de842f07b62dac08680d324f2071294fc5810da94a7609e8532a5371ef45a152998a86302a94bc58119414a461cc887f075a05aa946c24324bd4a2e298813d0ab54a2659887bd14654a1634e85c10d014a0602b927f81e202aa93ec581196549be33d867124dd49e60498d83006e1084263927783c214c293ac65f24bd49be1418608a4db084c201525f86ca497c2e5526b82420772933c50b0a5a369c210926580be1152931c4331c5149861d49188a4bf10cc08e8530a4bb08fc811525981d2489a92bc11d1b15494e34e8644a4a30fa41fe524f8d061af41a9869b0d013ee67dc82c6a493448c12189d4a48f14146545243887a39f291fc5af00ca274291ec43d08762fba7dcc5bd1f7148ce29b843b0a3548c631d922f8d261b42916c4370a6e39f28c4c281231148a606a8035058d488e21e8520a427068c1ee451f8a7e147a903c3531bbe1a6c1d38499072147e634d83a7072147d620182df03aa0d9a8f2c1bd0aee478633f83daa3ab1a741ca51c78a7a30128e2ca5514d9470e18a83d8879b0a041e651c184860d82684c2431a1146c602c80b0a34b090c81151a3867a0aea3dec2430f1512d621e8d5f096a0b543de499d885a26728d0c5b30c76186a8c4c69d10fd45d604b84b4a2c304a4742511f8b5e200a889c23f06c144462448d5ea1f308fc2e64e859d0a1482873c42709be128a79ec25b05dd3cee79a8f3d0d9e3cea85ec6090c252506109820f128142e635886c69d633ac44c35097842622b26c1c44b1b05423e1d1838ea0fb04340a650778d0e36da838c2e505c60aba829c03100660b3406a8b6aa04f03440699026a09f04741434ccd806600840a940cf8c763332014c029019d040e3418102a0032b148008ab8a0971a54822c3e90da5033e0678b6aa06714f46c2502f82520a1a814c4e3062a409a6dacdb50c41409e166803516d5406629e8c0aa02f14e465750138406044c0e24a5587d22952808d12314a940066d58ab29fff068c1ed4ffd8d6e3ab275ac3331d693f8664c8635192930ae317863b18550efe1df840899cb18bc31d8ce4992f18bc31d8c969fb316046364e9f8a763a7a7e9c54317e9227e0948125113d3f362c091749c6f38dc7744f838a0a3e0a3f9c7f3033d3f1601380cd0599371e3418dc69f7706f40f34fb9845e175a7dbc79d185d3e668938cc49f0314dc6054f5b8252205a7a7c44d1e73099c2eb4f2d8cba0d8a780c9bd0252327277ec63523253b6e11f83669dab04a41b34ec38a723612760c5370a7230c275cc43b1c513ad612d82f49d63084447c4eab846a0c4c1664ea9821a0552753c21317c53a9629b8539181d3a7e29b89049d3b04a42914e8f87ca4a4a746c51d1d0b197c1b14a7f8a6e14e453f4e8381ce47025c9c0dd172539b6103817096cf039c5b3482b821620aa05ec0e90179056e06e815a8bcf1a4c2f3477581ce1dd23b6c4130ed9392621c900a9c0303b4700420180d60802380c0e70e011f3e02287ce9b5f01ac7414dab8c5e45820fdc1fb234536a601f8e4895af038456b4d1181c234423cbc1810f2d1d36181874c8e8b03ac3a2474181d21d0239fc4d30e7d1ce601d87388b07132c2c14491840a12426cfc2051729066e078819a9a03010c6804d9d82264752408c0870d76022c6d5915f1b5202246cf92d11b3a4c7c6d786750cda2042734c6bb0d7a072401991d301a62dac05c4e11869a0f621cfc13b073d15be102856e8d930c4c3644849909238440574e5d80b209aa727cc510946142c709c4210a61384600f8021058e03542514df78bc61bba6dac65b0ad9212606080c3058e00d425147f99092222c40488490ff120462f1860910cd1fe63fc8db5095618a404580890c4216cc4084db58c4a359c4444849909220226acc2430b9121263fc84f51091351608e8366975706f436647f9811602243fc8623110f214430f88528ff31fe444488871017022c044861e8ff336d43fc8627101521fe1a983908ff3359c3fc480b9ace2142404c8091015204e2a586b89013202427a881490231834433480b9016188c4098d67102121b60bd923e9087470c03d47fb869a0f6a3f9c16f175606823e4c4e303551bbe6ac86ee8f8701740aa47bd887a38a23d6c8a3114214f445847ab8f5a397480947a9a3e23ba23d3d1f11d2647c40be8eac8f47376c2e485af18c91e7631a862f1851125e01d84968f2b471c0b0475384460c1c137472781de3512366c50b0aed191e10281568c8b1a0421285dd8b8200da2c1c413095a124a25bc5f12359126611a86cc892f036c709807889231384916445f807a38421f9c64501aa191a1f3c6350da50ade376874683370b8c0cac05b0155041602a808280cb0cf433040258bc6471200cc01900ca009423e807100de11ec74d41038db21b1a00cc01910d902f60ea83f2803314d4038806f00ca1d4c0128029003202f43fd86b705523a4408185d108aa12f431382a31cd23a3416b923c820701c4032806f0ff61d4c24b8025017a041435b82a91d2201cc74782a31d1a088c36380ed099a01bc03880731d1e1b742d08e8b1d3a37dc08185d923c21eac3ce8ec30f51) (q (ReplayFast.packedGroup 6 0x440a986cdb507b60d3498650c58c5e0c8c862531194de13e4531530d9f72162c35b90cea61706f46c6857b09d64b8209cc139014a07a2983c1bd07b54b3625d81e6a597090c916c36115ef19742e44a7b8b5e18724ffcaf713fe1ef453d5191887639f28c3c125102d40ce31486c6a02f07940f38feb80ae054a7e9d2cb17e900a67e980290ff706f43fd4ec1a59a301263dd2e10af5316629d88f48417082c1b84c1b822e05b260bc39d06e12fde1da8dd48efb0ec46ea44a789c23142014c61100520d348c884a68b3f07841b944a78c224c2c3088029069a129c2cf877d191231ec61c92c119151df62cf8611182e2fdc6748c591836405c3be4c17982240cc6654bf78b3e1844014834d260e2fdc8198c5a97ef40cc9608cea8b3f129c308859f17ee305c5fe91871935305e9868c17091a461c6214c179b56461c64e459f8c22167c7608c171b0a336260bcec11b0a30c49168c688b3f18442cf8c170a6e3614654459f8c2200a42c08feb0a6e48b46c28baf0b3e08548f3891d073e2c1a7f5cfeb1d862fca5fbcbf7186d4c3696e8be4982f3b0c60b530798362fa49608c1ca59b14fc49752cb8a8a247a800c34d2612400470852ab89ee13cc5ff4bf789e62fda950c62f209549163498c08a46318d43294fd38c223f4a8f2c6c30819451e34a91318c5e1b427e9c0291b6b36d48f24e0589c2128a6dac1bd09d60f74048917d22e136c611286e70eaa4b0a542c3bb03410fde10a8402805300a454284a71b6248c46da83f70a0a079408e851d1d8214dc5f99131186536d60d18f83195136c66418c8d19364b746214a85894e17da53fc48d1b69211e34285b91c0917de7528d848a2b11142eb444d8c46029422684c687ef305c27c8cda838f071c1fb42c394fe2a3a014c6230052129c8f281bd09d6164c161849b0af6140c2198ea50d52146c63c44eb818a4a82161c49b097d01ce0468093098500a625380290aa61134222930b1fa601cc8a382c3108e451c2e786850d7a1a041ad83bb02a50b0e2268445150a0b0c98483db25ea06e46ff806f033e054a161c35b02a61014155819f00e237fc97d407380523f4c25385d50b9e20142c5844d088a079428a81eb036a06e40508db1259a01cc33985ef0bea17dc2759245004e08f416180d680e71a1496592ab229601cc03a80cd0c961822966c69f2596491692292f4a38f4c1c8e34fd3a616129c01485530866377c24c8ea51fa604749665001a0024bd27e9d1d703720e8c982840505560682752d1c71d4a3f4c63c51c798de471c65952cda3ae06d40dc8ddf09324b3434585230d4631e2985c6df24f14c2604783daa60f3a9497b8c78a2534bb41ec4029a4f21b7c311912900514c168eb81b5260705ac1c740298c46131c04680a500524c0c97a4029805212fa981c5bd04a2175a894c5bb0bae0a8c14f8404950b4b2c423c60d0d3d14568948514894f2a142278447094e0d340a4880506e6095497a80198032211a253c4a7150a112453eca9f14fa13dc27c8a72a60329dc2a18aa8a5ff16cc316861ca5174a2c2964a8597562a12970c4e10b254afe53b8545119529f654584f314f92a163088a849f73160454e4ac195162ac496e8ac0950b3ee409e8a850cfe4b82800c0cd058d2a167dc8149027a4afc253900125fe2a142a388ca950b2aac5428ab525822ada7dcd2bf0a6219ec33f8fb90a6614d425385d306e64bfe354900195862acc546848d20013ee62eb81eb00b202bc0608fb907b14afe93c86df257e4bfc97086230cfe0f6c0f084c6a5ff156c29952bf8c4604f429881e50cf6363c15292bf1bfe0a8c0cc52bf874a4afa97ec0af03d54bee1ed83dd01224bb297cc08f01220f7297bc5470a86241297ad2ed006e4bce0dc83daa5e324bc2a48c04a09316642ce9048a5df411c2cd9102a5db0d641ad8036a5d71a8c974c69116354b8e09691bf04314b862ad852c894f129c5d5c50b20122eac0de857b09c24a842c952df8842128a96ec48d1f194b2e34286bd06b216f4340523199d6316c27a8c1ea42b12346d54ded80d2485265ecd850a86300a633c5b30c7637b2253cc672596129c6538c4589ee3112253c4a722cd319e89392cb094e16048b38cbd1f1a48c42468c670c5e1b4432a92d38cae18742b492138562484a633cc6b0c16319a968cfff0ad14b3e24691a0879b1a741e652cba596327a966c353073221fc1d2816aa59732bc25391671962311c898c62f091a44c430d82b10cb60f74963c1a322554b062468deb0c3d4afe6ef8fb9061a101295ec3531bd54a968938c5a894f024c25384e109221644950c0d122e149e63428623233d48a68938c8c894f129c5d592a5091248a43058f8d2342328a914d2a5094e2eac2448f8d0ad9444e16886529f1b15ac7c681a30cb61884709c2b107b915b68938ca8894f2eac95284a7091215b419e8e13067a188c22492a12226175a2b6cb350ada2c9a253cddf24f2314491484a6a54319ec95052798892188c01491d71bbe06e47dc80d505862dac21692788adb18bc30f861b0562196c2b683dc9c270d8c253811d085a384a948c69b06a60f641ed8499036a06e4948529d8a9e4a728fac62f0c361954369513d864647d216ec36505ba025489e52b3823a0792958c32324d94abe1918652a55b090c6ed52ab8d7a00dc1ac8644a553) (ReplayFast.packedGroup 6 0x2ad48e08a3687730b0c16e867f0772151c2fb85350a5e14b409e84330cae2734460854913f9195e16e82c3069a2a7a2fbc54705860b741a992ea87730ee43be865705860b741a985f713aa28444e88a290d22141491f49d5964627521dcc6570b5e0b0c16e8353069a0cec5288a910d2217dc9478aaa85870b7433f83b905862a5c50e85350a5e04f494c89510a8a30c250ec2dd0586287455b8353067649241b04ab7943a0b0c1dc8a43152e0b7433f8c44943b0b0c16e834d077228745614a9785860b741a9834d0cae1df429c8a15952e2c4c3de8a14943b0d4c80849cd848638a2441c33b23810b0e16185470b5e0b741a9833b0cfe220c9468c4b1399220e2a382dd069a0ee49808d8485870b0c2a382dd06a6469457b89cc8587151c16e834d07720b0c6c245f7a2620b722a3c3b9144e151c32b85af05ba0cec33f928c8a8f0b741a68db485bb0b7465782dd143a220c2a385f717e236122eec5bf0bb9249e931853291070ee416e8cb28f7f4bcc1ec83db093206d43df477d8d52195a2fbc3b90bee195a2a3c2dd153e151c3be81490d1a0dcc35185350a5e1434493477d85ba2a7c5fb854705ba1df45608c6e8efb36142a34569888614c22a3c2dd07722ae416e83b90cae05241b9837111064c243be42dd956e2eac2a382dd0b0215a4625c54313f115a612183db06c2068c32f856897e314d412183671c5204745f849cda24627322a3cbab0a8e0ee49804bab9b0a2ada16ec2dd175632f455b42dd956e1a3462582dd0d4614e463642dd956e06f41ef82b105ba361457bc53914190b7612181bd15ee0b726efce09250a4bd2625c547260e2a72622c24306ce0d8408e865d14aa14c255bcab70cae0ee42a38aa90b020f6c0d18a270ad2090c281865b24e92fc62198532956f195c1dc8bab1951151e10586571d86151a493c24f04ba4002105c14904151df61da825d049e44842ad852e8d4f093c12e80368a8f195c2a3877d1bbe2adc49386a716252ade2a3925d22b9151e98386570a8e0e7c55b8d848a8f36142a38c4518960fa4346929f17e1195e32b87fb877200a465d46578772195c51d87fb1572090c8118ce89b6b0ee455446578772289c6da83b9218a1fec8e2833b06a63a346f38f83034614142d786611f1a195c34a861705ba29628e2c3b9198a0ee486287fb1b6a0f6c0d18f83234a2aca898c67f26151fee1dc87fb19d60ee46748a3b1fff18bc65b4ddf869a1df49798dde8ff743143fd834d077232a47ff8f829bbf377c1cd8499260943161dc8c789d1b4a6c5614de7a5122aca661c7190dfd32de811865305a229ea626c25d06e521c617c887098972fdc46d4c4597ee23ca5f8cb0b2246151c5fb89209647090c714851906cd2c860d192b2958315044974ab78a8e247a536ce271189293621e843b17e10ee61dc8029195629341dc8cae8a3f049428f4a4d877236d4526920714da327c2d78b1b153e32c434a833d0c5e451c3308561236529361dc8a6d25222ef455b8a4d0c5e412c58d4ab793a24a8451c4a6d877238441588a7b0c5e32c2526cb350f7a2ada512c0a503d527563de8b0c827306f424e813925d90ee60148a25196e00a41dc9207144a36d44ea92970da218bc65c4a25877229346da9207144a288c3de8b20944b481c5608a6d144a1ef45914ac1a40e286c3de8b18949b0ee45608db51f72481c52686d1154a18bc5534bdf8afe1b52560c3b912f31b6c1d9840887ef01744bc43b99b6a00a41fb83b91942312496e8cb687730fdc6da8c4507722f7c6618a05189646945604bdf988a36d45ef8bca877331141fb8c4d077112d624684b4989b3134661d2dd1985316610a8f8a87730ee46228db517bf2cec898456b851a0e521dccc4517be379c1fb83b9188a2eb42468c59176205240f281a30ad5316662c92429bcf36d45e58c4587ee311453692a8988b36d41fb8c448caf16046f3865694db16042d7862f25a61b424f7c53b137f049474646579f06484c30e43f787ee00a46da8bbf005232dc94889ee87ef26fc0d18db507ee29b432b8b3b194e3e0c2b48c770a064c4252ac4330b95195e52a90c50b023e0c2b485030cae4c44368862f18e943161dc90c52263479c9488b18a18b0c8c7dc8ca5048618bc16f8e29236602542198489098129b68e28bbb0ad23e0c281931117610fde6da83f713d2295653691e7252227321fbc9bf034636d452a83f71676479c9488b229677160465343f79676479c1fb85690cae1b44317929116410fde19183f712592cee19183f7257d29565e291c5177615a45e18657226126fe0148db5137e4a5c5df91d713aa27bc36a83e9167527be94b89d50daa0fa4368862f1679275634a8b1c937f475c6da858b218a26fc52a83db07ba0cec15889ef07d20b744ea89d7262718bc53d49efa38a0b744e589f1228e27ba52acdb50b16431452a8db514da1b5434a89cc94db160450d4a55937e090c6a281e4937f475c1dc8fb926260f6c1ee8359058e0c3418a8a6d137e2952536ca6d1492451c5375313877229347dc86d4949b1a5452642dd84860b72988c13d261b153c29752578b5e1982862d0c507b6495c0f252bf8b0224b28e2c581177543161ed834d1e8e0d4c6da858b1f724afc1ee9171061a0c548e29311137f0fa44df90c514ad4afe6da83db069a3ee42c5930d257e))) (q (ReplayFast.packedGroup 6 0x32f635e8cbc8eeb1a6c36c83ad203113b606d84ec86f707d41bd476b8bc61dac01242338906010403d40b382f61dd423e91530166004c0028d4880a7014c119505ba54e100a82bc6870ab238e282ac051010540662a886b8a02f017c229501186a20dc2800c2bf07b93ffe2a6852e88030c8c2004ffb80b6017c0f14fd987ca1b4a7e9c08d012613127e7c165072902be07780ae9f1b19f433783929f0b47a437a4f83818a164a7abc5950b4d275634689d48c07180c34048d587ca2352560c44f15813d2e02f815297ef09a45fb4e9583d6079c0998e949d8747c475691fd1d013ae622484c69d3f111c28685309d2b023c01b4acda1362b3482a4e8da18e436436790da9a8b024c6a249c9939242747ae82d520b527264e482d105ae3d5a4e4cf4b05a6415a275c3e907ca27221e8c3e507a106ee0dd84ea9d0f164c2bc4e29861a0b12704d0631ece0b5c8584de7840605aa6efd0ab1ebe0b5c82e4ad7808e2b5a6dac22f059536461a683709ab3080c08981688c7f18fc0f381eb011e32f4086805f01723516210803699b7336c7ce8e8702f63e1266dcac31d3606047e74ac382ea05dc75b49c79586271a65ec03500621aec8c680d30bbd32de93e8ca88ff702fc3fd4ca58d2a364264ec3e507fd320e8858eac989738142bd4c45836e15da60bc1b903c92fde89c8af117ed2ade34e8ae70d0127ce4f98ab697ef04cc1b84ac987ca2b225f8c41f15e12eae97b92f096cf42ec83682d1214d2c8e08b8680962742c483182d1213d2b0e53082b515852bde099803693ef27f429c89f695e30d3c1a880369583111c5604ae786aa2b9a574ca01147614dc50c4ae786ae00da560c14915552ae60c38b66956f2d5c1f88ae8956b3f646374aab9f2a0dcc1a78036952f2b9c31d8ae494f305241ba4a5ba24200dc09a852e94ab02a42614a5182760dd2524c67f07211b861f286e0946f433485883fb207928be95f892e93ff3a7c7e949f387d20f9456c48838d36220a4e6c10f02221a02493c68d1399220e1ab83908fff04340f3466187ca3bf2275c5130aed0ee652483f114b50e7e06685351106449c066853509d60e7c5178cc4873f449c066853509d60e7c5178a26873f0e7c27587ff124e03321cfc39f09d60d4c1dc439f819a0e7c4f9866119890e7e89380cd09d60e7c51389278a6a28ba1cfc4eb019a27cc1cf87ffa34a1ffa1cfc39f124e27fc2a08fff126927fe7ff8c7693e7033429a8a2f09d5249e29a8029124e0e7c4e8cc79126e14fc60749278db237c2275d12709d5224e29e8549123d198680c8c7489d713ac4498661124e27cc52292a113b1249e33087ff0f7a3ffc5a24893819a14d401486bd14f2040a2cfc67f0a5913ae0668535069a00a42d585a50d8613ac1ed81bd0b2a035427088930b3e130a449cd691c21223674a847d1ff5220e01487bf8dba16aa3becdff03c9033635480cc8ac306f42bd420b85ae125a066c9ff198a03344e883530ac24c1c4ff820b112628dc4418927041627fc2b089d106a64c1c51b88831a8915864ff820b112603342b08a431586090c1b38361023a197452a85328ac303344e88353260e4c244ff889300521efc09e852f0a6607943be850d089606d497a85a50b2a462c2b047bf819a27441a98893111a14bc33887be911b00a4066820b13fe27441a987ff11261a1c0a38a5103c229e454b877d111a184a54bc529098d29e636185aa94a30f7c0f382b1012a116c53d862f148928de5628ab325822a324e8c20b13fe2742519c6511ae1274633089d10ffd28be0148a158db2466a4ffc0290db2224c2d549d58d2633024e8ca2723820cf45924893819a00a42a5820b198a00a42a587ff1106408a446d3090d7a377a441c243144d1ffe5628fff138d1f7e25e81ea8efb224c4468fff0ffd19867468a428ac313a493786128a8f12b474144b5883e11ba105c0cd069a082a16ec6dd0fbd033635480cc85771a9c1b74139887a151a066c77d11060d4c1a6833b019a0b7409c84b52512141473e843d18d22c1c2d782ba896b2a3456189c7096a2aca16ec67f13a904e664d8b17193a320c2d782bb0c5e46cc2b09146819b0d4c335833b0cfe00a435e80cd0dba1b1c5198cc50b5e27344e882dd0cc103361a9834d067627fc06681390b5e331209cd28905ba273433040cd869a0d6c33f81bd0af6024c8b880cd0272405a4ffca7115862b149508a5893ab06f42bd809322e203048a6488393aa220c1a9834d142a28dc52889ff145d294601486bd02060cec33f81bd0af612ec8994a37869a2a924ffc50513fd220e0148353069a294451b8a79152e220c5554a7994f2286c1218eb904861e2c5784aab9cfa10ec4fc4a97a32229da53cd19914f129461a68a0d0b5e35645474a378d7a040c33f8a33837a4b342bd4a29a57213fa4ffc51b087627fa50ec57f0b4527ee3178c9c93ab00a435e8629020513ae0da84ea93a328cc7ff8cda939b1a54592477d8efa273463a9191181527363be89d1139a464460649d1939a46643178cb713f1273663b862f196e28323bed3070efa32923fdc0c30b291df63be8a0f233227ea3becfff194d195e3078c7c8bef183c595454788762fca16ec50518f10b0e3168cb680530b0c0148cab05ba0b0c0148d850a86301a1dcc149182d0b763fd82c385ba0cec1a682c30772) (q (ReplayFast.packedGroup 6 0x30129c7d3691e2602fc717938ea7270ab494453919e1e133407580b327094e3e3a98f10a71b05ec787538b853e3c429c4c23b059921b64368f0ea70f03949c2cad31ccd4e0e3678f24a6ef136c26b9376851f0a3c78c538193d63c729bfc0e723990a562658413092909de14a8f1882c73c5c1548f18801b07f4034837d001a48e4934927b002209da006c00b001a058a591c11516454df67908dbb1e3d36fe2678dbe85133c641448f10a6f701bc07980d6a6f307cc17e871ca6ef3c7c3188f20a6df17c46dd51c185f6133403680ed018613a42718f251e42022c78781f5247248d48e0847508f63c74791936f02094dd6073807ca6e73c5c1538f1887130e2478c4e8981123a22150cb5d05414dc62f184db246a49ec231801500494dbe0cb8f1896bb03b4184847d16b90a8673382a11e310f3e001800d079d4db678b82ff01da11f45ae936b9e264da614b8f189f9305bc78c8f7d831a0644733847f1e452b9678781ef1bfe3c32571c0251e3d2b4e1568f188ee703b4268865109fe1dcc19445eb8bde17aa4edc47508fa3bfa4e0c36f22fe01740a747d9868a394a2d8c5b10fb1255e4ab8ae307e22d3a4abc3e907ca2b424aacae507d20f9456944eb89d6272c1f889da916740f4756817f1f9106160bf8185030e3df244cc8991166255c09289549167048409189c0913322ec44c8129116548de91b8ee2a6cf12cc2568f2092d7039c4b584fca6cb245c543c125150d4d8e266859d08f614029b0c05702a936ce02d86850d0e36ca996c05f02a913f625684fca2a707dc8a9815e933f016c99649659156267c092896491ab235446b51f38232070a564c3e9159106b608087030dfe1c1490581070e1a1b8c8f981aca28715442c55009803e00d422b4fd38b66450a7c9c14910093ad63118eb48f571eac7c94eb588923f4a74ac6251d69008e8048023011a00bc015801b005a053c74a81529d0f03240628093011e3a1a9afc2b514f54d7604680910d860bca66ac03b19aa3e72435cda510d54d6e11f82eca6b340dc0bd8fe49f2305dc7d24d038122023c6814f379e6e3e429abc3f10da94d560e88218a6a714ac22b4f8381923e0a6d2c091011e36929a8cdbb09850d7601a803306b94d3e12b8a50849711241258d8e9f8b0bcc17a8fc51aa94d360198511252315ec9488574a69704f46cc5349a6920b048945349806e070497d53478936161c2ba4f398c4a113c79c534585e64d0e07880aca68316f41298d8ea67f095c17743438686047c1b14ddd88fa3772463c8c711b604a444d4273844609ca99ec0ed064d4cee155840c9c570c2417d8e2aa673088c99bc2fb04e14cd61518d1ca42f03848e084af242d4cce92d809aa6630a14157532fa24e32ca119c0e704654cb634286870f214cae4698243129d4ca64d1812512d14c9e5548125126d229646588a50252247a0e3c30706fa071c13a43998d3a0e62992c69507e21b4a991c3bd1ac9426e18d909aa63f15ec3238574a63b0b041ef49e1803e278298dc0e504114c5602b80b0a623120c85f530b889214b2982c20507b5494e5739252a603019c980434186820d8a980c06900da3a5a3b3c3fb05fa1d9a013c035005a009c00f9128a5df153429952e381f207c497140af809e02ba2efc5df084202e2806c05f0a593cce317861c8b634bbc8068f32886b0b5c00a80090e8e496c37687cf049216c421a85c6a5ef04340888576a5e70e7468b52f183de07d40f99024a5df07547994df7860e09d25a8c67114912b965a883f115c92d7626d8df696b30ad45ac848d16b93e7606d807c9f370c541664f919f223c7a7c9cf231f2607447ce4f919f3607447c84f339e82073c799500d83a640323afc70d0ebd47fe8ff818702f63fb2748ce91030e05ec7f14e919d2205f476f52eb8062053296ec02f08a94b5608081aea5a705cc0b552c184760b1295fc4e10ae246aa959c4e123554aa636e840a9f8707cc7e152a7807601ea94dc69115dd4a664a7919712a14a3e0e189e3803a4a3a4e2c9c5050e278a948c20503850f1e103816e872f089416883c686030c041cb528f80661152946c03500660d74212528982ea3c624d8c08905f20b448d349938bb2088c1384989936222ac10a89889323264c2c08990a50b1b642d54ac781d62b1a939d04925dd379e0898de6a2b701448ad526f80a2054a931c16f02da02fc00e8082801f003c00a87649307260c10a82131149260e47a821113052f6e23d8bda9b5f108470243979b5e0e5a92ec6c305dd49268dc82ae883b18e420e52438b0e168a708ce111aaa101a91fc14306e913f626584fca4272bc401b812f06e1481e27084a0a3fb44842964f538c6a3d4a8f8c6db080d26d689389b4874b0e94202439b873645fa8f7c39b1a2d426e2d7909b0b91475e2b19014894b03b425246eb8826013437551cd80ce4b522f9c1ff0be5471626691cca383134c20b8460a31703ec0f781aea2e3044c6cf514da10e0df486643e387c60ff2899c1a325250ea61d4838ea2633fbc8f78eeaa21743442f190c88ed7136c111876aa18b038c10b927300f5427676485e31dc9426e53d823f05620bba82ec6870d02149c1b943bf8db60efa05ec0430179380617f8e008e2705d43894665815219927a7c6dd0b51375e3138f4e9b1f188c6c747cf81be1f3a6a4c6d91bad) (ReplayFast.packedGroup 6 0x4e1c033800d00160c3c38e92390de649ec95d826f02e60df400a430f95a6399c23e816326d23c4c17d9387001a002c0fe8f0b061e09bc8f586f325a64aea187c1fd1e160ddc57242bd859e0ca2153c47d26e90a86241936712d6104c9ba862d0de61c6424a428f844600fc9ba82490e1e1bea144c17302d1046e2668475107d045e78f8f1302363c4408b8f2716ba4e1208dc2fb00da4e3c26482a11e4e138c2748f211e4a022c20b86031086476a08bc2fb09c63c842748f250c06022c9c784c92382399c01f8843239900560b58f0a801f107c25b400d85123c7c266800d001e3c9c18e938f05123c7c08b8f0b051e03dc78781f1016638349c98e66801f0a2478f80151e26178c9c781171e160a3c0d9800e801b005478982891e3e045c785828f271e046c79385e3001a3c6a08dc0151e26045c785828f01ee0c5478d8f1503fa0df42f04015854e3c9408d83131e2a0c5c7938089051e0c3c78b9387022e3c2c0348f1b03fa1c540ac801501aa002c2ca4015802a3c341448f1f0abe15c439f8f2082370054786811b0232045c785828f01ee00c469d8d39271e0af479385fd063a0a141bb81b324d10af614c8e6705124ad478f42a7a6d63c3c15e8f1705123c7c1968f270bc6045c785828f1e320e5c07182a6872f07fc007432d857a3c5c188831d065a3c3a18ec0151e1a00cc018808901163c5418e8f20865b0af478b938f022e3c2c0ff828f01ee38340bd9289054f0a9c73342bda70a4e1c08b8f0b03fe0a2478f80151e1a0a3c0198031001e178c79382bd0112022c78a8f21062a0c7627182cd03822daa15ec1171e160a3c0ff80f7271a3832007c777001e11a200acf1b002a0af478b4015802a3c9c08b8f0b010e0a2478f828f0056002c188938f063a4dec7338f0f02f61334750431d802a3c9c08b8f0b03ee021c1448f1f00d20a3c26484e30e2a3c843bc84170c06118215ed38726d23c4c08b8f0b08320a242668f1e802b4e3c1448f1f09b64da478985e3022e3c2c0fb808700d20a3c18e8715236a1de4012801508d10a2615e82890bf23c4a144c1171e160a241be8f1a857b00cc2374289806611bc5cb84e51e4a045c78584c903fe4e3c14784df1e42022c034831d236a17642fc82751e25088678581b383e23c3a0c6c37d04dd045e01982891e4e045c2ff818d05123c9c1888f17062e3c4c03581131e1a3c6c18a8f150796089c9c38463010e0a3c07b8f19055a399c11081731efa4aec78786f30df21bec1fd8751020e1c743868761065a087415e81b309a636aa110c18d05123c9c18b8f1304420c5478a810906ee002c0b74221831a0a2479383171e2601ac0898f0d1e360c5478a83cb06223c5c9c3846301aa021c14780f700661d1c93d91e926e648e208bc18d05123c9c18b8f13062a3c5411383111e2e4e1c78d80d502263c3408b8115051e34ec69c85d90bf63c7c744822104e10a260c682891e2e0c341878f151e260e5c3a384d70bb239ca26bc3970e8e06341448f17061e3c4c1868f15044e2b8c0c680d500660de21cbc1131e1a06341448f171e360c3478a83cb061e3c4c113846301aa0a3c07b8033249647a415e81b30c2e4db2144c4d71e26044c786818d1e360c4c78a83cb05120fec7874289a70e0e5c14444d7a6ee4e1c231806b02263c34043828f2472063406a80330016455478f85e326e21d8c1bb8fc888c7044c6df8f0c84ef3c842ec8dba831b3c6c0898f0d022a03dc018818d09ae1cb413b84e909c63c9479081fb0796118a13bc4d70e5a06349c781131e1a09dc7898117022a00c469d8d391d7617642fd8f1f08c63a260fc828f01ee00cc1e58e8926e706cc269936d8abe2dac7904ebb8c9a0632303c57716d517fe8d68f1e89af04540c681131e1a07e4043828f04ee3c4c035938f0e3e13243a580310c9a17647398462831b4e3c0c644638bfe3c520c6cf270c0e4e0c26b8033170a3c7c78c82771e26178c03581131e1a021c14781f9247249c491a8ebb078e05cc0c68f7d08c6399a75dc2771e26178c0898f0d010e0a3c0fc8eba89af136c26b937c8c0f176479381131e1a07e413b8f13022a0a3c01885ff1e2a4ddc74445ff87b60b3213bc389022e04540188d3b1a720a1413b8f1f0bfe181c34042779a7234ec08b811500620a142fe8f2704ee399c95ac29326d936fe0f78f0e851f36fc1478f1705fa3c6a301c47d270917f62fe86029b7f4e5c789484383ea3c3a377c1f51b7d176e268830b2471106e071818700f5002e9c2800b0dde3c7c06984832701002e00584cb1e421bbc3188f1e80173c6c9c792b50016399c20d8f0f0dde3c7c9b48f1300d607b406980bf060e1c7c38685db1e16081c792859b108608740b991551a6f0084041484387f64dca2edd3691e264e3c20d81ed060e176a20dc6ef1e3e034c0458f21084e4552005cf0f271e4da4789841b010e000c0058f0d04063c2c78d817b108634da20dd38f256a4da478981ed08364e5e1838f1aa7231c4427d538f81ce4e1295ac5d90dde3c7c791c0d308e1118e03d800908c51bbe9b48f131e360c1c78780eb1e46399c23e84cd0dde178c79380d301a24ad2791d3691e2601ac9c88f0b1e1e03ac26682031e1a021c0f68f1b060e48e493d8f23031e4e3c1bb9262a72b11d45ec4f23a7223c2c78782071e4a166c79185a508f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35e278fcbab126e303c2a28cb296db0814270918f00662db278ec25b06593c6e53986089e334c2c33d8d8e9e2f1a4c94f4f15812a4d6a789c7cf241e490274ec01b25b939ee2dc832c92db069c94a47eb82fa39ea3c9d0030fd51d7e019802102a90dfe030879284b325b41bf424d849a096401b432781d20c9c3af821c92db0f941f8896c91a7234c994812302422a6a469c92b116204a44694a4787d20f945234495892a254a5e8d0ab0ca243424d9c43b1d390c1e1498eab05d90c0e183830320f1250e11181cb031923ee47d8bd11366083c4a14ea7928a23f410988ae99d733ac75389bc9e23073c64e4f0f8426327262dc6730cd619e433f93888f7704640e440759b26153c607863108de45540618c5b0a9e3c3c3189155018615342a787bb00e9316e2a7854d19d2316c670c60d19c1316e2a6854f183e19fc2d785c722d210cc62d87bb0a6101d6318915509ca032403a8d7d0cfe32cc7888cb70bfa4bb45738b81164a249c9ab4f11981e3c3e2798c4e828304c40a080369e1b059492947bb8a56050409e84c10f7612fa4edc1ef13b5333e3498cce831b0c1c0c64f0b81d64d8a781c49d2699129626884a48c7f1af431f439f8b8a0e7a066c5c501993bee26991ce852b12b414a4bf18cce2fc2760c4cd27293aee0c990549d430ed49a74e678312456a701c0db254d2b0e01d8f9c93a3138c98c482b839e462a037c203235d014e037805281bf037c701401d803a20aa0bcc179158515062a089d09c0318c426149db81ba4d523b9c14d02a2017c6e0438d806605b2189c03302da0e2c1c68d24857b0c4c2d5420d857a08347b342bd844600948f586f3008a0a9c77481cb055642c2106c223004a1d3c3bc85e30236435c93d875d061208fc136820d21ca12e44ed90b1055e03b432882bd015d083611180250e9e1de42f1811b21ae016c750927b0eba1c4418484db082e4c847338ee9216203bc0768e010ee61d94106903c9d43088c012874f0ef2178c042808b10ce3d9c872860d0236435c744c05b084212e422a49db8bc647248f586f31cce002415389da9ccf178c8e4874f0ef21cbc4edc2ab1dd112a606f84a88edf0c243b743cf879e11ec4ed43cf879e12042438efa879f0f3c8844bf18cde19f433a877c93171b6c5f848fb91f6084410a898a91f7425c47d4637863e18dc3294e1f9a7600a2706c22f1f350a0e141823c9bf7152c2974d778a9a35da6dfc5b91b1d3636140908e9a77189c8cf4d398d0a483268dc6271ad9345e31283331e7933e68518f6b05a642d267bccf719f218ec67d4cf78c5e18d467b4d15a6b23b82372d0411fe205ec77644c58c46127422284c4886b021403380db2475072e111806b05ae01140428747086a496c37686e503960d0c123476f89b6178c3b74ccf8b6618ec2f44c6f812e0b7a5fac6dd1f79150644989050a822fd24ffc9ff1d8231ba622c52b1531310602f935286bb0d7469243a1a05a3f5c0bd8ec886030e8468b4227844e0c025f8c3b316bd2e5e107918096bf0dbc33986b8949b29345ff8439188102ce26680b295cb07c410c4981824204944c04ae38ac2170c8b6801f02992b4e03a8bf08387070c0e482050ae92a6602f8ccd08ad29d604a82d3159929ce692915494ab007c018814e934329cc21e8a7492ef051409985dc92d7017c5c3496586da3872467c96512d6048c09488ce92d724940908a9492cf1b845d848e996be08545a348d583062b1c8df89769167135470f486d854e133490c484383ce015c0f2483f856a4bfa3d4c1ab07b11e9e08681c48f3f015c056477d9a4a11ba3bbc60f0ab51d463708ade8e2b1624622470f806a0b2a316ced7090642b2301c3b514a1033e0678cce8bff2bc41b945fd889614c22fdc20f07fd178631382f48ac300cc010814c89af135c091812512cd135e4d08121153112564de81211589118e3d387a888331b7420443cf93b6120c78143978db646ec8fc4389a3fe22ca18bc353062d0cb631285d6865310cc2448664863b1df40cc43179b1a158498292e084c7098c0a58372862b00dc890856886271b0c25f430f8d7a35b2150c62714a909de0b981511d8509d646a83e907e223a2110c1d50ecd06ce188833882c703ac68a41178c4e131a084c05b1a89005604680a525e9003625c8e5680174dac0058f0b1e3607f400a80d915a621b4733400b8016005456980f480173c6c00a800d001605c40b5817306ee03645698e6702123c4c1838d1b27150426006800b071205c200ac0151e3e06cc08484e510863c92084c1b30442045c00a8f1f00ea058c9b48f1305f62b4c733800d001605c41bb82770de647ac084826f04ea3c5400385d9012236ec2c780d71e423c7418a82a11e4d09de00a8f1f15a6399c14493808367045c00a8f1f02c64da478982fb15a6399c9c381b31e3a010424191cd079e022c13b41b3802a3c7c20f80151e3e455400a8f1f09be3c84045846f0bb206cc78d42898082120c9ba41b3822e058c9b48f1305f62b4c733938700ce003400587650ec6001c1bb837d23ee0a247854117a6ee3c9c00a8f1f00e317c471a401588ba058c9b48f1305f62b4c733938700162d7408b847d099a3c9c00a8f1501220c5406b80711e1606cc3cf830e802b005478d430f80ce37ea00ad3691e26089c04484cd15a6399c23e816305f6) (ReplayFast.packedGroup 6 0x20940608c5a99cf3fdc7ea8fe31fb63a6c17e8223056e36a2626d0bf0ca2443a22cc05f08b10ade15b8270922710ec21c8912971b034c9474b659e4215a457b4b35887610e45b240a5814a018a4b5c68912d631345c344a9810a12a2134c269162928e651c8ce7166a3ca45c65387849e09741b690d4a70b097402f8374a70719fc9c0c56925c54df697486a706e94dee1a68689170e25ac12e8d9aa5c70d3c97485fd15e14a5e971863c942f0ed45788a168a1f0ebc33f850f1ebf143415d4b7784f63d7a50bd21300620aea134cc99142e3ca45bb42558292423c298826904a94a260b684670a1e14ba8cac3b5232a36427afc2c1047931be7af912091f30c8c63748e191c20fa447c4f5f85824a22651cfe502fe3b823b8d0c9218e1dc47af4c5da52e32aa5dac1b9006d2dd680d90cb1dc2433c81b8fa50ac63172509cb75161e3244509885f17692ede65185811959055e0ab837095ef2d2412e824f15ed2d261b78375028a2bc257bcaf715e20dc24f3c9e716923ca45db5377869a18f46b483d8a58f017401b4a55869e295289cd2c707bd095612a91209af3052474f8d790a5e143c89c5375834607729b9d3291b4d4dc63fd85a88c07097c3014bd3888e0d3c9744b4f840a164a4f6c9ed17a63ca45a7536d886e31825c7cf29171d4dae2a4853d12454da60618338a6cf27340a7536381a22c8a9adc50f04a14d662898574a6af030c05552f384be4bca130c35318cd09461308251006d4d3e890934ea6ab04447a5514d8c4a45329a9c5bb0b7a4ba29a7c1411ffd4d362c485a8a6933ba47d5818120794b169628ceca59f252c49c92cf122d4a3e6d1928f0d994ca6285931e845b02fc116531980a214c297dc121134d4ba60a592e8a5eb4bd4297852d0886050297ac50d224205042258532a4830d4c92083daa01b403429752ed8b2a16a2974c137006d3f3e1ab8fce8733379c1cc5189874646221cac10b072945761a6915d075e4b8e12e83db1b222fe6086814e97cb2fe45f252e1869a0ebc6e852dd841e3e2a969c17525c54b061f88fcc980b30c47948a009807300c2c08c04a5733e4c79052b582923e4c95a4bdf97be169a95bc0a903cd4ad6790852ea1370ebc3fa4b47a536303a56dd127181d0676317909a80df0794037819c95932b245a38adaa5572bbc5a390cc8e4b00fc3924b4795920fc45a352a79fee3bd40bd9046847708ec16543bb82860eea94dd29b0d494356890852e866b0cbc19a80d69ecb3d9425784ad1ec13d9686a84b31ec94a7e22a805b03d540d60a48d909d233a4481a529595ce0e52949d2671af94a2613d91dca50f379c0f2431d854a0c7278dc67b0cfe3c6a7dfd1b903d5295652a8372803300647df4f9d80323e72289c0190a253c8600c8f20849b0064126414180320502786c0191e1917fe00c85fe8bbb00642ee4977803225da00ac0190029042600c8108862b006418a526980324d2255bc019156d360600c8d80a3fb00648fe5129803244a2708c0191c21484e00c92129a8b00646a24bf780322fda52dc01914b52bc600c8af0958300645604aab80322aaa573c01915cd1a9e00c86a6a4a70064976524b80324bea322c0190c89355600c8d54a273006489c40d78032035a01bc019006d448600c9120920310f448052419bce0e4a91dc34d076a374260fcc3317e613dc60f521d9a760e7a8d2d1a513f148665288554a41f0ad430e520d8c4e371a590cb21252547fe344912ea3f3189c05482f2a137426c32951f7891a46ca5fcd2ab17f1473e29a8e7ca39b1a0c30951c1876a18f28dfcc010272309a8d7c35b069a05328cac12f0577006415d518b887a2e7a8c0c4430a591d3602282d5044a026495b874c95ef00640a28af696472c8c0b5516d85d607aa8b4c411087d1dae208876aa2b70ec420c514d84ca0bd27e5cfcb06e1103636e840ca01f403c1b9508f8292423a6bcc1491f9635e288acfcb06e544260a48530a157133423050978abe1282847cd79201f19fc2985007829214ca2f0c0a90bc1400e0fa82189ff345347f64ff382923f76298867f06e1372e2d6843b0b8d365e34c86b88d231a041eb92c087770eec3438dcb1b2e3fcc33f86790ce60d4434886a700a64872348c6911b9619fc2b48fdd0a9a153c7facc0f15ff313c2798cb28d230eec6e5867f0ad23f742a6917f1fea1a449748aef09e62bfa7fad1951fb93fce0a183b122fe21aa7eec1431b963f2e33f852e9f930a3485e4fc78e4e0e061c092869f733ee454f4f4981c203b47ac42d185a23d227e1c41f018645526f6c0871bd93f0681f8f6903a2408204ec4cb095e13ec95c809c9f7f44842984f9d8d761a04289c5130a2200da39fcff91fe63f7439f8ff49f23133426884cb22293e1631791049a67134432885008f871f0c99685d68df71bec3b083c898bb20ac7c28f3c987b30f40f781f71f8d30f68038fc097db2fb40fb81f103fa403a5f6cbed03de07e47e54bed9f863efa4fecf911dc110d66728ce682ef05dc21a479589c6128a3b8cec10ee234ca0c6c1fd06fa1e540c6478f810e1e3a468cbed187a10ec62e45398a7a14e44fe48af89ae22bc09488d09efb01441528cfe819747cc3dd80cb1e062bc279ec03d01c6060403c4f27854a0dd2792c08905f248e2106d0eb20c6437c10690869e4319fc286850f0d4e)) (q (ReplayFast.packedGroup 6 0x2f9e36e934d093e035a287c40d081205fc1b786dd1d360dd40a58df10cfe14b429a84c11eca143c5f34e1193762e644b68cd89b2f102436e91ba93174ae4764488d911a120c74b49798502453214dcda50535167e16382cb0182034406a8e10881b1034204c17f12f20dbc1a7837502963a6c8f7863d0536084416583bb2022167c2958443131602c478f9127144e27241498ff9071210222cfc9791b2e167c0bf4e9788ea3a5a4bcd32512f24b8a161c2c312194c968938d971a42303c0bf83bb1b2e348478f850fa24e143a7dbc63101723ff275ac52d1d6a448274dc17f07763a6a6cbc17f077625e42ad4c2b98563eda108caf10421246e27984f91235348636d8d968a1f0fe42878d20a5c7097c3094911879e2d1a487d29b12212366487890b0c6a2362850c6310d693da635a89f918063da4765d06505aa4282475c48709023b2a46cc8eb264a2362970d0df08fa3ba295cc47d210541d61d991f09d8f3b1c23e9074a4ff017c22b44099b0a239a1d8c3b108113b4676884832129450e7528e36a13741447a682d520f14266768847d21313fbe8a18c031e8b433c7f7837d21113b367a28ecca1271894849417f87f20d7c0bf909a9f1f26ec5cc8f8f19b148862918c9aa137449c84d521b898e31428c2c0330042053a8bfccff06e945762fa8a72a2b7188c2228dac82ff449c0bf514d8696439634e8390a1270dd409f863d0d1209948a682ef015a03049c44ffd8bea3076692914b14e52d865b08c1c9e8b120c23e90929c7700f401d800a85870b0c4874b7f88fa3d12287c17f12f20ebc2874b3b8c5249fc26045d39c5e020c0a583748ba31b748c2450f96fe1b7499d8b7f0dba08a47de850f0ba63ba4309847d1676437a287cb7f0dba08a47de83bb1d36174435a86310a1e1304314860d1c6a33dc776848321b5143e36e808d0a1e14c40a58df1a30a02aa2e8c52b0ba236448bf86290536338235ac6b5244133862958cb388864ae25bfc3bb16fe32cc2a28936991b143c296852f088604dc15dcd3305753056243847b1dc92dfe1d783bb0ab63e042ec83bb1676437c23e8ee923720a9414c82ab1ece418c84390b116e3088c0e5933696770eec74d8e3b0c6217c42fa90e521d6185c84f80910d120e6c2878681069a08ea56ec6231ad922e659d8cb08f3b19f4218439b8cfa16fc2e08211a5d20dc20bfcc8d04221b741cd85350a8237c44c583b320221ae434c83f3054a1e746158ff11dda05fc482479d8f3a3054776479d8c5e18ec65f439b8736303c1d7839b0ab23e043068ce08a873ff486b439b8c1e0e6c2a1879d0766184456e915d180e2d6c9af89f88587242c45c82c312110e6e2a1860f0c220e6c8ae8b7123322c745bf8cb507e239525b8d15d16e20ecc3078add18e620fc5064543981a31dc3089199197108461d7915b0a8627fc2aa82112079150e4ff85550db61ae45af86730d320dc41f985430f3a43aa8adccc713fe155436d86b916be19cc34c837107e6150c61590ea842324dc65982111351338663c9199197532368ad83bf2436303c9708c8d23323382970c4f9198d486e1d885531d4a3e0260ac48508fe436c25a90e296c32d8457c92c118291ad690d86b4a2cf120c81c509b9a422a927c0ccf722a531d663a8f81195d3ff6774847921bd3c464c586db053e102a690cbc312f233122e9c5d30ba2167e2cf836e98972e0c2184b0ba67e0dd256ec33321364b8412b830719fd270621d851b8a36196c2e3454380ba053c019846f21be184415284570a8515ae36d840887370ecc8f7839b06961a6c4e0810b0ad5092e7fe8eb680b301641254acb89f2311a02cceb50892188c74f84c700b200649a080ab01862dac8b345158a16312c210857a87a33a3c7888286834f2b744b78acb1616069c1e842658a2a348413291e306de04fc97153538aa6421a2ffc5c70cb6148228ac2650c4e0dcc2ff867d0a2917fe1328d2106e617fc33e8dd682af34f40ab518b8872462a6b3c5091acd470612f91c09b63030c3cf4d679ace46cc6af83051b614c8e2248da2a5c7111457852b99a660dc2625c50b18961b32934c881130335843f4489f913e26044795249828e04d46c05195a45635141504f17961a2c4478b8b0a993333c43d08cec97fb32643d08c94915f325461f8e4917f9135e45784d71251454e1f990eaa253287c42f8b7ea2134ae4884425584be0952758c2ef05ea18649244d8f9b1e3ad49a9824a92832e0c2d44215842a25047588bce9af311bc214852c9a6719fc9714bf7869a4652560c0ed1a6507f607581fc8167038c059425595823e4c12a4bdb9f2635e2574c52926a929d636d93228ad314342b44397874e0e5a276c03b09d927061a589c083f304048a941ad83f206b2436c47d10d9284618d8a7493ef03a49bc416383ea058a0fec4cd17b5071e0fe81c68dd7022c37545398a722ba24d7d2f924d1261e97c91288f4b2fdc5a44215930e22a410a89ae8a871e94774453993ee14e42a18a10881b0a7c206533f80be33fa808c467202205b274dd2e11d352b067c98ac0a51f18c425f427f84fe0cbc15751e585521782755c43b087230d2183c05700a20c1c1574e9b8666426c1d7814b1d363aac8f2933ea21f0bd47f1cfd505e53f6e8fc85e11fab0cbc1664f218cfe0da49c04e9b9ba2095c15791b90106) (q (ReplayFast.packedGroup 6 0x2064413882885e71edc3e587b925821f1a0b4ce65011a023c76182751cc21ec208bc17f224e05a46e882570fea19cc1a7834d022e33fc02b82f311421ae418386c31fc50bce2aa811782d2374433c82570cfe0d343398cd1069e1fd40a592e9022e4604203860f0d721b0c758832f26860b3417944078cfe3232108d2672651045e0b487f51ba20d3c974867904ae19fc1a6867319a205fc1a8852b02da33ec35a84272652162c08b8a2f04ea43d42418ef6822f1fd4295855b1ba20d340bf835102da33ec35a8679022e183c358847123fe36c208bc6b5084e045c9948f650b1644c456588b882d308440b4834d252d05a6108889b0fb20dd41b882a504ba0d4433f817f053e0a34203816913fe235a0b4cd591cda05a42bb80bf01561dda3eccf7d0fb122868e3889d93e643323ecc17f224e119c1c482750fb2183c1f989ff208e441447d862f1d4d1f6646288f111ce1f644a8489b842215523bbc275116a3984456889d1e52226a355c2d514050e6e89386b5185a2e9457d8c310c76412a1c6c39b1c8a0e321cdcb6f18aa2e5c5d7438d9c963db2108c17f0d12084435e834d0c7a36449bb824f04be097409b92e901a203548908c5f071a46042c99292871b0e344ce849d0c5241dc35586de871b164c6be42118eee0a943bb824f04ba08441cd824f04ba448412f817f071a0e24458439b8eee093c12e8211006644840bf8c7b073615a476180b11142368c6a29290873705fc3bb825f049e097463d8cfb0d1214ac1cd866d19f2184c35586c70c521ad466f935708e133e634c855a873714ac3bb836b02fe097c127825d18f633ec1089121047e1a241cd8cf9091e349435a4cf992ae22fe6ed895487371a241cd88be98f70e34108477782fe1a241ba836f1f2a19fc33c8673069e4df411d8777128e22c463d8b49237203cc05f80c31a7e34f429684430a2a164c6cb8ac909d627242a286e1177931ee2338388928f19fc5e9852c916310043078c7b0585100613a9127118a22c44a9894711fe084c200477786de1ddc5a491b90cf21a2433f8673047602fc69e817f01e634fc05f822d1716365c12c84eb1f821b3c67c4d9797a222e4867477786ea05fc233877719f72b2468a89048eef0dd41b7852b069e1ddc1578cfb050a035423886b499f721ac35a477782fe14ac35a877708e2338606a9368875f0ebc77a4cdf898236ec35a4cd18d122d248dc80f301822c0a46ccac91a2a23625cec2a5079d172e5d18b9d2316172a00ec01d02d932ce8b38eac99231b3c37248d7946e3fe446b4c8d806605b42ad8389121e31ee8c0840c8673034405f833898bf07141ed4c399ab20f6a450c2750392398420688a088f33bd423c90fa985f0ce49984c2992a224fc478894f123a44944624c1d9e063a1c01b47a3a04617343d18ddb087a32525fad02312d92fa61a683db1bfe067a5edcf65189d2e3e23188e696d3162c5b44b8b98f615da5b4ccb721d1230678b8c871f9a31f245fc2290d0122de5228cfb17363ca45a248b5916a22dc46092c1117d2d26717808300a20dd2581d38905d92be66148efd185d28d66158cf913f128265b48b0318be3ca450449fd93fa3f924d1c9a3147921d65998b8b19be21d451a49a393462cf2579d36d1925280e21c843b14052bae648843718bd2a1621c843b1871268e5c78cf08bbf1aec36080b90bbe486a4b6c9b719a22e444b68b3e91d73e3c5a1486b8bf20aba3d6ce111685102657c840915d50eee4758ed087670ecc24384811db10ece9888ede876348942ae8f2106e50ebe24190f2866f0cdc198c48306610cde777847d21dd0a763d6853f0a92268a147c4ad17d105fe0bf83af051e0dd414e840482ff0ebc147817f0276051419b8082851f05fc14783bb10d61b6c1d883b315e62a142aa4af39f2633847f9486b877621ac542c3b3083121ae0bf83bb0db60ec414785550db60ecc0a483710cf23ef47f9938522da41d21ddc28f075e10642a983bb0ab50a3e788828e8b3f3e4c0a48cb2851f0a3c0bf83af0b3e21ac2ea844510362d22435c59f02fe2a141d7861312f240444358c8d150a2d1c1c4912712a2253c8cc892a8b3f05fc54283af0f7e0a3c17585d50b3e244620689048b3f0a3c0bf8bdb150a47bc8b1840782da0e22175d2b508a10a6e76f847d21810a3e48892f3122205fc1d791e305361e942dd828f0d86097c2eb428f82fe401c3df8ea50c2a2444579891102fe0ebc8f1829b0f4a008401a90070f7e3a942e28bf504be36b4203859f05d60a4c7749063213e3d9c84382d5051d2fd60bf83af200e1efc8a14af38c463ef2539c689026605141b48a73183a0354164823c950b04ec5424911875e184c57986c312f22fd425f863112212fd65798613075e05fc4bc90070dba450c5f3d29b183d2bce0bf90070762150430983af12f238dc5a3417f875e05fa2e9d1c904e20bec861433188ea3bc20bfc17f07760cc42e98337866e101248dc2a50c7924562e6894e8ba3121c23e8f788a1f3054970440d9236251427a8914881313dc579433182fe3a6c204840d23de0dbc1ba829b0cf20d3c0a58bf504220cc42218bd30c510cc62068d97055e0cc4287931708123a6c20691ef053605fc1ba814b06de0d3c10885d11b2e0abc198850f17ce18c436e867f0a5a152c33e86730c12184c6c784a70b51) (ReplayFast.packedGroup 6 0x41bc16a8a408423008c0978211049e1b642a886b90d1605fc4ab86d50afe35222ffc6d90b4d093e0bf821112ae449c1a24211804604bc09f817f0422093c29e86a7047e1e8a29ed12719ee27cc8c985fa893f27cc29e8966849f008c097813f02fe183c89389f3168e1ec487c837506de047419d85ff08550846011812f027e15445a391270f62069e8cb8cc4827f153409f4143a48e148209fc1431f9504be0bf87710c22183c097895710521dc4308812f1346183c1f987bb0d5504be3b8802304ba05fc09f860f07e6069c5648c2b025e08fc3e3412f9c9a1a241ba836f13f241bc097867f0ce60d3c60e823b16c2444c85441a78046097424f817f0ee204fc30781a7047e093c10841a786ea0dbc08e812f06760d3c60e81a7113710ec2ff425d84ba391a414cc211caa308a3ddcdb50f751aae344836f0cfe19e4339823b0f7508463c9821084d3300c61591068423376c4aa8210834f09a40d389e725422ff209fc7710c22127c0bf813f047e36d430783f30f6e1aac4d1887509ee2822355c6ab0f8f408c57c46ab8b92376c2d78ce309e6319209fc7710c22127c228817f00461a241ba836f027e19fc33c8673016208ec3e3860f07e61edc3ec86ab104f268c3ddc4f910e91aae3dd86ab09f209a23ecc3f3185627e483790a905aa3dd2355c6ab0a6e1eee3dd8a388d5741b47b890a70d5643ca3e3c77106de19e430886890d6240ca3dbc7b715911eee27a8a852016315a108c5c90caa084208bc1170b8e293477e88c1100623422fdd12719ee2f748258b40868b2e4459f8cf3068a17ea3c9cc1d1e0600ac909477182fe1e4c12f8b47093e0974127823f0046449c4f988b722321dc41b8812f183a2fd4475477193e60cec1a8877108551ee665d87b1887210ec621479386de0d3c19d802306ea04fc097849f02fe449c4f98793116e0b2c3d89119183a18348ad88eb19ee0fcc90990a910020ad441b47b195f630145b1479382fe27cc5a388b7085644643b8cc1d11d646644b646a39e5233ca2fdcb911ca628fa215c42b1431127e0bf8023028648fc1b8824f0cfe0d442fd930d13e61e4c9be8569093e46c43dd8cb70b1640947da8f7303a626a224fc5692522127c72745fb8046050c6c98fca871b249c369430799464332179c95111e2254c6f088c484231b542e485ad176d045e32d85ad0a3a2302062d1c72199020606880bf185d008e0118b4901020bcc08b8023169203142d280c3010202fc05d82a506ea0dbc31e867f128e2bc48c082110b2903160118b4901020314179c2a522fd055e61590d0818b008c48d80231692030c8dc85df018203cc34480c51ba2095c33f86731605031601180c5029f0a941b740c580463c9c0118b490cfe05fc8dc80bb01022bc405f8157022e03cc1b580c504ea152c29a82f2818b02fc061852b029e04742a580c1018a109c98f864b224e27cc5e8838d1379053e781900525d90316295854b0a6a0c1c6ef87708047045c062928500460d346c8863d04ba045c062854b029e04341ed440791ca3bf447140c5822e031420385a50afe449c4a88953228e239a203c023018a0d3461c838882d3265406585fb174903162ac80c5168d032e94d8ba507d22bea062c0231b2214ac35a8d911b4a18f412792e9069a1af434484071a49008e08b817f0196006c01580c5019205a4011814f0d46152c36c8f568d47032c0bf81690046399404786a3071209d43dc87b11f121f1a351c0cb005e032400d802b02fe05a40a791550a561ad45a342bb8d4609d2065c0cb022e0aec1b886730fb2206636c86b88577032c15d817f10321844306912707e627cc67b85412209206615d918502fe032c08b927f0fb21b6430786b908de1a2c5ef82751592150c29f89668fb305fc15d80cb0f971504893889c8a4f44048538617220910ae64d8e5316f1032e15d80cb0fea095c67f8021161605fc2ac860f08ce11bc35a88d88587449c4f940cb82fe14d415d81170d120b0c1ba8371047e097c12e867906a2149c36c816d0c1e3b0c13a88d90f9610ac06584330206173425e8e61115110ae36c842a8f9746c43e586291b6d1f2e3dd89311cc2270445142c38a4e183c233861102fe1f2c5648d1505851f2e29384670c2214d415d87cb0c2205fc29a89571382259a3e5cd151262270448f47b792ae25542d685c71c9210ec59a8afd07c22e9a3bbc9f319ee4342293c2bb0ab10c1e35489f28577045c15d8257060e1a9c29346a393e61a3634685490d451a9e36c8b5e8a4f0aec18387f51ba219fc29692890712251c219912725310c1e15d811702fe152c3fa8467224e27cc68a893685770c1c15d8fca87373bd423e90fa8577045c1838137073614b415d852704224a241c49285224e30a2293cbd31ae50e6e33f8f5e8577110c15d4307822e05fc29a854b060e0dd41b88fdd047e097c1a8843302da1aa44f989fd12290c1e08b852b0a4e052c09b854b02fe0c1c12f8d8f0c1a36042eb836f0d862bc42c89329084e0e6a2c8c5a9094e312a215c9410d690c1e08b852b0a4e04dc2a58b47060e0dac35386890d6a109c21580b90d02101e2fa869e860f045c2a58b470a56052c1b78af10c26449c35a842710d64a0459d84c317b50bce354895314da23fa08bc17f022e02ec6d28b4902d2008c73280c9018a16441798d152262)))) (q (q (ReplayFast.packedGroup 6 0xcdc152837514a214f4233825c89d730ac1c6824f236643dc21e8bee815f008c7f9817f09d62b241e782ab054a02bc29e89c88b1b10bc3088629006a183c01184211fe605fc34486b11b6e31443db852101aa030c19b8c2f047e0d161a2824e885f10842178023018a05fc89389f3065e33dc87f90f708ea307a2abc32f0c120bac3398dd50ab514f652889fe8a43008c1529218865f3fcc3068b47065e3f243048a51053215741e7432f8ce60dbc2a9832e818b008c06284e99e8e2bda062c0c509d2139c307847089d3008c062841f1fe610a41f8817f224e27cc274821087e3024c2138af686632e4459f86a3147d03161f880c4829f2ad436b40c582fe053c05c83310dbe3ef489392c913e6031425e8023029e3d1c57b81e70066108c274918c818b008c0628dd5027619fc33e880508622bda062c0231fe6155c062414f8662008c0498af7224e127401983f325921484307817f13e61b7c0a78fbc8a434634966414f8cf2053c24744e98aea15ec2748b4e86630cc41f8c60f07e50cbe175832e8663008c1f88a51054a04ec301833108a245e46ff81988a3b3fe4183840687e305fc011855b256a471c95583f11a7e2d221f8c17f05860e6a198cb47054a1ad2197cb9d168d0996010803501263e74628425d82fe0f3c8dc82ab05320a9451b8ff91392272a097c75107e21b845a540b1a60a164a011c0b11b4a008c5fb8033065e05c4097863d054a067a09cc47b090e3c1a097c139025e09940588da500462fdc019834d065e317c28885750afe364408e91c122e648ec35e825d0a6a15448939377018202ac260843326f6488434586d10a4627ea197c023016248ec0689376825f09940588da500462fdc31e923b06620cbc097433180660d3462f85110aea164c06a9376865f02c40119173065e1ab42a9432f816236940118bf7247604e4132834d1b22467435e8689084a1302132c139016236940118bf7006648ec1a6849d26ee034462f413984ca04e4058834d0d7a1a246d2802317ee349401985f506621a7c36c8471065e490c62f43318aa21a7a197d3050b4904e601180b1238245cc22882650c7a08fc0bf82a50272154430783cf071a1474127cc21184a2bd43d08ba2827302c431e82a5004647048b984512476097411f8da517ee00cc01a8d91069a05fc34486130272093c94d8a01132a2fcc5d288f9186504e608e853508a20cbc35a8d85184e04e4291432f88a21ad4600912315d9099601180b104ca0cc4197451d8a7a1732198c17f0c7a47046d28bf7069a1af434482a506623494356847101a61fca198d17308a2364408e863d047e0cc41e7838d0a3a196c2908c070a7b376c21e88d08a3b172c2e48c21184a1e8457a438d97f62ffc5cf87a115d90cc68b98d91023a18f411f853508a20cc435a851d0cb61724603433188a21ad45f2432f82fe008c05891c124761b7c35e86892065099630780b11b4a008c5fb91c104ba00cc01a863d22e60d3434484510aa62f9c127c2a51f6e0f3a097c2a517d102c601180b1025e097412b82650c4a093c6e8834f0ce619e433f8fd5212504be01180b104ae48fc6e8834f02fe0974097832f071a1e4c2d583f30d4e050c0ab817f1ba21fd40a183f3069e095c3b8833105560fbc16680d101aa163463a904919ca4342198c14318ea162c3f980d308e20cc429e919718b91dc61f9817f220a1dc40c482ab05323fe451b8a968ee31fcc069847107351aae21d84088d4f02c46e8812f071a19e435891fe8b57183c097453d9dee11f487e440992ae402c4aa438d804602c412b812f1ba20d3c3fa825d071a2d7c361824f059a030406880d50f3e3f121c6c17f004602c412b923f0fea3744097832f04ba183c0a1845106a20d3c33f819308120cdc1c6884b081e285a204c19303160474167863108e2035406182850f3e14d40a1845102e64a440e185ab0a7a3fbc204453d82860fcc228853d093d16ae7778f6d1c96125a29ec53d15d618bc579453d8286045a24fcef9090643da1c6c3f3066e30ac8378ef921fe00fc436432f8aa21a9a13fc6b11f79050e4ab89671592372c4aa412f804602c412b923f1ba219e409791ff04ba4d7450b8f0302fe449c4b689f30fea04745a3827f0f5a43444fd843b028509fe89389f3044b18ac1c6412f825e02c43fa811d0046095c91f817f08a22d1c09f91270f72184c6e8834f0ce619e433f87f504ae09740b9868906be176413f822520d109fe29e827f093e2c0a13fc6c304fe064c2d54225859e0cbc9a182cd1eda42940228225048e1cf437691eb0dea39cc683908d05223bba29ec2f5093f1c9c4358336849f4d14177412f81621fd408e802304ae48fc6e8834f04ba04bc3c98b47049e05fc09f424fa24e08462a98ea50b1632dc881413f92ae259c24f921e825f008c0588257247e05fc89389f308a22d1c3dc911919d6410a058c02302fe09740589127025e184412f915b13e60dbc50b833b112220dc7298800825f008c097813f02fe084412785510d4e08fc29e8b1d13da44a464c453d917e0d1681185cd0b922be421d85ad1929093e0bf853c8423183c0bf8023224e04bc4f98345027e449c4f98b47042208fc8118cc484230dd41b7811d0676226c21540b1804605fc12e80b10422184412f836f069e449c16589f30c1a0fcc67b8f752152) (ReplayFast.packedGroup 6 0x50e2ac854121e5045e3dc811726d6361208bc9130872152472f81168277318c27a8cf4822f1aa458340c5824609d2057d2a31b5e2e34727406f822e2dba011c81d0a2615da00ec01d00de0d3431e8d910046375461c80af023a097c6e890350d7a1a241ed9377260e06d406080d51692184c36c81030b2a18a42d3921d0a6a24c41f986e505d6398c0674081992244c2037c02309d2007405780230d12095430886d900de14446db814301021fd41b88629093a1f7c275408182fe007412a8611015e01bc011813b029204bc288814300661c540b886bb006a02046e88257042219cc2288cd11a2a03120a1c3f1170615d2062c4eb09121ad448691a1121502060bf801d04aa184405786890db201bc6db8023027604bc01985110e2a05c42af840f006a0fcc2cb82cb0c5212ac24e93470af611c40f0808105562d2406c8f912196124c38c878317a24512040c4710c2218a401783f30b2e073468a808106de0a7c146831901ea035a040c4ab07e60dac3ec808120d611f475f4081818a02047698ef31d5e39c4182861701d60ae2040c08101c6036c7a14081807e01e437986f50e32496c39f809b0e4a2dfa037c255015e008c040813b0aa201ba040c0af04aa1844019817f003a008c0b680810fea0dd41b881eb047e19fc33c91b91bf6040c1468629028612ec25e84eb08e22e0c069918d13fa101c80d81a51e8a158c49c8ddb127502060bf80af04aa1b64127801d010204bc247868902ae2e0c69286ad0b45055e01180af04aa02040bf86d9003a04bc0ab86b90d162f7a0abc6110db2093c24781490d5a25ac1f9833702ad0206057802304aa1b641278149006605b43088035003a0fcc0bf86790ce60dac08186b90a6a0974108870f010246348b58c2f01aa11c40a18d1504d210cc25e87d9018a0bac73e892c84d313ac19b84bb0fb1097605782550db2008c33e867f0292184400e84510b21095600e83f302fe449c3bb424fa6e22d2200ec0230c1e00741a690350c7a36446ea860d08ce449c98382a50a8215641c4894f125624fc8c8890e803b008c1278371029237441b7860d1baa00740bf860f054a0a342a085591ff2449c4f9830711cd093e011860d0c1e2d1c12a824f15ee006c05d80c91f262d248aa855908ae0f3a0a7c64b029d095609d831d14a1093e307835102fe008c0b6824f083e17e42f88ff30a8215647fc912713e62d0c7c28b44849f0d440b68021005e183c306867d0ce6008c12787f506ea0a941468fc9224e34fc97e8b650a8215647fc8b8e849f008c307817f029215643e540af815e008c1a68dd1005102be01180af09d1053e0488891100220dc44b89f31bc1045e5d78b071416217c63440c5a1fe11f477c40af815e008c01a80c504221c3c08b817f029e111412780c5015e008c0a781170b3e10cc13f90d118560bac2e689c1047e14f20a7c023015e00d406282110e1e045c0bf82550c22053c127c9a310ea13e4127414f84fe431c12e842900460fc406281171fe609fc5c18575029e10ec134414f829e0bae64b8fe084bb008c7f9827f022e00cc12e84eb06de3754152828d02da15544ff851c84bb008c08b80af04fe00d4108870f093a0314011858b04d23fcc19b82a506ea2944233855513fe097213fc11702fe449c4f9861104fe10cc204427f82fe008c89389f3159218444ab81171fe61aac4b3421184ae3f6a08bc0af0c1a008c0bf80c5224e183c5a389f3022e0fc420f86651fe63a942a9870f0662149c879843b1935045e0bf8023018a02bc893860f13e62d1c36f8689022e167c21080b9225e1c3c45b8ea50aa6149c27c8ce8822f183c2df8021005e00d47f981170862144c10841178c1e127410840af80460314057841f1fe60bac0bf8429006a0954308827f0f6e045c1f880b91d42095c6e8867319a21fd43088ff30aaa2d7c361910f03c215ec1c6849f075e033c19783450a7e4b3a1c6cc1918462fac612921518250d169628ced19de36ac66e432f991e18d4649411782fe008c0578429083e3fcc06283f105d60954308827f1d421fd408e87b70172095c6e8867319a20b3c01a811716be1b0c758910f05260b8c0f0857b02ae107c24f83bb065e10ec8cc90a520161ca2197c8af0c76230208bc7b70a6a2e0c2ba811684ff008c05783f1083e0bac2148035059609fc0bf8023018a09543088ff30f6e0cbc11f82a50f46093c4d18875142614dc1d7432f9fe60dd41b78a5106760d141978826868b0e343ec81e10af50cbe19790f721e643c4852840d0a8a185c29f8c8884ff008c06280af07e20bac12a86110c5202e413f432f88762cd421c8a031ca630fa175c60f168e449c57f40af815e02e406280230d120cbc12a8611068a114417581490d621fd481943458046031419782550c2202bc0bf8ff309d637441b7842f047e0a941e78ac9068913ae33f879c885f008c062832f04aa1ac47f9861102fe00d434482cb0c5236dc3db838d0a420cda1c6cc2b085e43dc854838d049e48f42568b5913e909560bf912713e6184c67b82550c0615748e39104865f183c2df832f0c1a11442ab828d14f110be56484ea815f0314217860f004610847f9842d02fe02bc6e882571d4219e43398cd113fe15541e78ac918564412057c0c5085e183c308802308423fcc244803502fe0b2c2c680af09d6)) (q (ReplayFast.packedGroup 6 0x89430440c7815e095c0378091003a05248f28450815f01bc048801d076a0edc0bf82a905460a5c05788051b360dcc339867d018e4e0c0f5805b1cae2b4c69f8608818f2d1c228912713e620145128ad3036902be3448369029249fc2288423084202e42f585590a82119c89380af0e1e27cc2938b67148502be893839f018e253a037c17f003a0edc0378257015e366c5a38091059e44242ec835f05520a5c2f09127019502be048817f003a01bc8938257059e44242ec83b706be0aa414b85e1015e2d1c065c9f30f723bbc834908d216e36a411182fb056d02be00e809100de095c15485e1224e0edc099814506d244241da86890d7a36944bb8b770ab23ff41e78c271862300488f8bf280df024403780af02fe442400e83b5076e0a8c3448d9b06e619fc33c86730476449c4f98b47100a0cdc2f882f30196029457884270ab20af2065c9f3168e1ee408b40af812200740bf83b7221201bc1da8297015d031e0668e9119ea2f5c1918a3e815f0da41b691270d1202bc5a380c713e6123c4bb83370bea29ca057d1270d7a037c05783cf0b4a30cc57d8c310afe451a057d1270a6a033451f80cb015d037e2fa8d250ab204fa065cbd707d22cfa062cbe107d22d0a057ccf51c4e2f5a048c01d076e05fc34482a905460a5c06280cb1b36037c09b89f3091e403c29280af0c5617ac9648d3f069e34f47cd80911ab614544128e610f5a25f44db935f12b102466cd8569012234ca057d00f027214946cd89e31d3a02bc0e18d9b13e60dcc339867d0c122b4c02d8e61135104e66cd85690122112c55541379b26031208bcfb11dde060482140df803a0edc1da85590189032e062801d054605fc1db83b506d2156429580cb168e449c4f9848f066e17b42fa905c819700741da80c502fe0edc15182970ab204dc0a583690d7a36942ee905d0bea449c0658169224e119c2958ecd111a0cdc1be8b4509ea2c1a065c5d9003a0aa41518297018a0edc1da85590a560da435e814b026e36942ee905d0bea032c1f78627056212fc2449127198e187c66240cba24e14ac6079127078a119c766888d066e0df40e38975168a2764473820f016d031600e829705460aa40bf83b7076a032c88a80c48193035478d40c58192366c5a380c5022d03266cd8b47018a17641b9867f06760d44893809101920fbc31382f518b6029c068813902d615040a18cdb04b103268938b47018a037c064813b0c624a4209dd12702ad04e656981a481bf10cc1088f0308ae016c2a09091217641b45b88f708197007414b82a3055201bc1da83b702fe0da406f80cb168e04e489389f3027600d44f080c9027f455427285a4827705fc065801d076e0ed403782a3052e0da415480df0272449c4f9848f1f2a2d1c0a585d90d120d7c7fe80c90a5217ac09d4139968e052c7ca8689224e27cc04885dd091e04fc29485eb0d0217d409c839a827f3704064915f0579024604883ef018d04ee09c813b21323b1c14d8f870446174c167874724f60e6c376875d1b520f2475b413b82720952065c17f003a0edc1da806f05520a8c14b80df224e032c21981a7197504e609c8cc70c5e331206fc0df168e053c2a0813a81bf0da434486bd048e05a409f87b9029e04741dd83b3079e0bec2f685f10bea439c9b3868100ae140c06f829d04ba253c49592231239037e8398f77189a037c886413f848e05a40a7813e84bb14fc58b92dd177109664a7843b125505a60b4890e827f1af41e785ed0bea04fc9b389cd0d86015c2d183db1b3e1302123d29b11261aa209fd28f079d01be00e83b70c260074156806e819700746d293871b360d347ca8689027e09ec12f406f8bb200741db817f0dbe0ed434482a905460a5c0378259048e34ec36f86890bb209641238e1f1b3629541a686df1c3e053c8c291c70aba18541ed8bf9021a015c06583d91ee2424485d906d058e072c11191c30ba5032e1ed86df1c3e032c1ec82c701a2035462f83cf098215cc3ad4247a38e157430a86df06be2d1c12381cd1f7a449c4f99091217641b477a84ed1ee212f41d74247818a424485d904720da3bd417d8223007e09c43a391eb03961bb43798f71048e3cf498d82cf1f6605ec8ce88311fed096636f868904ba387c84792b50bc2096212ec5d90dbe1a241af825d0d7a36941a68d9b1ada3e540a591270ab63c7c12f84330a5212f432285eb0bea09546189197184d097e35e852d1b8219c462f80d325923c6a12ec6df04ba47fc161848e84bb156c8938401018e27cc79083731e3e119c9534259818e0ec2037c01d076e0ed403791c717ce1aa457f413b818a0eba037c06f003a0a8c7ca8297055217641db817f0dbe0ed4344835f02761af46d2834d04c6449c63785dd0bd6156c78f8681181e17d412a86c705ce0f6209dc2cf1f2a17641af8b470576156c78f816d19ce3bd4823817b081901be00e817f076e0ed4037855b256901be36f86890c5241dc8cf9127168e1eb409d9197087201ba12acec70536426411185d30e8e1bb412a8045068d09562e88e78849f240c4808908829f461493f413f829647f2064c0c9027e11e2064d0ef1dde11fc87940c7a24e031c064814e84231eb48cb896c836b15640d2c5410735055e3d6896d233210aa09fc48508ee3bc208bc451022e2d1a062c25912ce031409f4117822e) (q (ReplayFast.packedGroup 6 0x24440378c031dd63eb40c0903e803309e41408293051a178400c80e502a2189c309869b0d06131c02b9121009103960a886130d361a0c2258ae900930d5c0a6401985260a342f08299059e0a0400c855513fe40f47d5934920c63ba485888cf09ae012407280790df63bf200cc28d053209e40e482c3003107261408293051a178419386130d361a0c13c844b224202961ab803680df162c641838300de3ee4517898325f501be9088eea802b0054031828100de098c1be40158502184c34d827900c60a64149828d00de15544ff86b920c642c436180a506d207246668a990a8627e45898e09002a1b220e4d2871fda0eec0f8903c814b05449a48fab207a3a9c3da8899060a0c8c198406f851a0a6413c806f224207240a380a5042b24449438ec2814b051c05241c98a161a1c14086130d3619fc3be850d051a0a4c14c827d04f2018c0e48315058a08520e4c27922420a0430982990896142c343869b0cfe1df40a5c6b5076501be037802902960a04309924f0532126457181c9069f3b0c48843158b16244418a86b518063bac8599065207e44c403380e5007e01f46f39271248a1b4481092f1219e021c2ed431592220d4c9328ec31bce0f6a0e4c3531bce0f7a0a5c0290502184c9278279064e170a037c2810c260a640a5862900de07241a783151b810d3e0d28c45071224420e4c3151b4d01be14086870c261a6c037835707e609f413c82c50532162c1d981c9023a051c01b81a70d6a36ec6928d8b069d069e25a8c45182a069a0e4c6870c2618a485c852e80df09f413c82c50502184c34d828d05260a6434380630c520d5c0e4806f062b1ac483b41c98b160ecc10a81c91b7611c423784b50626034c2b0862d19660ebc1fd8b74842b162c10a8561262a49947b442158b16085435a8c031dd63eb481f81811221085621989e31f0e07242d882151906264481f4215842a402c4c4414b84fa09e416282810c261a6c14682990d0e101c6c183070d620d5c01b83150886052c08e844307e61a6c343858b07661024340833b073a35b425d8350873b110c2c583f3098236ec1ce440997e21ad21abc35722dd101e13e8279058a0a04309869b05260a64343832708de170c1f9868115ce112c2fe80570d6a28d21a8c363069f2a947dc872080c7449c1cd834f0c22018c2ac87be869f18441d1855b1e3e18347c0406387360d44308855b069e3fd200cc063003110060e58d6e87e3422483290ed21c21dac86c43efa65623121e4d12719ed0ebe8e983ae87773fb4774837708c63eac22f80f91cb50e6e16e839a876f420c26c908887370e6c78f855b0c260e8c14090870d3a0ae48c485d907f20ddc8668d8d080a37dc6f383331c521d2c80f86f7213d0ed626b8635119d0ece2c583f31856300c87643b18106041498c43af8b163b0c5178eeb207e40843cb8fac873b1ad44fc8c2b18063b2c7b5439b874615aa0dac2c103690e5e2c089a4871b19ec79c912086fb32ac60384f318910dd62a6934f2242111c2964373827a1124977436f970636ec23784290ae90da66dd84b5097d0cde34d833686a318443068cf713aa1b442bf8f4e869f096478c935b26150d1e2e7822484a3107c1284345841e269a19bc6d910250ca68cb83290c350cc64e088f2865f0d4c1cb43278ac215a2190c9d50da90c760a38ffb0a610bce441930285071a6c52441a59bce0694179414b9b46142c6c18135006e12740a5857b0506130218cc43b15010c1e12c8a5b0896051c29942c986ae042c164430194924032131c01d0602293413185ad1d56172491889f9060b090c1918a628603007418041b38c9e06ca180c7a3232e0c02131c5c511a210f41314301954a090c51142f38a162e2a052c44b01490b2614091d480bb017413542c3814e0062013c2c1004d0aee33c866b225d071e05181c685730d5415bc27907210a9e37492ba853b428425f429b83720f7a141c4bd24ed09fe98b82a084f719b46bd426d96420a1a134c7191059098e21c8bfa84bf245c49184371211093e489824e84bb112475a41b58b8206d212cc50d2301095e1a4869084ab03ac37741f783ee37b2123c2ff146508ee6a29358813b038404e42258cf6492429842118a5e403483e41c7828e07aa0dac3550505032634e849905920c84064823a834f162c87490df1dd211f460141a5840e1b320b4ca5b006e14ac60b414f81e60bd2062c2fd07f60c9a012c2230396009202cd32300b10076062814f12f200720abc54b2335053e00e814f0d360d2c1db8391051a0c020a7c01d25e6184a0a5c513093a15ec0f084c28293007c055414585160e420a1c0bb010504fe3dc91be82773dec7ae8e791ef22d747a84139807e0a9a09bc67b1f1a35049728576826709b42d685e881bf18d495740cd97561aa2062c39d003901be9339372803b01bc00e83b702fe449c0628be3168a33dc82540c582fe031400e83b7224e27cc06640cb85621872062c17f224e00741db806f19ee032c1a680df018a0fa41ec8b41022f0ac48e540df803a05fc1db80cd80de3bf42fd40cb82fe449c00e83b717c201bc5ee85b3069a031e1ec82b11e6501be306801d076e01bc30940af81aa0a12037c01d055a01ba048c62f18d101be03780af0122095c06383730ce6366c00e817f076e449c4f9867d100a0a5c0f580a315a6) (ReplayFast.packedGroup 6 0x5cc3c083a087670bf483f43af851242021cec0bd01b213ec25784ad1e9a4204078907b05fe0e721cad089017a0e547a680ef01e23b2483d83af15820ce48459085001e033484043af9d92019c81684cf017a03643c1800380061e3c0b983a10747379c80a400380ce1e1c3c1927102c6000c03d4339817a2b0419c4395872a40b21cec00f21150e560429089099e02f4060839502c6019c0008ec901e641ec3189085013a0b3c16b82d320a235a483c4395817a03643c184fb095e0e463189084817b030c05e9087090211ec84089eb21050e260348fd6870b3e84182c34f210902f605e8071017a030c8458305070727ac84043058706422426880d909063b2407980ef20f63d34816865109660c142cd8a288707134405e80d9018602fc5a98631210242148aa8483011612b40198ec901e603bc8e8902d20f63d347eb830505fe01a40f892da817b262c8418475017a42021bec1ef03e20dbe80a8d9d1fad02f6079907b00da133481680ef1e9a021405e86ff06d327dc83f40bd80aa0c1425584af210a108405e84530a563e82182c7cf054a414205ec305017a17548284357826a41e21a8d08116a6420a1a7c1cd03a240540868b9486734dbc845430d9d9240b405f830c865305cc1d0818125ce3e8218ace03061b05cc1d0818106190c460b983a1061b1e047d0430588aa31042558d011f410bc62d783288577183c643427f85760c4413f42bb8bc2383417840e587ca039213dcf011589096e2438e82836f189434280a9036e44bc33482bb04f619d431f825b060906de18a81b70d7e366495b810d011e02a4342830d030a11142628665133a0f5c8138e0e861b366495b810d011e0c342268d8106710c362f0830d256e06dc35f80a90c4a1a140de93890ae6130a0dbd2b7011e096c2f0834f036e0a8424d8334869f0c5495b808f1b3204343378dd704b60ce61968445006e0b048c6902705410cc635e9027231d077e82d81de862f413c6cc431584b647e2189cf2d0c390c1634285d70d821a02180c571240d074e0e9804301f6021c03684db05fe1c7c96c872d24b606bc04d855f09561282179c413096222cc661809a85b3064c164c52b1e9508de11b83d88587149422b4283803e4baa13ed127168909e62af858a84e70e8c2024263a0ce42d416b8f6a843f1b6480c421587560cda0d3c215034e302410f868f181d087e10f8611180d087e0d38c09248a098c5ad821f181a09ae1f283e6843f069c9228ba1043e069c60486db1bb6090c1de8d6513f1098e60591a504c62e848938a75181d098e60581a7181218ec9228263208a2bba131c1a704c2302210fc6a5181d085600e8a76839337ac16c41a78c1e2b6a0d2c695070905ee23e817a8287006c0a1418584ce094c01b418381f2087a0bdce3b00f505e60bd823282970bec6b74147814a07aa09fcee7026f3bac2b18ea2826b08bc00e826a81cb18bc8fa86d70ac63a3a066c4cb095a1d22064ccdb030a03240bc81831d1503260c287eb1cfd02064c1892e80df1af4097848e80bb11c423780c31a6d012634d88188073033400a401985f6100200ac01500c60ddc02480190bb2183c78f908716d201741648773039a020454c81531c3a3fac86b803920c63d9c09f84ab00de49bc774406f84e6036c999874680bb183c78f8b691f56369c4698fbf0c1e3c7c5b48b511b4e3eac46983170d3a0ae47d58ee9007a183c6d388d3039a38e484383771fea1b7c255912f00ba39747b380db01360324381877b213d0176831934907dd006602480150032184c0248015050601740a8806f237202963ff926e80df01bc02e89ff21be2a6486b8411210e0ddc2a1876f22a5017634d83010a5a01741c88353010202948dc83b103ce02fc70740a5834e0eca02ec561029a2b9c1ca401980ba3c7c00c8b6880bb0a0c297805d13fe3eac1da91528093156c30780150ab601240728fbf00a20292072c0490ab61a6c00a80e51cce01442b0929481cb156c2aa82830a620154052c083017e0bca024c0150ab601bc2aa804900ba3114040814a80bb4a1c1c7404980c600542ad806f0d3615540408049188a158402e80a5049a1b2c1ca40a58aaa162c2ad82af0d62346c48886b518060fc4898914101a61e0202ec69b05720174157833905e502060d2838e8093018c00a855b050601bc34d82b90d06155402483270bfa0292037c47101a60bca00ccda71f564c9c63c4015802a006414086130d36018c14c8293051a01bc10a80810aaa1ae4361891105ea3fac08583888103018c13e82810c26006414c8293051a01bc10a81cd0d361a0c13c8147224202040d2836f062e2c0c0f083f30a2a1ad46158eed216a434482086e521b60104235408184f2018c140861300320a640378215026a051c01b86830b16244407283f307661ad418980811a29039634d8683188a10941c5838880df0a6414086130d361a0c13c806f02a2158423792650d6a24140a5850b034a03940e481370b86493a09bc14d007208b43cf856124ca05440d2850b0d6a047434d8683026e4a4432386810f2a2fb468a833b0dca0c2c13188e907ca0d8c5314263a0763ab47a084cd010a4dfa0e4c50b06ad03960a885611afa44c43ca86e50d9e3452037c06f0aaa27fc9a4891080df184c341806f08de0c4c1a7406f809206941a740498b16))))) (q (q (q (ReplayFast.packedGroup 6 0x41ec816907f080a25fa003c003017e07340e881d5202a3e8469e852b1d51000605a8ec901de3d34079907b000640b402980bd01b202fc2ce8045039a07440809015210a09a48f984cb013a0f141eb8001000e21c483c4045822a02d476480ef1e9a40b40298ac70e761c4409a8045083e10848419085095e07f209ac115205a014c563873524b6167405a8ec901de3d34079907b01b22e4c04d8231095e1084842405383e641fa022c0ef1e9a000c339867f017637cc6fa8045008641447d0810f00a5045681680030cfa19cc05f8df31bea05cc0be8b231fad04060ea8100816b40b408a8fd703e201dc1868067000603645a99083099a04d4078907b016a49c47929079047209540458087210a405408c810884ab41fc03b902d16a6420c09a80f120f61334186806713ee1bcc12a411580ee0c34033902d000602f406c80bf022a05c483f835506023e8401e8b5300f6420c37984cd026a03c4084907b060b421404589f68603000c05f811502e20d2c1aa835320fe4b94816818b12c6421c18081cd265a4dcc3fd430183e62ae2172cdf31bea05cc59183a08463000c06080bb059e0b5c169905120f208c4030925305890b662af82d884d3000c33e86730cfe03046f982cf05a609a216cc583210909a612b907884ab3b2405ac0bd25ad002600e810f05b1000e05a908700123b248168187017a4b5c00182e51e99074e2659084800740b40048ec9007602d48438003017a167420d81870dea1be437e925b0e1a1c444ed901503a6420412a84ab095e0da212ac0bd01b202fc680809b09f63e84265830483a7002476480b5210e00ec05e841b0dfa1c4437a925b0b3a000c05f84b315ae0334680838482030d3c7d04009816a421c00180bd01b202fc0778f4d205a16740809081096600240e681d503a23e8480a834f0f4e42142af84cb04d2160a004c0ef1e9a040484084b30012420c079907b017a2b5c3848711094a06be038908a820300247e19082801303bc7a68085205a03cc83d80b5210e000c06c81d32102002425584af210a108495983010abe40540e881ef04aa20ac0d78fa101ee04047eb818925c90956266806d0b3a1cc439681070e221c7c3998f0b063e086a004c4cd205a02d48438003017a07f43c38785246a373492d82550012118217ccd1f1fad09560778f4d205a34047d080d9017e026c19481cd03a2157c3d3901483a740b40778f4d096607f43c39235238902d600180b521060be47a6831503a64204259833883a70c5481680f320f60be47a680b52106000c06c80c300aa0e5425584af210a10841808453202a14ac0f78fa103a609548454395862a0be47a680b52106000c19cd02d099a02f406c80bf045a1fec2cb855f09f61e148f48dcd24b60ca477d8d01000a42147d08571069e064c9739015187a06ba18ac00305f202d4841902d026b3d34764803b099a02f406c813501ea04e4381872b0e6e1dfc3c3831b1c061bcc18a9081067213ec4ed84ab095e0e0e80a8369a57e421219cc085099a01b406c859722b2157c19484af210a15c480a81d103de085c0d883e30e390ca606c80bf1a02026c77d8384862b380c188c6f323be3b0217cc003017a03bc764902d02724b5c172c6f3016a40b4078907b2106133403680bd04cb41fc1fd89f7080a20e20b1c0f120f603bc7649083099a02f406c80c3018201046a7807b0bb21bcc37e871102c61944324908a82c740b4078907b099a01b405e80d909fa14048428597092240540438368827340b41948ec8816b000c0618df31bea45745c14003800642242cd902c8007422405a908300063d34816808500da133c05e80d9018604e40b1878309f612ac25784b30706421209cc1391d9203cc1d9907a84ab12ac25987950842420209cc1f5099e02f406c80c3026a1e1c3c684fb095612bc2599085210246ac2af8584826b01dc05e80bf24e20c52001c0b5210601b484480bd01e241ec8168003210a022c09a908b05fe194412a4135a10a03bc7649089017a04e409a90808273133c0208546826b421481681f501e241ec0778ec9026a41e417c83110e0104d602d908501de3b24132813905ca175409a41399d9204e482842658de6477c1889320800703c483d84cf017a036400186f30dfa477c388833909f62b0420784ab0f2a422a001d02d03ea03c483d806d099e02f406c80c31be6000c27d8ac10956422c13290791e4a0e5491a833884cb20343ca87c90bde09921cac0c308220e0e96f9080867302f4078907b1582422c0778ec90e5e0c462ec864e800740b40778ec900da133c05e80d90f0e1e0c91a800301e241ec0778ec901860bfc17c908b20f20c442518035081e3e6c39785d90f510c4607783831d9102d684483950622421421380b51e9a03bc0788ec920f60bfc19c908b0f0e1e54938838389720eba05ad089072a0c4484280bd016a1c0c38492710e220ce483d80f3205a3b24701839d03023e8205ad089072a0c448428427017602d476480f320f640b417f82f9211641e43ca84ab22be1f3c68090511f424bdc11792c6816b02d405e80d9205a0e0c7d0818103aa2d547014383899e02f406c80c3073a1bf438884fb09660e0a1cec077017a02fc1dd8e028623133c05e80bf073a1e1c3c2927124b60ecc83d80f101e63d348168ec9095e34041888e028777) (ReplayFast.packedGroup 6 0x16940418b85027a18343c84053808a3d3481681e1202a07bc02085970006073407582190e6e49c402992d6817b12ac25c81d309f5014e0228f4d205a078480a81ef0082165c00181cd01d608643868487210e14ac05e4045808207342cb809500a642040228ec9205a00ec06e898b090e1b0c20f90870a56380480b403b81b6000c701803b0df24224386900281bb16a45a9898a808b40b402080532102037400080f3210e02540e68597000616940f38205008a420c23d84cd05f2004e0f88ae500261cca022c05f008a04f4041405380a6037606e902c8217276c8164053a05a011c0e680410b2e000c259809b0e0a1c3402982188203380c06d8d0c8027477c8fd84610026057a01dc0eb000600ec70186f50df2496c386809b1c4a276c255838280a303ac00182a68013042c0288189001102ee76480030f3501d600084ab09661e7c7a64041834e02ec0208075210102ee8438041210202ce24081a68083010484380bb013a420a020c0410aaa40b40c58fd7000203cc76480bb0166420a079c193020902ee02f80411be637d43c880bb01b212d42dc89cd0d323a949a940078222043c20f8df31bea001a06cc01d265902ee020805f083e114c3c8881b0176010402f87910b9e107c6f98df5139a17d423740bb8082017c3c8841f0f4a114c0db80bb202a021c255800302a60364843800f211603cc0c482ab205a18445a68fd720f614e4844806905fe0dea079c25120a2421c20f84ab1d9200fc5a69089099e166412d40d9808202ec80a800300023aec0c58ec91fae40b40fc80bd86fe1be407180030412414205dc041008b017c3c8808f021a360420f84530c4601140f0860d26a1011602f8791083e114c311801d0f8501060018041210e02ec84180bd1fae030406c8045033e241a022c0bb2106011420f8041210e16645a69088808b03647648041210e02ec8419081008a000c078c2330dfa1c44066839081b3010484380bb210602f47eb80c100d240b4075859d03e22134078908101b2109c12c828f210903c602090870176420c05e8fd7018240b42ce884d03e203ac034841f01b30aac25b907b21162b0426882ff0de1030603480010902121c8408ec90a520a94155800f0762414483d908b027a40b407684d105fe19442ce81f109523d346ad84ab097235c40459084817b01048438001017a120424390811d9214a40c483b0817b010484380bb2106030484485990006241c09e8631017903065a98dc122ad02f684290891afa304480991d68177010405ad087013b11ec0d3409987021302022c59d2059010602084ab00890106295908100ea145c00180990326010204cc52b210201d428b800300024154020cec9008208cc37a870b22d210fc8418413072101d600084831d763b22022c52b2102145c0018001008a420c75d86311d9242142418041046612b42098074808b14ac8408517000211d42088045027a062c0c9879f1fae40b47648f4d008205e42598075a40a1bd2022c9110007000c8164007a29e11ba001c1730002000c76480071fae05d482a8fa0800f05cc6f380031d9205cc00380239f42000480a81cf1c5e46e48288f4d055641ec3b3907e800f05cc0018ec900a20004041400382e601dc0c083a11f42042c001800702da05ac8728f22800f01dc0c39087027206047d083a102e6007408580770592420479883b7210601040718d5317b1000e03b8187210e04e484481811f420e8408580e302e637cc6fa86730cfa000c7a6803b00460d2c1649081008a01d484183b726c60e8c07181d1000d01d66f3901503a20bcc1c8404582160b242419080804701dc0c08fa108e60e82004c01d02a5001e83f80072102017c295815306d60d34828874d18b641e2003c41119aa1182001c077030e421c09c81811f420e84071806702e6000c2338203202a021c83f80d100ae023484481f502160d4c1aa834b15ce054c20780230a56001c83c830307962dec2b19085084e420c1db8f3123b5001e83882c4800719f433982e4800341fc00090890d9e34fc8454001817a40b4029800121020114764830d0466010437a925b00062b5c00440038ff602647a6902d013a40540e78fa100ae000c08780012102011418681631d9208cc3798719000e02ec2af8583210a109c5789361029a01d46e0409d80024204022830d1d9208cc3798719000e000c05f8119038a367c16c409980024204022830d1d9208cc3798719000e40b400180bf03a2040480a9085023207142af8582808b001c000902d000602fc0778f4d008a07440ea90151f4204648f98d3d038a01440aa91af03263702022c0f3008a001e003809901de079a04cc1cd000242048168053017a3b2418680411a2200268628f4d01e241ec1fd907e800f07340009081000640b4029867d0ce619fc06c80c11be6001c764830d00ce08cc68892711e9a03c40b1809f014241ec12b88cd20f242142658f24800f07340009081000640b4029867d0ce6036405f8df31bea03cc077907b1e9a011c2598ad704d21c14383870d0ec241fc1fd82fd0436085c195817309e22c8c1c481a88003000c81680bd01b202d476480f301de015483d8f4d0002421c5a9908300da1334003809d00123e840f1804304d2026413286fe813b40b405a8ec900aa03bc7a68001210e001c0798045817a)) (q (ReplayFast.packedGroup 6 0x420400180eb00ea132426f84e109c6420c8448061211611d40fa859b043207343938ec91a9e014431a874480eb026403a800700f63b2439381e50ae2129a03dc0112102000c188823280eb40b40758003000242240fa859b00c208640e680ad0042128a030c0990022420439b805fa46a3b0201dc55f16d500460038fa1002200ec7a64011800212e472b805b015a10842298e890b8a145c0038fa100be3b2401e81cd0c62420c1678093000611f4073807b0dea46f4376812d01ee00440c2824920a1017e02d80010972013c210810508a615342a78053a24e3fd2027c0bb210d01160038fa1007700ec8164043800e3e8401dc1d50075002629880088077014c83d804f1d9201140218061000e3e8401d80fb202a03e47eb80030baa017c39c82cf05a60d5a02fcec900c2023c6f98df51316121c20f837f210e11bc6f38dff0a4a3c32029c29f0085013e1528043808641440038fa1055641ec816822120fd010e0218ec90006125a021c0531d92001c7d0803b01f23f5c07d9015040601140708043012a000c000909b1aaa01e437a925b1c4a421402f84e12112013c816403b8076421c03a80bb834e11ec04cc631210501d601d9087008a03840038fa10086000c84284af01361c0c384871b0e2204b403a8ec9013211ec29b9083228a0aac007907b0ca2422a04cc0450006001c7d08043210e421425780751d92015428b8095242e420c20f8ad480eb121c080403b81c2001c7d08043000601d4764803b210a3864712403b80ea3b2429a80e1000e3e840218095000618c4841898b02f61bcc37a8107237a04b481680071f420114219804f007642242cb84911cfa20ac80a4075808a03840038fa10006000402a8105205a063c7eb8075210a108404c81f10086056c96984ab01f9026607085970b3642242489015013202d627981a68133001c7d080430006026c0d6907e80eb038402184af01361c0c9058712808b001c7d08043012a000c8408d1115ae3b24381871b2416069c23a84812106421c03a8631025a130428b8009081a063c022902c812309046ed4075800e3e8407c80fb06dd017e318898a80a73b248288003041641ea027c0071f4207542cd803a808b1c4c7eb40238be63f5a006c0071f42000c000822107f603147a6821d059e003418287328013002420f802300aa115c020c60d0969008e004841f0c6242140118ec901ce001c7d0803d0b2e000c02091450f321e1a020c009083e18c48428023096e422c25a915509ca01040228451224e182c048404590b63802020c41f00b64932011c4ab095e114c02d8f4c8013165c00190810012008c02081ed01a642042cb80071f42000c000863122aa4214010808b099612b4041902d031e03ac0ad8fd71e9a01a47e381cd15ca25ec39a873b1b9a1c4414a84ff0c664b248454023801242042cb8003205a01040038631008a3f5c6ce818f004501168409085095a132c04580eb0b2e001c7d08003000201a40f8815b1e9a02347e381cd15ca25ec39a873b05ee373438880d7052a13fc2738633211501060788ec8802708cc37480cc8013001c7d090810096421c28c848100123f5c07c902d0b4a07c427288d5039e40541028012801342048438481000e3e8428c804b0b4a1394103800903ca004e2ca855f0ae21db484240098b4a40b484090870902001c7d08519001206844c780071f4200040ea81cf1e9a405402780ad22e20262004c0071f42000c6f388a3039e4052003c0072102004c0599086800f001c84180130169001e02f8013210e0024000800700823b2404180d903123f5c06081a6808301147a68007083e01042579149210901060018013210e121c70186fd0e221be438680db001201042cb84fb099e132c84490851b3e042c80a40458026421c00180531d92039c24382a70089014e004841f00be001c04680010026421c0208df31bea020c06c81890b4a4a142948fd7170a03042ee8ab7168d011600480010f3e004c84380410b2e039c24380bc8027004c84286310089004e00080091d763b2402284cb00264204295800701b1011600080411d763b242cb9083131613340738013210214ac02284ab09f602ec3c340458026420407380090082165c00180011ab6405c7a684211c06421437e84af2721004e00480410b2e000c03a82330dd21d22004c0410b2e000c00081cd008a3d340f0902d202a07bc009908101d6086439b927104663b240048ebb210d002602080451e9a014c0018013210240b40f0901503de165c0e680eb04321cdc39d8711246a14d4240800901ba3b0484140dd81ba44fc27d84ad210900260018013210201147a6902d03c240540f780410b2e073407582190e6e49c41198ec90e6a47a42af8dc125aa00247eb40dd8996439c84240538006004c84080451e9a40b40f0901503de01042cb81cd01d6086439d87110e6a47a42558053210e0af424081fd09f6420c268908b13a241fc83c83cb0362157c8af40538006004c84080451e9a40b40f0901503de01042cb81cd01d6086439b927104663b240008eba802701147a6902d03c240540f781cd0082165c00180eb04321cdc938805300263b244c592d68027014c84184cd205a01042cb8003039a03ac00080f3210e169423d80131fae06249734053808a3d3402b80410002107c0298ec901e6) (q (ReplayFast.packedGroup 6 0x4d409584f710dd04b60958087011206f4096413d9b422df209ac08b011221ec30f8880825b13dc4228da1106504ae0458089110d035630f8850815704ac05581228173409c829918c8157022c04280890d7a1aec40880b91a9602ac6ab40b9902232f435d86bd015204b416680b901aa3142096c8110116022470a874316da385a095c6d9011602240918811069238545b685a882470074096411b8c2220f208ac6111111003608a887301c215442a5817f023600340458089025a1af435d88110aca1814055d0530155046e08a887302fe048c09c811b1012371a08dc139023603840bf85510a6a1b7409e920d026a04aa09ec087010a35d43e941399cd2204209ac6830ff236dc0258d870f8904ae04380851aea1f72091c11510e603842a8854b02fe021c042880f02561f0208dc0e102fe152c2a88087010a046c40787c1024604ae93587e0824703840bf854b0aa20b3c09a411b859e03840bf854b0aa21a0c08d812310121f5c89d800d0255048e070855102fe046c167854b024604d43d74123810a022422d8122826b0034095812d8ff2040a091c0e10a6a361c34186dd0096048a095c08910220d242b2412390ba218c42786231b6d046e04380851aea077408cc1231195045643081151b86217208ac115111e202c44a4115803a1fe435d8dc681bb037454f41138a1e069a088c03724a64c72087c1450451042e8dc814f0105041e85790c907f640ea080d127144d03f62b7821081ef4a0c47640e1877a0382008c8c7002225bc092895a81c303dc07040f99c92069a070c0e1003a2a9a070c0e101ee184465c40e181ee03848bd80fd01f225cc4eb40f7a3e203dc31a8f3e818b03144f140fd81c2205a057c46f08e200d405740f79a4203dc8bd80e1102e2c7a07dc97319dd03e636d8d6481ef3484079c01d1545038607986db0d7204743388d2101c214bc63940f38db6038435c8673023a0dc4338852f0db62a3c3088c711aca4ab450640e18f7e1b6c35c8673023a0dc40708a9f154e03c627c81a681c304940d383bf125e13e449a40dd850e2df206dc1251d09036600e8a94819b339467140c5806200ac97a822a802b1a6c35083ab0c22005435f86b8818300741e140bd8756007401c40bb917a02ec53a86830db234ec30780bd066e03044778925067e44d418b88aa81831a4c476826b11e902f613a88f51dfa238c43380ac817722f436c86831a7629d41d5912f04ea0b82056c3e924a20ffc192807a81571aec198409988460b0a048d127158900fe01f930e811b4c245da83da80f70cf482591e70f16459426e81f5244d01d6121913c80cf0ccc13940618a6a270202fc89f12b9015e244861a80a33c540ed404f91921e2c46d404ba412011621b81a6808716ec2eb404185ea497405382c1006d008e31782f08027007452b401182460484525400da372051a004c057021a07840a64007a13a3bb2001d229000600245d9400387f200349148007190e00740018a90801b183c914400999161b6c15d83bd1ea5001e3088c848007322c5d98007161a19845b983530005001e91682450482090c80585ad10ae216419e869700ca205c20a80ff0dce1d540038b7307c226e41fe83ff070e0c940e792d2800f18dc1e292c325fe3222001cc671911000681680071f42000c000800903ea010c075859b1e9a004c84080110956356c0e682190e6e482c020800d004501060218f4d0026420400884ab00b6107c02084548023010c7a68013210200242cd857f002201a4033806d1fae3b2484191b9031e1694155800f20f6422c328887c802300242cd80eb0022421426a81f50116001c7d08003008a48e44bd920b039a073c80a804b001a1f547eb404b8026420420f804b009e3f5a025c00100863d34009908100b602ac80989af1a8101160099081008a3f5c028800d001e012c845400d80863d34841805f131611ec00691b880bf00448428417246a42aa028c0431e9a004c840805b011a00242cd80eb03ea15fc0089085000e3e8400180010e6e1e1c10c821d228a07340e7831f0156405483d82e305d2044c809823b23ba15d2022c0431e9a004c84080090b3603ac0fa8003008a41ec027920b0e6e086410e81cd03360c0c1fe404f800e3e8407c800900061792025c30b20fd01160038fa101f200242cd80eb0022421426a8003009613fc02287868097001c7d080f90012166c07581f500060c7c10e8737008b482c2f2401380863d34004859b01d6004484284d503ea022c00184ad00263b248dc8045090211d48439083031e0aac7eb907b00d2091c0d74045886603ac27d87890e1a08640e68fc6801b063c8434009801242240d39087090211ec1a84009a11200448428009210601b426981a7131611d41be908105560a9483d905120fe03ac00890850116003427c874113ee1d62004c00716a613948aa842900122e0c30784e522aa10a40038b530a62154a008c011008a3d32008c099205a014425580071f4200448408003009e405404380fb03de073c025805f00020bdc83f830305fa41ec1718149058d017e003804f03c9012e23a84cd082201b4075804b0e3a48e48ec87170ed248d409584410122046a027c05f00a212ec0278df31bea1b1c2d0849080bf0144008908108ea133481680eb095642242cd84fb00be1e1a028d02d0022) (ReplayFast.packedGroup 6 0x33c030832f011a03c44d5902f16f9033e03081a70172018c19783a70c2224b42c580e101ba1f9407980ce81bb007409084f901b903862c588771172033e71f80bc80c702e403080e10a6a152c3ba81a70c22052430783f3003a05441d3812d1f5e018c067818713661f920a4c01d119624e449089b3114d04b60908125133501868938061195102e600e8a9c80c30184056c611194102360968c6c80c302340968c6d034e0184070408d803a2a7458c89a50fc624b203ec2250b7616f4227808c8047008c1cf400f8292069c007847b090238cc05c8e30801f003c03e82ad02b6063c0e8407d82b605dc03e80ac82ef05dc00786850d061a1c3628b530c62069c25f8559032e449c3dc8e3082ef1a1434186130bb2003c152807d038a0ab414c8dd31c82362471e8e1b000213740ff816b1b7102b600786630d060a64056415b801e0ab471c407d80fa0526156800e80fb069c0e28e1b01da003c34286830c260a6415285d90be200046e98e3305f62dc411184cd08f635440a48e392372063c6dc81f11b11003e0d3807d03aa1a14341800f1a26056c69181771a1e184c11185d9266e2dc43a78cfd0ef2267c6d98d271a56133420b846882ef003c99a415b801e4cd400784751a4e1a1434186130be234d426885d9090234bc03e80ed03aa344c0e282af1a1e06440eb815a801f01f40ea86850d0e120c23e81771bf237f4228899f06fe003c2558d471b92381c17f86511e2505de23e848302ee0a8c718868706fe38ca0bbc07d05f6121c24181d5038a1a143418687055e184c0f58ddd1bb2378c20f899f001e2d4c0c8927f1a8637a46f28d7f1ac613440ff817683d7176423e84870906039c3418687267247ac379820902e607ac2ac8e5083d705cc34186870172156472c40b98d0e1a1422886c503d501f60ea81c50d0a1a0c3438d191bde039c03e86f323d6069c241847d1c42388c1bf800f0c26373c715899280fb071434286870d120a2471081ef1a622b0c03e92bb1b9e353401e81731ad6386c05c8ccd02a202a422c41ef838a0a2471086850d0e1b1423e84511c4607ae4cf8e0083af34140f88d0a83ab075c0f585f9052e07520f6d127147507ae14b8d1c83231a0c34381910ab1075e34291cc838b07140eb86c50c6207ac700899f097d07ae342868708a20aa471881db8906069a0ebc2a903ab38cc0e9c47d034d07463419056839f449c49b41c585520aac68e41b5973618bc5cc41b1895634020aac63b02a906be676862f19dd055631a8cf081ff0eac72140658d2616b4032904b102e0fa465283ff24a203fc321864102ea0552081c6bd020506b636792ae82371a4c6e2400d8f42003206acacd01aa0b447ac40f3872e269a03dc19f009306b40cf807b01e631cc02489330eea32b4087c11b034d012603d83ab01e631cc00e8aa313de32b40248061034d03ce03d80f3197e1dd40788cac81e701ec34d801d0b8a03cc43483ab066e0ae401c86bd0d8219e408782292372443a0d0d04b23ce13741f4833d07fa0ffc3c5916501d207d40ad407b83422f0458f83e9003a2a8c1fe83ff01d201ea079c0f3144206bc9658cb4835f18440cf41a1833e06840d6c6111969068600e8aa303424b2c51041a194ea067e8938cc08087111c021419b8a1a11b20c4c281079a0e620bec17d0719061e63f862f190105f612981b482f7188c75c417989f2000a056c6670d0a42f2006c00d015901ee006807a807f003401f416b801a49620b1c00d261d057e00691d882b700349134155801a1f420a9c00d0401053e00692d8829b003491c4017801a005a0a4c00d0ec9051e0068762828b00348d3413d8896448209cc0c30bbd04d64d08439063104b62a780e08257083c4d241238c2224e208dc537138104563078aae821b332c9368bcc81ab2b3450882d520b102e64b2836d07ed02d64de862f137502ae3e688ec810f20fc043408b86761974063408989ea069a043c60d1981021625e81e703d60434164400da24e0034043808b0fe221cc0428089003a201c22d811a810f022c05a8087003a1fb2043c0b5011602ac0438d610fed021e05a808b0ffa02d4055808b010e021406a87b3041e02e206ac0b5011621cc3ba87ef0c1e1e8443340b98242075a05ac0b510e6021404482db08b6045205ac01d05b62052055c00d01561f6c04587d305b61fa2045c873015604e405a80b901160354405812310f5035627b8d610fb9022e05c888b01aa21cc09580ab0272022c0448d5f1a722222095c6d911010356055898081730034420880b108902d6006808b011202d4420861f108902d643980ab0272189c08180b510161f9c6b0887a816b49a4055c873001a02ac05a802910460354043808907a502d609580b5017202140458134817304ac05a80b9010a022406a8f54817304ac0969029017204f405a8087010a3cea09ec12d0b1504ae09592b7004e06e405a812b245644b48ca412d816a3eec00e812d028a02d409e4145810e022441783d5154904f613f81b70116021404480d51eea18bc6af8888825b02d40438085028a04f40968f35029213dc0a3412d828a04b409e414987ca20ca09acf6f01ab20ec1f28822816b02a409a80d5016a214a06ac0a901a9051e1f28820828b021c044881f07aa007440340d58116022427b80d4827b021c044813c8257)))) (q (q (ReplayFast.packedGroup 6 0x14fc0d342d3890e069a168c55f231900562bb8014859b15e400a42c78af60052162c57d00290b0e24d8014837f06fc00a42bb893a005211bc587002908d62c480148383070400a41bd837a00520cdc511002902f635d8014817308d411b40218172008405e4139888e066a077c0ef0271093e2e2824e853b319c0cf426184c20a22070c5b90d3a0382140c2811f320aec7cc82810c1a0a7215ec55b060d0aee02491cb033d0ace06f819e855f3ffc0e742a78f7a091a14eca7b050d0a6e81d86b72099003e00791ac84070cfc19e8202852b0d6c14d424da0460a1a020c627049a0cd4020428f8c1a0a1a144c60d033d0a1e8938cba836b449c0da4087a24e021a05ad127016909ee893827a8503449c4e3427fa24e27ea139d127092909b6893927c84d7449c42a4269a24e2212132d127112d096e8938c7884af449c6634255a24e2c92129d127170109468938aa88493449c5ab4247a24e2c1a120d127141508ee8938a8c8473449c6274233a24e2eba118d12718d5089689389968443449c4de421fa24e29c210ed12714c1086e8938a588433449c54d4217a24e2c5a10ad1271431084e8938a448423449c59b420ba24e2dba104d12713c9081e8938b9a8407449c56c4201a24e2de20fed127106907e6893898c83df449c4be41eba24e25a20efd12713510766893897483af449c1cf92791975075680080d683a3449c522862f148506ee893860d19ed01260248090835f06ec00a415582aa06ba0e3c50b0029071614e81a681c31af41a980e083630b7401441978c5e12348a8912a8323368c00a4169888605a20c3c575002905f6366801482f30ccc9544177841e04840ef4169889605a20b1cd0306a61af40be884682bf0f3c0d340bb8176230a07fc0ff24c9056e454900b1155055e5e281a702ae13e45de415782921b6400e8a6502be2ea40ad8bbf02ae1dd43078adf00f61ef40b1806313d1055e0a486d9034e0074532815f1752056c5df88f502ee27a412187bd0a3e2b7c0ab8bb082ef0524307807b0db2069c5df81772336152c6e58bb082ef052436c80630c1e01ec0b1c12f1df9057e0ad8bbf034e10e48cb8bc282b718440a4d127178d003e007835c8267003c3be412d801e4872095c00f1c3d049e007928c8247003c897411f801e2e1a08ac00f13990436007913a8217003c8cf40ff801e1092079c00f0d8d03860078680817b00d401783748173158474f40ada4b606c200ac0150ada02361de856a80a31ad40d340159776005400e8051015a2ab2028c01d002a15b455880510c6a0452028c0150ada04543498133002a0144527856d15620eac77e856d0d3600541f2887f14b9014600e801515620fa434a8dc5154901263178aa4802b038465380151632023402480b9064615b43ba81a7017a01442e3865b01e648cc64f40f38cae15b2028c051086610e421d8c372456283a05ed00b087605e2024c56d00a24a74219860f201601242b640b98ada00540468b190eea0eb40b9840307fa194c07583eb07da1b3c31a8639028e0004916824502c6162c85982911dd5005604692cb0172014450d8f47015a15b400a80ff01e608fc05e855481e74a0c5bd86bd01fe02e40288f47015a03ca07fc10b01fe24b2085c0b9193d02f61d580bd0d8208a40e3810a802b02e464f892d002a03fe62c8b18802b02e41af80511e8e00542b640f3817a15b205cc0ad01e628ac2b686d9017228b451881a7001e014477e84f507ca281c90e89de81e715b430780f3011a03fc0d3856d0db2466c66b854b2332320207fc1a70ada1b641f9919b0a9603fc669919918f903fe00781a70ada18d427a80ff225e314c8cc8c3681e7003c2b686d907f203cc8978465056503ce0d380e1165e13d458040e1801a329a067c3e504d902e6307856c815b18442b6408d815a15b2030c439034d01468938ca9019e0184028877501722cbc4b886d9011a1844594860f00ea069c59584f5139e19845808063159d02e60288061011a0cf405c89ad226a320440b811d1bf60f04338821e8173033c006808d803a0184028912715661dd404640618172449c49b8123017224f400e80610172232c47b80e1001a237a070c0b9224e014449b821501722484453801d1196458406ec43b034d02e60d3868d1952269402880dd017228543f18b1881bb0374030812b1775037605c80510a9604b40b9801d02a21adc7cb408d949e01845338ab10c1e1e84557406580ca0682028c051011a03745c4806117963c3c4d640dd81e2023600e8a9f00c201445be8bc907a226aa028c08d00a233240308bc9003a003454f408d81ba014403080f31775014607080dd011a018400e8a4f15c22c9c5978213165a4ac420189cf0636014415892ff0bed01461ec83dd0676068c028836081e7084c7c540e181ba023403080e1179a397c57040e181c20fa472f9177199503868938b3081bb02344d6801d12c225c4030800d130902364d2808d019f01845dd408da24e0d4c067808d1995033e06e9127194e01841a9821322ee0fb41f583db07b2068c15880cf10f23364317861d03b2043432a85b50b6e049c08f8325083a057a046c3db20261a6c04640dd803a449c55980cf8d360d4c1ed9013011b0eac1c94063801e34ea030c56d003a2a74030832f019e018c0468b89050e04a44d6406380c6) (q (ReplayFast.packedGroup 6 0xa40438243050e008c12d81df025218340b4408784b6008c76a81de805300a4129404d85ea005a014c023067e096c89a81de804700a4011825300520c5c014801702f2014a014c01705ea3e6402682570052021c0a4404d804e094a014c0290099005e00b8256809b48b41434029850e090c080401782ae00a4051810b05ee3e6405a862f02520d9c07283e507d607f489a916106860d04189865d009a186c20986eb002e1cb43ab8e0b0cb235d40fd86d081cb1b4c32c9134816b3e640f780b507ca3a3c07291f50dae068c2448196821700a40ef801d02c6042c143825100ea0402085c01d01463e640dd825102c604a40dc810081473e6413f80a302c62ec495782148147080400e8bb1005226641e8821880530074051810b04a60944067802904ae022411940a382ae095c7cc862f255d00a600e802901460c5c12840a39f3200a412b8101014604442d7828e822300a412b862f241d028e7cc883f033d00a600e802904ae028c1048029036a4abc12440a384ae06dc14380a3033e18d46ed823f1e7e1782051c029043a028c6cc811d256e362c0c44029822200a209fc1c3058d046e125809d1d65043609f81d321c240742b190dc8213008c0ef4037806e09aa063c16305ea031a00ac2c71c0a0052063c10d018e058c7cc8109050e046c92e840a823719fc15883d7057d04361998162821319f4196835906b619fc68b8e9507ae042416340c7803a095c1288f990046043408d80c7050d046e73d843301e2014c4da844922c2000a086cf9902c60fe4167811b050e18947cc862f0ca60c6c08682ee8237067c2d9862f0236333c81186530bce01ac17d933d01da13343ae814524f60fd43a9416384ae058c1438f9901460d4c063c5af018d058e17b8163036209847cc41b19f320d7c0d881c482c73e64051835302c60a72051c0a31f31071663b8bb12542085a0d8c02304a206c4094881706c609f40458f98836306c411041699f32067c14a816905aa4dd20dcc36722260c4a0d8c1d9001a07e20cbc57f0599052610980f103d9045e770811703b6074c06990c70b1e432208bd0371dc234540c088311f490436158829481970d6411783d881830b4c77240b9813a0b4c73a40a9846204741af81cd04f609cc7ff92ef038e10cc8ba848d1f3101f60ab82571c4e040201bc26509ee09a2014c6bd004600a40868f9901460d4c01b83da808705247138256806f068c01b80c10152008c0cd86bd0086122c0d886df1c5a35742bf8489097e10cc8e785a48087068c00e80230d7a00a40868f99015200dc0608505021644ac119823b019608c201bc19b032e08fc0218f4700fa175c227925307b6066c0cb823f00863d1c03e85d7089e06e47cc803724a618340cf83c90172045c11e407d8cfa01f20cbc01d0d7a065c0868026832f065c187819b1e8e1b7c2248373068e460c2eb8e2f054607120cbc10b032e04741b3821f0122389c88d92bd035d065e05481e503463e6411c819704ad05fe0bf8250835f086c1f4821e8337066c1438023073d06961598090833702a411c82871f32042c24682f70486357c1b082b10cbe0cec89c41698c76384c8e541118d86008c0eb410b80460402065c35306460f641588f2f050e18340cf92ff1f31030601186bd042a007410c8c77004e04345d8832301820a1c121878b042e0d4c0e440c18512008c10a8c770d7a1a4c31a80c1021a4abc5d840c1800602a42c09200815306f405491e1058d02a601181e71086027e1ee88490576492a013c0290047009c0de81a325f2042c7cc802306a60f6415880a914fe08e2011c02302f2042c01381bd013e095c7cc862f01960a1c2818d7702ae141c284865f04aa03041f490351dfa29ec0d28251044e09143c5409f8216032c143809f07b20cec1a9892724ae3e6204fc027037a4be4065828705623e642d7809f01530b0431380a902d2131a085c10b07b20ac40658287004e06f40888f99034644ac2d7862114f6122415082f082233e64282931318ed042e01381bd004605e41a6835304a2042c2828bb118ee003410b410b81960d34128802707ae0d4c19d81bd03460a1c7cc85af06c244ac11f91f92346091a013c0cb050e009c1ee82b11f3216bc95b809e8147095c0ab92a104a9027e30e911d05e1009e0f3802325f2028c04f8027046e08d40ea4027835e00540cd81108047008c12f80271f32008c0de83db0cfe0b1c17184892342067a013c023037a1b7c08583dd05ce079a011c25700464adc06582871f3218bc01391f72549009e17c8f9880474cbc01380cb050e068c7cc82fd011e0af401185811c5a31da15ed34b05790bf67cc825705f3485411c42e3a0020b1c00a90e7262e381427085bf03ce02c41ee867305c6182414b8404857f444416340cb8c1a032c7cc81b7033e0f247e98238852b3e640cf83c92395032e06592f90d7a06f417c8d390dbe08d411b884303ce027c06b82bf052a0f7c6c0867f06b20b1c6a28f1c81970a242ec83c91f3216cc0658d1685f306f417c81af002a024c33d842d0c4a04440c28ffb0bad0be60de82cc84bf06f495b424f849e097a17bc01d04a10bd636e91a908310bce048808904750bc6317823085d3465c14342e583460b1a140c1c70a5d0126024828085c3071c0c341a788ea069a16ec4ef034d0b6e23f81a685b3) (ReplayFast.packedGroup 6 0x2a40d590cd146e427c0f989b08153034c0b890cd031a3fb2050c0210152008405040ad804202b406080a18166027486980a108e1030605680210153014c86b81a721be025423884e7015243aa056c021015a0a6400082a50556014c25a802d018202741f9820c818303ac0358377215e418417d814b24f6072c7b18e8921ba132c0a681f3219102b60568035096a030486f40ad815a02cc1698ee2815b435c0ed8ee88143027486984e709ca3a3201ac09d03a63ba2018c03105a6027477840319dea074c87d402da07a027481d401f8062007c01a802d15ce04fc04382b68063030c01a802106f2007c029803108aa057a018c0bf00a6046c0c4803102e20074010801501420a0c14080c9004e02b2050c0a1018600d4010837901ea0aa40894189818e1fca08dc0c3006a00841bc900902bd024608d82d303a6024205dc0bb1e0a027478440bb85a6074c88b405f947a048c63040498092017a004c0bb0011046e08d80088207040c0044185866e0022040c049010105fe02488e080df0124037417b809206ca097c049025d05e6024889e82ef012413a41698092260a0b1c5510011055e359800882931b6400441458d5e00220a0c6ad001104fe34d8008827301240ab413180922ec2094c049175904860248bd4822b01245e74111809223f2085c04914d504260248a6e8203012453440f98d6e0022079c04913e10396358800881c7153c00440e18a960022067c5811955032e0248ce080fb073403e40c78782002205ac049148e0ee2058c07d12bd02b649a920300f502a60aa80dd05d501e625e80f2807b0024071803d0c2201e422880ad0de9029e091824e81470b2462280090d5a173c08a409f8f0202fc82a409785320002021cb530085025625a8d7881230a6c004408d8bfe002203ec01d00f9022e0248bb100ca2c4407c8afc80fb01f400680878756002203ec04900122ec403e8003151e00343ba8151123e04841078f9680fb03c463b400d80922ec463b8b09001a2a3a03ac4b503b63e9a039d05f03b63af2033c0dd20150166349807a80af3a040e98fa880a71844004404da1b6069c8714049811a0022020cb8300a100ee25a81db218d00de804805080532c6c3d08cb0804f160449740218c1e002200bc0090a96005694280098012009c0b18057033e055c12b866104a5002600e8041006e005c02481c70012014c026802105e600ec0448213044200a405481dd0346005201dc053001200dc02680170092071c17982410462089401d800d0416091c07082b2809b014c026810080af183401b405380920024029805900ae0bca02cc20b0112081a02bc049006e3a3c3068017034605f42bf83e50641014e00b81c7037a0c74163809f03cd002602480bd006e005c22481c71b2a4c2c56e80530a9a40142d0800902f9014e01386de8093040402482b304ad013699781df2562095a024c04d05e617640268049006e08e40d0825501c2140c02991371f31014e013810100fa06b412b404d8202095c01b8017009a08fc6df82b2809b0c8c01b801705be02540bd404984a6009c1f2807c808718c41704037806e010c17b8027019e055a021c0370336094a01bc027006e058c020801d04a2077c1e882528083009c0ab403b802e0cfc1b1811d02420aba01bc287004e00dc080803b003a4b2c10f403b803a0a1c01d92cb03d500ee143803b039e010403a825680830f9401381af043a49840d2403b841e02dc0bb8090806f0404021802785ea015c01b8027265e4b0412a4027804e094a01bc02700ae013400e8017006e00ec0208f990092080c029843308920ba2029c0171f32071c0c8852d023a156c1b28131047e04fc6df8489050e46cc12181d0808300dc02682570c1a021a01dc017038e4a2c2198053089200ec1434037809a0a3c01b823900c200ee8cb8f98806f02f400b8d1b003a094401380570406005c0e38f990b5e497c11f833324ba0ac453d8621036a122417283d4804f0134033803700763e643138017004e36fc143819d04ad009e7cc8027047e032c12680170c4e01cc224805904ce0974947855b0272050201dc017009a009c0338037003a094416783c5091218c401d840f0a1a09641938569057604740c9818b04da4c040208edb1b7d01067cc82870082159c1228d668077122400b804d00ce00dc31380731f320074128808b00760b0c13680971b7e0a1c6af82b1130d025e00b823f0196452c890804126163654098855a80833e6400b82870b5e49d42b3403b802e189c03986bd0116494c68d803b016205f40df81c10081022e313844b014e131a01bcf99003a019c128805704ae005c493862f011600dc368857f04da0b840be81c1018e122411f91b306ca0a1c08e8e9f0309019e00e8067050e094408082430b9a028c219811d012d028e143897302fd025e00b85310322140c33f826d25a1021e00e828700ae021c08084f7054e08ea043c01d050e2a7c10887bd03d9019e306804c80af0134306839b00ae0ccc1d24057850e040400e92cb04a101361e482f51f32067c02685b3002e09b42bf805705c101361e4922f033d00a61098231012e0882011c0d122f9005e17b8029002e021c033804d0046028c00189b51eb60842051cf99002e021c0338257124e0424045862f04b61b44094858106ca08fc06340878202))) (q (ReplayFast.packedGroup 6 0x436c6228fae805f0d4c0de83da805704b44b98243024a03da014c07b2016287a012c009000a008402c805300f60066001802d02c604fc00e8635201604047ec924114bd002600280210022001c029801d00122af48058abe801312ac01681630292007400c805f001204b409289c4803300b40b18149004a049400c80fa804b253409680aa8033342465c4011800e0014029802107e6004406e801900f6006e31d92548033000c0c281491c86436c0918450802300140a4800300420fcc0038053030a0554721812308a2436c0228c48800f000c0028185003a2a3c00380050292000c010818500a60fcc1758e430246114486d80111926022461d401180c230d2003c003000a06140988021005a058c00389251252037c45d4007800600140c28011141a00140108019000e006c011c07500ad006e1148021005a058c00e80a3014a014200cc02d02c646e415582a505320004014809f001500460018005030a00b40b18019003646e41558c77023a000c0c2807d026200b40b1801102ea008c1918fdf1bce078c4cc402380060614506401b800a000c0c28a0d000f001400d8003030a04c4029802106463b5c14f8293019605ec75e8471000e090c647401b8006061463b4019800606140c08c770023000c0c28131005a058c09f80b7193a49044ee400d827202040b48344800b0084002400b80060ddc7d1800b00323e7a002c00d000a00440e98023096a006c1f990e28047039c0ed800300ee05cc0288fe708e201c45c184c921b643640ff83a9218e0a34185803f00e50046016800d0316001403f8077000604fc0ed80e7002201447d3903908e204cc5c18f3d09920e2c86c92710002054c8634011800a00b400681d30316000c0b2816700ee014c03f80e302e604fc25a84510122015c2558f3d007a1bcc7b1871900b612e422b8099023e437420783530996124c13c8010800b00b400680e3005609e45c18035017a008c27080251dca010477380e500a611442558efb0efe05649058709000a062c7408ead1a0201e4737400580a6000c1bb81731d261b8c751802d01c61144255801d1d5a066407581f124fe1d7c0ae81cd03c2001404d8e6e804b00b4006818f004a000a011c003045a3e0c011817301ae059c10283a90532000c1bb8eed1d5a3b847498ea309a203ac18581f680570fcc01782a5005e00347758eed051a0a7c76b802b0006000417d806b027e3f3c7768eeb09ba08a41bb81671d5a03a40fa814f028e37340038631096a11bc0998ee71dc6103c1a984ad09260b4409b402f80060ddc01782ab1d7a3bac776829309ba00040358223061209bc93d8ead03ea03ac0a6402f800600b4006817306ee006c77690b521da419c0c781931fe23ebc0c18723236a052c04b402b801a05cc74981ff00d20bfc26e800306ee058490580ed029900a61c78002804b0a641d4401b80a6003401680e302aa020c08782ea802300a41688186801b00b42aa8033004a1714001813f003a0ae400680390022023c00d802b005e024c0a191b7021900ce33b822901de0ec2012c05300060074006801110ca00e40678e3e802300b42aa8003003a02f40be808f00710036001801d04f23e0c05e80388007008403d800d00a600b401980e3004200940088051045605c406980d11cda193404880370002058c88591ed0b36000a01bc021001a00b401980af01c60044029803b02e2034401b82848077014c0168033015e038c008822b00a100ce006816d006605bc069915518360f1c6ff80110c0e00a608682c480230034008802c804b11bc238803301a605c2008c18f24c5003602980110042003403d8025005203c465c402980ce01ea012c02902710036012801d001900960108011005a038c012807b11ba04e401d87a1128900ee0788934804b008401680e3007601748dc829905560a940008f49008e0124037804d206240e47a0902b020a0094327904080df00b407191b91fce3cac7ef8fd1020a00943278ff0809b133401680e300ba46e40ba806f215a3d847d3905f004a3aec327804c80df07c401680e300ba14ac0828fa31f3e0214327910b02d501260168fe921a640ec29581751f51011e03581a71fd240ec7b190af20c207c4259804705f60b5c78982dd035100ee00e802d01c600847618c45246e01440ed8b831c6a3bac77686cf022d00460108049005a058c008805d00763b82008c011013a01bc01680e102c6007413b88a4802300b40b180e1003a01bc04e8011009202a400080a1219102a68dc801d0c320a2c14880d505da2262050c8cf0bc6412c09c409d8092007401680e102c601bc0a88fa480930074016816301c201bc02481511efe021476188cb102e2372042d1b900160a9415582991f3e3e8c4a18000809300441f4817900920464098406f805a027403780e10142014c228801d02c6028c0a08ec3010a232c081817711da049c22b91331ff5028601080a1014b05244a040a180a2027601681632372038400e80a5005a058c7df4083819a18d421a406d8b5a402c21985e708ba057a02ac02100f5000e001805500ce045202ac3e900ce2cca01ac0231b7900b601080a1096a00b404e82d31dca0aac0838138805b008405084b5005a03ac056805321be01b426680350556015415282992162418c10680010446193c0418173018a) (q (ReplayFast.packedGroup 5 0x3c018400b8042014c00380170016294c01987a11575002e01080070046007c00580128047000c01680dd026a04b4058401f800600a400880190002014c00b802d004a007c228812d0a3602c200fd0bf1dfe4254839832305f6088c6d4873d23d6402c1384017802e2a7c0a48109004a00840858a1d2405005e0018053020204c406e800302620024465853b00a6146c0804015929a01940884013957e003600d91928017004c1f481088007000c97c80348007002400b8003004a008404a8001001a0242001c0350d7a00040128021012a005c01680030056002c029812b01fe0cec08e801d06c629f2005c001004a0a04299852f002a02fc061801f21aa04f40058d2d0119002e0128281018614bc28690970a66016c05f8021012a002400392890052004400c80010c0202ec013864f005e008c257800a804f00040128021012a02ec0048026802b0094297850d0a66014c01a802d006e0054095929e804700946948022806f00dc00ac025002900de01282810042025400480072512000400e80c9006e03f401380ba806f002401280072512000406485330866008404a8053006a00b44888063032a056c7358f3705b61eaa01ac007004a00dc01a8597025e00e413c92728073010c0008030806f00d42cb852d038e09e40979272806b04bc00b8b1b0d2a32c46e28cae8067014c55e402f8b02311a000c2ad000100b60ab800080570514000402985460002012c0f90001008e76e8ec51de63b3c73b89431d310066154800080230a5c000400b817204ea004c0c70001001e0438000800b018c4e94003800203e40af4001802200040018005000e281400e89731505001e002805300023122002c02d0006001c29a80450a45000e001800500a600040168185000e058c00e8009001604940168535003a146c550400b800e002c001802d000a014c0c28001003a058c0048089005a058c29a851b1299002e00e802d000a058c001818500a6001c000800900424d94005900b1231002e00e802d000a058c001818500a6001c0008009004204945448a8b00b20062004c24f01ba0114543400180420fcc00e802d000a058c00181850042014c003800900460544000800a80471ed403388ce8017008c7404001803a00b40028163000606140a88011004246e415582a5053200040058899076a098a004c003000a002414c838f005a058c8dc809f1bce07a2004c00700120374029802107e605540ed8eec8013000c1148011000e00b40028163027e0ae40a48053004214d40048025005239f401580550c6a00bc01a80330596049485188ed056a252a01ac02107e500ce0168163003a) (ReplayFast.packedGroup 4 0x7402980210012000400281390016001c03280028013001c004800b000200344a4918716710036004800b0002037400680db11c5003609c80650015000e0018b10800b000c64740018006014c003800b004a00b4000800f0c2a00140068b3d162a16b406e88031a122c1409189d6801b00140128001001e185401680530016003400881210f7a048c079400d8006002c0068005001e014c0098c9300963182009c003000a16b40088131100604a2008c01b209500360088005801a0014009400d800600140128001001e18540168053000e0024005804f1246090c80580a7117500160058005002a000c0988053000e1764045800c802b003c4df800a800b0094000806d0036014c0168139255e001c330904b000a2b42007c00f05b2004400782d90027014c003800900ce05fc77e401180a6001c004800b002a2392007c003000e1764098800f162a0bac825400f800604c4000802500a6001c036800d8f422c3a005c021001a000c005800900a6232c16c8a930166402a006c0030016036400482d91195002e01280170016001c0108019016a42ec007800d13860c8c55f400d8016001c05a800c801f002c00380b500220094848802920da088c00c90bb05f6000477a8615004200ac1678da90e7a47ac138801b220a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37731 : (runProg 6 (evenMask 217) (s37731,get4 s37731 0) p37731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h95 h100 h104 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,Z7275,(R u1 Z3 1)⟩,⟨(R u7 Z725 7),(R Z5256 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5670 u100 100),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2656,Z6428,Z2656,Z2656⟩⟩,⟨⟨(R u84 Z179 84),(R Z4663 u120 120),(R Z7589 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z952 84),Z5363,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1829 40),(R Z5765 u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2964 121),(R Z6738 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4838 u100 100),(R Z7783 u95 95),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5456,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2055 40),Z5958,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3373,Z6860,Z3373,Z3373⟩⟩,⟨⟨Z557,Z4981,Z557,Z557⟩,⟨Z1360,(R (R Z5557 u43 43) u107 107),Z1360,Z1360⟩,⟨(R u63 Z2404 63),Z6180,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3670,Z7046,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4379,(R Z7359 u28 28),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5280 u43 43) u107 107),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5693 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6502,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,(R Z4739 u100 100),(R Z7649 u28 28),Z288⟩,⟨(R u84 Z1010 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,(R (R Z5790 u43 43) u107 107),Z1919,Z1919⟩,⟨Z3071,(R Z6764 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z452,Z4860,Z452,Z452⟩,⟨Z1196,(R (R (R Z5477 u43 43) u107 107) u117 117),Z1196,Z1196⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5996 u95 95),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨(R Z598 u80 80),(R Z5018 u120 120),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1424,(R (R (R Z5589 u43 43) u100 100) u107 107),Z1424,Z1424⟩,⟨Z2486,Z6252,Z2486,Z2486⟩,⟨Z3931,(R Z7097 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4455 u117 117),(R (R Z7452 u28 28) u80 80),(R u1 Z39 1)⟩,⟨Z873,Z5305,Z873,Z873⟩,⟨Z1735,(R Z5714 u120 120),Z1735,Z1735⟩,⟨(R u63 Z2842 63),(R Z6566 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4777,Z7714,(R u71 Z321 71)⟩,⟨Z1054,(R (R Z5412 u117 117) u120 120),Z1054,Z1054⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z5809 u43 43) u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),Z6798,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z481,Z4883,Z481,Z481⟩,⟨(R u57 Z1244 57),Z5501,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2258,(R Z6044 u80 80),Z2258,Z2258⟩,⟨Z3491,(R (R Z6936 u28 28) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z644,Z5198,Z644,Z644⟩,⟨(R u84 Z1440 84),(R (R Z5620 u43 43) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2548 121),(R Z6324 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4011,Z7175,Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4595 u43 43) u107 107),(R Z7524 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z906 84),Z5338,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1787 u43 43),(R Z5740 u120 120),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6672,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4807,(R Z7751 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1103,Z5435,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5841,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R (R Z6839 u28 28) u95 95),Z3317,Z3317⟩⟩,⟨⟨(R Z518 u43 43),Z4944,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5529 u100 100) u120 120),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2306,(R Z6112 u80 80),Z2306,Z2306⟩,⟨Z3550,(R Z6993 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z683,(R Z5231 u117 117),Z683,Z683⟩,⟨Z1554,(R Z5648 u117 117),Z1554,Z1554⟩,⟨Z2631,Z6380,Z2631,Z2631⟩,⟨Z4083,Z7241,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4267 u100 100),(R Z7295 u80 80),(R u1 Z7 1)⟩,⟨(R (R Z754 u80 80) u95 95),Z5262,(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z5675 u43 43) u100 100) u107 107),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨Z2665,Z6448,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4683 u120 120),(R Z7594 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),Z5368,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z5770 u117 117),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6745,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4843 u100 100),Z7799,(R u1 Z405 1)⟩,⟨(R u7 Z1148 7),(R (R Z5464 u43 43) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z5968,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3380,Z6878,Z3380,Z3380⟩⟩,⟨⟨Z574,Z4986,Z574,Z574⟩,⟨Z1375,(R Z5563 u120 120),Z1375,Z1375⟩,⟨Z2431,(R Z6194 u28 28),Z2431,Z2431⟩,⟨Z3692,Z7056,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4396,Z7377,(R u65 Z27 65)⟩,⟨(R u1 Z828 1),Z5285,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R (R Z5698 u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6524,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z293,Z4745,(R Z7659 u95 95),Z293⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5388 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1923 u117 117),(R (R Z5794 u43 43) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z6780 u80 80),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,(R Z4865 u120 120),Z459,Z459⟩,⟨(R Z1205 u20 20),Z5482,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,Z6004,Z2171,Z2171⟩,⟨Z3443,Z6901,Z3443,Z3443⟩⟩,⟨⟨Z615,(R (R Z5027 u43 43) u107 107),Z615,Z615⟩,⟨(R u84 Z1428 84),(R (R Z5599 u43 43) u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6268,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨(R Z3963 u120 120),(R Z7130 u28 28),(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4479 u43 43) u100 100) u107 107),(R (R Z7458 u80 80) u95 95),(R u1 Z43 1)⟩,⟨(R Z887 u20 20),Z5314,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1755,(R (R Z5719 u43 43) u107 107),Z1755,Z1755⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6580 u95 95),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4789,(R (R Z7734 u28 28) u95 95),(R u71 Z326 71)⟩,⟨(R Z1073 u117 117),(R Z5419 u100 100),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R Z5820 u120 120),Z1977,Z1977⟩,⟨(R u63 Z3228 63),(R Z6808 u28 28),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z485,Z4889,Z485,Z485⟩,⟨(R u57 Z1254 57),Z5511,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2262,Z6052,Z2262,Z2262⟩,⟨Z3501,(R Z6949 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z650,Z5208,Z650,Z650⟩,⟨Z1459,Z5625,Z1459,Z1459⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6350,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4022,(R (R Z7192 u28 28) u80 80),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4604 u43 43) u107 107),(R Z7531 u95 95),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z5346,Z910,Z910⟩,⟨(R Z1791 u43 43),(R Z5748 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2952 121),Z6714,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4813,(R Z7763 u28 28),(R u7 Z342 7)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5848 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z6844 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z540,Z4950,Z540,Z540⟩,⟨Z1317,Z5536,Z1317,Z1317⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6124,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3632,(R Z6998 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5238 u43 43) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1560 63),(R Z5656 u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6398,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨(R Z4111 u120 120),(R Z7250 u28 28),(R Z4111 u120 120),(R Z4111 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R Z7300 u80 80),(R u1 Z15 1)⟩,⟨Z771,Z5270,Z771,Z771⟩,⟨(R u1 Z1663 1),(R Z5680 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6464,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4716 u117 117),(R Z7601 u95 95),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1888,(R Z5775 u117 117),Z1888,Z1888⟩,⟨(R u57 Z3022 57),Z6753,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4847 u100 100),Z7819,(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z5976,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨Z582,(R Z4994 u100 100),Z582,Z582⟩,⟨(R Z1389 u95 95),Z5575,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2451 u127 127),Z6208,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3756,Z7061,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4408 u117 117),(R (R Z7434 u28 28) u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R Z5289 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5703 u100 100) u117 117),Z1706,Z1706⟩,⟨Z2828,(R Z6538 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z298,Z4749,(R Z7693 u28 28),Z298⟩,⟨Z1023,(R Z5394 u120 120),Z1023,Z1023⟩,⟨Z1931,(R (R (R Z5799 u43 43) u107 107) u120 120),Z1931,Z1931⟩,⟨(R u116 Z3114 116),(R Z6785 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z470,(R (R Z4870 u43 43) u107 107),Z470,Z470⟩,⟨(R u84 Z1213 84),Z5486,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2187 u110 110),Z6016,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3449,Z6920,Z3449,Z3449⟩⟩,⟨⟨Z623,Z5037,Z623,Z623⟩,⟨Z1432,(R (R Z5608 u43 43) u107 107),Z1432,Z1432⟩,⟨(R u57 Z2515 57),(R Z6296 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3976,(R Z7137 u95 95),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4539 u117 117),(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z5320,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1759 u100 100),Z5725,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u40 Z2888 40),Z6614,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4796 u120 120),(R (R Z7740 u28 28) u95 95),(R u71 Z330 71)⟩,⟨Z1077,Z5425,Z1077,Z1077⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5826,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z6814,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z489,(R Z4899 u117 117),Z489,Z489⟩,⟨(R u121 Z1271 121),Z5516,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2287,(R Z6062 u28 28),Z2287,Z2287⟩,⟨Z3517,Z6967,Z3517,Z3517⟩⟩,⟨⟨Z654,Z5215,Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5634 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2598 116),Z6360,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4042,(R Z7205 u28 28),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4614 u43 43) u107 107),Z7539,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z5350,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5755 u43 43) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),(R Z6722 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4824,(R Z7770 u95 95),(R u71 Z363 71)⟩,⟨(R Z1126 u94 94),(R Z5446 u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u40 Z2038 40),(R (R Z5857 u117 117) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z3328,(R Z6849 u95 95),Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),Z4958,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1337 u94 94),(R (R Z5542 u43 43) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2336,Z6142,Z2336,Z2336⟩,⟨Z3644,(R Z7005 u95 95),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z710 7),(R Z5244 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1566 63),(R (R Z5660 u100 100) u120 120),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u116 Z2645 116),Z6408,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4203,(R Z7256 u28 28),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4320,Z7346,(R u65 Z19 65)⟩,⟨Z780,Z5275,Z780,Z780⟩,⟨(R u1 Z1674 1),(R Z5687 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2738,Z6492,Z2738,Z2738⟩⟩,⟨⟨Z268,Z4734,Z7614,Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5379 u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1897,(R (R Z5783 u117 117) u120 120),Z1897,Z1897⟩,⟨(R u121 Z3046 121),Z6758,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4854,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1177 u95 95),(R (R Z5473 u43 43) u107 107),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z5012 u43 43) u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1393 u95 95),(R Z5582 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u40 Z2459 40),(R Z6236 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3866,(R (R Z7073 u80 80) u95 95),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R Z4423 u100 100),(R (R Z7445 u28 28) u80 80),Z35⟩,⟨(R u65 Z854 65),(R Z5295 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5710,Z1724,Z1724⟩,⟨(R u63 Z2833 63),(R Z6554 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4772 u100 100),(R Z7698 u95 95),(R u7 Z317 7)⟩,⟨Z1046,Z5401,Z1046,Z1046⟩,⟨Z1957,(R (R (R Z5804 u43 43) u107 107) u120 120),Z1957,Z1957⟩,⟨Z3120,(R Z6790 u80 80),Z3120,Z3120⟩⟩,⟨⟨Z477,Z4877,Z477,Z477⟩,⟨(R Z1232 u120 120),Z5494,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩,⟨⟨Z631,(R Z5047 u117 117),Z631,Z631⟩,⟨Z1436,Z5615,Z1436,Z1436⟩,⟨(R u121 Z2535 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3996,Z7154,Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4563,(R Z7512 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),Z5325,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1763,(R Z5734 u117 117),Z1763,Z1763⟩,⟨(R u57 Z2941 57),Z6638,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R Z4801 u100 100),(R Z7745 u28 28),Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5429,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z5833 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3302 126),Z6831,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z493,Z4935,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5521 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6092,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3545,(R Z6982 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5220,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5643 u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z4068,Z7220,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4641,(R Z7568 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R Z5355 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,(R (R Z5759 u43 43) u107 107),Z1822,Z1822⟩,⟨(R u121 Z2960 121),Z6727,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4832,(R Z7776 u95 95),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),(R (R Z5451 u100 100) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2047 40),(R Z5866 u120 120),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3355,(R Z6855 u95 95),Z3355,Z3355⟩⟩,⟨⟨Z550,Z4968,Z550,Z550⟩,⟨Z1352,Z5549,Z1352,Z1352⟩,⟨(R Z2345 u110 110),Z6168,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3651,Z7018,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5249 u43 43) u100 100) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R Z5665 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2649 116),Z6418,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4239 u117 117),(R Z7264 u95 95),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4256,Z7279,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5672 u43 43) u100 100) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z6436,Z2657,Z2657⟩⟩,⟨⟨(R Z189 u100 100),Z4666,(R Z7590 u28 28),(R Z189 u100 100)⟩,⟨Z958,(R (R Z5364 u43 43) u107 107),Z958,Z958⟩,⟨(R u40 Z1831 40),Z5766,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6740,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4839 u100 100),(R Z7791 u95 95),(R u1 Z401 1)⟩,⟨(R u7 Z1143 7),Z5458,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨Z3375,Z6865,Z3375,Z3375⟩⟩,⟨⟨Z559,(R (R Z4982 u43 43) u107 107),Z559,Z559⟩,⟨Z1361,Z5559,Z1361,Z1361⟩,⟨(R u63 Z2409 63),Z6184,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3689,Z7047,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4387 u43 43) u107 107),(R Z7362 u95 95),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5694 u100 100) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2815 126),Z6506,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,Z4741,(R Z7651 u28 28),Z290⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5385 u43 43) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1920 u117 117),(R (R Z5791 u43 43) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z6769 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z453,Z4862,Z453,Z453⟩,⟨Z1197,(R (R (R Z5478 u43 43) u107 107) u120 120),Z1197,Z1197⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5998,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3428,Z6897,Z3428,Z3428⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R u84 Z1425 84),(R Z5592 u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6256 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R (R Z3939 u43 43) u107 107),(R Z7118 u28 28),(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4458 u120 120),(R (R Z7453 u80 80) u95 95),(R u1 Z40 1)⟩,⟨Z882,(R Z5308 u117 117),Z882,Z882⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨(R u63 Z2843 63),(R Z6568 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4781 u120 120),Z7729,(R u71 Z322 71)⟩,⟨Z1060,(R Z5413 u117 117),Z1060,Z1060⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R (R (R Z5811 u43 43) u107 107) u117 117) u120 120),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3201 126),Z6799,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z482,(R Z4885 u117 117),Z482,Z482⟩,⟨(R u57 Z1245 57),(R Z5504 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2259,Z6046,Z2259,Z2259⟩,⟨Z3495,(R (R Z6937 u80 80) u95 95),Z3495,Z3495⟩⟩,⟨⟨Z646,Z5203,Z646,Z646⟩,⟨Z1443,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1443,Z1443⟩,⟨(R Z2556 u117 117),(R Z6328 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4014 u43 43) u107 107),(R Z7179 u95 95),(R (R Z4014 u43 43) u107 107),(R (R Z4014 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4599 u43 43) u107 107),(R Z7527 u28 28),Z87⟩,⟨Z907,(R Z5340 u100 100),Z907,Z907⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨(R u121 Z2949 121),Z6700,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4808,(R Z7753 u28 28),(R u7 Z339 7)⟩,⟨Z1105,Z5437,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5843 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z6840 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z519 u43 43),Z4946,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5530 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3609,(R Z6994 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5232 u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1555,(R Z5650 u120 120),Z1555,Z1555⟩,⟨Z2632,Z6386,Z2632,Z2632⟩,⟨(R (R Z4088 u43 43) u107 107),Z7244,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4271,(R Z7296 u80 80),(R u1 Z12 1)⟩,⟨Z761,Z5266,Z761,Z761⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨(R u116 Z2694 116),Z6452,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4711 u117 117) u120 120),(R Z7596 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R Z5370 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1876,(R Z5771 u120 120),Z1876,Z1876⟩,⟨Z3018,(R Z6749 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4844 u100 100),Z7800,(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5465,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z5970 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨Z576,(R Z4987 u117 117),Z576,Z576⟩,⟨Z1381,Z5566,Z1381,Z1381⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6196 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3696,Z7057,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4402,(R (R Z7401 u28 28) u80 80),(R u65 Z28 65)⟩,⟨(R u1 Z830 1),Z5286,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),(R (R Z5699 u100 100) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2825,Z6530,Z2825,Z2825⟩⟩,⟨⟨Z294,Z4746,(R (R Z7688 u28 28) u95 95),Z294⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5390,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1924,(R (R Z5796 u43 43) u107 107),Z1924,Z1924⟩,⟨Z3103,(R Z6782 u80 80),Z3103,Z3103⟩⟩,⟨⟨Z461,Z4866,Z461,Z461⟩,⟨Z1206,Z5483,Z1206,Z1206⟩,⟨Z2177,Z6006,Z2177,Z2177⟩,⟨Z3445,(R Z6907 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z618,Z5029,Z618,Z618⟩,⟨(R u84 Z1429 84),Z5601,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6272,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3967,(R Z7133 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4480 u43 43) u100 100) u107 107),(R Z7461 u80 80),(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z5317,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1756,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1756,Z1756⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6592 u95 95),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4790 u43 43) u107 107),(R (R Z7735 u28 28) u95 95),(R u71 Z327 71)⟩,⟨(R Z1074 u117 117),Z5421,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5821,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u63 Z3229 63),Z6810,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z486,(R Z4890 u117 117),Z486,Z486⟩,⟨(R u121 Z1265 121),(R (R Z5512 u43 43) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2280,Z6056,Z2280,Z2280⟩,⟨Z3503,Z6955,Z3503,Z3503⟩⟩,⟨⟨Z651,Z5209,Z651,Z651⟩,⟨Z1461,(R Z5629 u120 120),Z1461,Z1461⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6352,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4024,(R (R Z7193 u80 80) u95 95),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4608 u43 43) u107 107) u117 117),(R Z7532 u95 95),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,Z5347,Z915,Z915⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5750 u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2953 121),Z6715,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4814 u100 100),(R Z7765 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1118,(R Z5443 u100 100),Z1118,Z1118⟩,⟨(R Z2024 u104 104),(R Z5850 u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3323,(R Z6845 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z541 u107 107),Z4952,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1322,Z5537,Z1322,Z1322⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6126,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3633,(R Z7000 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),Z5239,(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1562 63),(R Z5657 u100 100),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2640 116),Z6400,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4116,(R Z7251 u28 28),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u117 117),(R Z7303 u80 80),(R u1 Z16 1)⟩,⟨Z774,Z5271,Z774,Z774⟩,⟨(R u1 Z1666 1),(R Z5681 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6468,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4722 u120 120),Z7605,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5376,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1893,(R Z5776 u120 120),Z1893,Z1893⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6754 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4849,Z7820,(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5469 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨Z587,(R Z4995 u100 100),Z587,Z587⟩,⟨(R Z1390 u95 95),(R Z5577 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6212,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3757,Z7064,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4411 u120 120),(R Z7437 u80 80),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5705 u100 100) u120 120),Z1712,Z1712⟩,⟨Z2829,(R Z6542 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z309 7),Z4768,(R Z7694 u28 28),(R u7 Z309 7)⟩,⟨Z1025,Z5395,Z1025,Z1025⟩,⟨(R u40 Z1937 40),(R (R Z5800 u43 43) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 Z3115 116),(R Z6786 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z472,(R (R Z4871 u43 43) u107 107),Z472,Z472⟩,⟨(R u84 Z1219 84),Z5488,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2188 u110 110),Z6020,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3469,(R Z6922 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z625,(R Z5038 u117 117),Z625,Z625⟩,⟨Z1433,Z5610,Z1433,Z1433⟩,⟨(R u57 Z2518 57),(R Z6300 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3983,(R Z7141 u95 95),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4543 u120 120),Z7494,(R u65 Z64 65)⟩,⟨Z897,Z5321,Z897,Z897⟩,⟨(R Z1760 u100 100),(R Z5728 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z6620,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),Z4797,(R Z7741 u28 28),(R u71 Z331 71)⟩,⟨Z1079,Z5426,Z1079,Z1079⟩,⟨(R u7 Z1990 7),(R Z5828 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6820 u95 95),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z490,(R Z4901 u120 120),Z490,Z490⟩,⟨(R u121 Z1274 121),(R Z5517 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6068 u95 95),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3519,(R Z6972 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z657,Z5216,Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5639 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2599 116),(R Z6362 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4055,Z7208,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4615 u43 43) u107 107),Z7542,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),(R Z5352 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1817 u107 107),(R (R Z5756 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z6723,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4828,(R Z7772 u95 95),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),(R Z5447 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u40 Z2041 40),(R Z5858 u117 117),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3351,(R Z6850 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z546,(R Z4962 u117 117),Z546,Z546⟩,⟨(R Z1339 u94 94),Z5544,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2339,Z6144,Z2339,Z2339⟩,⟨Z3645,(R Z7006 u95 95),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z713 7),Z5245,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1569 63),(R Z5661 u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u116 Z2646 116),(R Z6410 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨(R (R Z4218 u43 43) u107 107),(R Z7258 u95 95),(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4336 u43 43) u107 107),(R (R Z7353 u28 28) u95 95),(R u65 Z20 65)⟩,⟨Z782,(R (R Z5277 u43 43) u107 107),Z782,Z782⟩,⟨(R u1 Z1677 1),(R (R Z5689 u100 100) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6494 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z4736,(R Z7633 u28 28),Z269⟩,⟨(R u84 Z1007 84),Z5380,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1899,(R Z5784 u117 117),Z1899,Z1899⟩,⟨(R u121 Z3048 121),Z6760,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4856 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R (R Z5474 u43 43) u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5988,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3415,(R Z6892 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R Z594 u80 80),Z5013,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1421,(R Z5584 u120 120),Z1421,Z1421⟩,⟨(R u40 Z2463 40),Z6240,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3868,(R Z7075 u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4435 u43 43) u107 107),(R (R Z7446 u28 28) u80 80),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z5296,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1726,Z5711,Z1726,Z1726⟩,⟨(R u63 Z2836 63),(R Z6556 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z318 71),Z4774,(R Z7701 u95 95),(R u71 Z318 71)⟩,⟨Z1047,Z5403,Z1047,Z1047⟩,⟨Z1960,(R (R Z5805 u43 43) u107 107),Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6794,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z478,Z4878,Z478,Z478⟩,⟨Z1235,(R Z5495 u117 117),Z1235,Z1235⟩,⟨Z2255,Z6032,Z2255,Z2255⟩,⟨Z3475,Z6929,Z3475,Z3475⟩⟩,⟨⟨Z632,(R Z5052 u117 117),Z632,Z632⟩,⟨(R u84 Z1437 84),(R (R Z5617 u43 43) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2541 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3998,Z7155,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4590 u43 43) u107 107),Z7518,(R u65 Z68 65)⟩,⟨(R u84 Z903 84),Z5327,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1764 u100 100),Z5736,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2945 57),Z6644,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4803,(R Z7747 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5431 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z5835 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3303 126),Z6832,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,Z4937,Z499,Z499⟩,⟨(R u121 Z1280 121),(R (R (R Z5523 u43 43) u100 100) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6100,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3546,Z6985,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5222,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5644 u120 120),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2626,Z6372,Z2626,Z2626⟩,⟨Z4071,Z7223,Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z163,(R Z4659 u117 117),(R Z7578 u28 28),Z163⟩,⟨(R u84 Z947 84),(R (R Z5359 u100 100) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 Z1823 40),Z5761,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2961 121),Z6731,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4834 u117 117),(R Z7778 u95 95),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),(R Z5452 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2052 40),(R (R Z5869 u117 117) u120 120),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3357,Z6856,Z3357,Z3357⟩⟩,⟨⟨Z551,Z4971,Z551,Z551⟩,⟨Z1353,(R (R Z5551 u43 43) u107 107),Z1353,Z1353⟩,⟨(R Z2346 u110 110),Z6172,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3661,Z7033,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z720 7),(R Z5250 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5667 u100 100),Z1614,Z1614⟩,⟨Z2651,Z6420,Z2651,Z2651⟩,⟨(R Z4240 u117 117),Z7265,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4260,(R Z7293 u80 80),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R (R Z5259 u43 43) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z5673 u43 43) u100 100) u107 107),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨Z2658,Z6440,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4668,(R Z7591 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z5366,Z969,Z969⟩,⟨Z1833,Z5768,Z1833,Z1833⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6741,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4840 u43 43) u100 100) u107 107),(R Z7793 u95 95),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R Z5461 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5962,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3376,Z6866,Z3376,Z3376⟩⟩,⟨⟨Z561,Z4983,Z561,Z561⟩,⟨(R (R Z1363 u28 28) u155 155),Z5561,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R Z2423 u43 43),Z6188,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3690,Z7049,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4388 u43 43) u107 107),(R Z7367 u95 95),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5282 u43 43) u107 107) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R (R Z5695 u100 100) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2816 126),Z6508,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R (R Z4742 u43 43) u107 107),(R Z7652 u95 95),Z291⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1921 u117 117),(R (R (R Z5792 u43 43) u107 107) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z6772,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z456,Z4863,Z456,Z456⟩,⟨Z1202,(R (R Z5479 u43 43) u107 107),Z1202,Z1202⟩,⟨Z2164,Z6000,Z2164,Z2164⟩,⟨Z3430,Z6898,Z3430,Z3430⟩⟩,⟨⟨Z606,(R (R Z5021 u43 43) u107 107),Z606,Z606⟩,⟨Z1426,(R Z5596 u100 100),Z1426,Z1426⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6260 u95 95),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3947,(R (R Z7128 u28 28) u95 95),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4459 u120 120),(R (R Z7454 u80 80) u95 95),(R u1 Z41 1)⟩,⟨Z884,(R Z5310 u120 120),Z884,Z884⟩,⟨Z1744,(R (R Z5717 u43 43) u107 107),Z1744,Z1744⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6572 u95 95),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4782,Z7731,(R u71 Z324 71)⟩,⟨Z1070,(R Z5415 u120 120),Z1070,Z1070⟩,⟨(R Z1975 u110 110),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3204 126),Z6800,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z483,(R Z4886 u120 120),Z483,Z483⟩,⟨(R u57 Z1248 57),(R Z5506 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2260,Z6048,Z2260,Z2260⟩,⟨Z3498,(R Z6939 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z647,(R Z5205 u120 120),Z647,Z647⟩,⟨Z1447,(R (R (R Z5622 u43 43) u107 107) u120 120),Z1447,Z1447⟩,⟨Z2560,(R Z6340 u80 80),Z2560,Z2560⟩,⟨Z4019,Z7181,Z4019,Z4019⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4600 u43 43) u107 107),(R Z7528 u28 28),Z88⟩,⟨Z908,(R (R Z5343 u43 43) u107 107),Z908,Z908⟩,⟨(R Z1789 u43 43),(R Z5743 u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2950 121),Z6708,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4810 u120 120),(R Z7755 u28 28),(R u7 Z340 7)⟩,⟨Z1108,Z5438,Z1108,Z1108⟩,⟨(R u71 Z2021 71),(R Z5844 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z6841 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z522,Z4947,Z522,Z522⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5532,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2313,Z6116,Z2313,Z2313⟩,⟨Z3610,(R Z6995 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5233,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1557 63),(R Z5653 u100 100),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2633,Z6390,Z2633,Z2633⟩,⟨Z4092,(R (R Z7248 u28 28) u95 95),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4274,(R (R Z7297 u28 28) u80 80),(R u1 Z13 1)⟩,⟨Z768,(R (R Z5268 u43 43) u107 107),Z768,Z768⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R (R Z5677 u43 43) u100 100) u107 107) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6456 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4714 u117 117),(R Z7597 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5371,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6750,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4845 u100 100) u117 117),Z7804,(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5466,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),(R Z5972 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨Z580,Z4989,Z580,Z580⟩,⟨Z1387,(R Z5569 u120 120),Z1387,Z1387⟩,⟨(R Z2449 u107 107),(R Z6200 u95 95),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3753,(R Z7058 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4405 u117 117),(R (R Z7413 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z5287,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5700 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z6532,Z2826,Z2826⟩⟩,⟨⟨Z295,(R Z4747 u117 117),(R Z7689 u28 28),Z295⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5391,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u40 Z1925 40),(R (R Z5797 u43 43) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u116 Z3105 116),(R (R Z6783 u28 28) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z462,(R (R Z4868 u43 43) u107 107),Z462,Z462⟩,⟨(R Z1207 u20 20),(R Z5484 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2183 u110 110),Z6008,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3446,Z6910,Z3446,Z3446⟩⟩,⟨⟨Z620,(R Z5033 u120 120),Z620,Z620⟩,⟨Z1430,(R Z5605 u120 120),Z1430,Z1430⟩,⟨(R u57 Z2509 57),Z6284,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3974,(R Z7134 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4487 u100 100),(R Z7470 u80 80),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),(R (R Z5318 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,(R (R (R Z5722 u43 43) u107 107) u120 120),Z1757,Z1757⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6600 u95 95),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4793,(R (R Z7737 u28 28) u95 95),(R u71 Z328 71)⟩,⟨(R Z1075 u117 117),(R (R Z5422 u43 43) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5823,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u63 Z3230 63),Z6811,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z487,(R Z4891 u120 120),Z487,Z487⟩,⟨(R u121 Z1268 121),Z5513,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2281,Z6058,Z2281,Z2281⟩,⟨Z3505,(R Z6961 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R Z5213 u43 43) u107 107),Z652,Z652⟩,⟨Z1464,Z5630,Z1464,Z1464⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6356,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4036 u117 117),(R Z7195 u80 80),(R Z4036 u117 117),(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4610 u43 43) u107 107) u120 120),(R Z7535 u95 95),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z5348 u117 117),Z917,Z917⟩,⟨(R Z1814 u100 100),(R (R Z5753 u43 43) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2954 121),(R Z6716 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4817 u43 43) u107 107),(R Z7767 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1123 u94 94),(R Z5444 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u40 Z2035 40),(R Z5853 u117 117),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3325,(R Z6847 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z543 u107 107),Z4953,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1328,(R Z5538 u117 117),Z1328,Z1328⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6128,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z7001 u95 95),Z3635,Z3635⟩⟩,⟨⟨Z705,Z5241,Z705,Z705⟩,⟨(R u63 Z1563 63),(R Z5658 u100 100),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2642 116),Z6404,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z4191,(R Z7253 u28 28),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4303 u120 120),(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨Z777,(R Z5273 u117 117),Z777,Z777⟩,⟨(R u1 Z1668 1),(R (R Z5684 u100 100) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2731,Z6472,Z2731,Z2731⟩⟩,⟨⟨Z247,(R Z4723 u120 120),Z7608,Z247⟩,⟨(R u84 Z1004 84),Z5377,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,(R Z5779 u117 117),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6756,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4852,Z7822,(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z5470 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2131 u107 107),Z5980,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨Z588,(R Z5000 u100 100),Z588,Z588⟩,⟨Z1391,(R Z5578 u120 120),Z1391,Z1391⟩,⟨(R (R Z2453 u107 107) u127 127),Z6224,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3823,(R Z7070 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4413,(R Z7440 u80 80),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z5292,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R (R Z5708 u43 43) u107 107),Z1718,Z1718⟩,⟨(R u63 Z2830 63),(R Z6544 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4769,(R Z7696 u28 28),(R u7 Z314 7)⟩,⟨Z1032,(R Z5399 u117 117),Z1032,Z1032⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5802 u43 43) u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3116,(R Z6787 u80 80),Z3116,Z3116⟩⟩,⟨⟨Z473,(R (R (R Z4873 u43 43) u107 107) u120 120),Z473,Z473⟩,⟨(R u84 Z1220 84),(R Z5491 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,Z6026,Z2242,Z2242⟩,⟨Z3470,(R Z6923 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z628,Z5040,Z628,Z628⟩,⟨(R u84 Z1434 84),Z5611,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2524 57),(R Z6304 u80 80),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3986,(R Z7142 u95 95),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4548,(R Z7502 u28 28),(R u65 Z65 65)⟩,⟨Z899,(R Z5323 u117 117),Z899,Z899⟩,⟨(R Z1761 u100 100),Z5730,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2939 57),Z6628,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4799,(R Z7742 u28 28),(R u71 Z332 71)⟩,⟨Z1082,(R Z5427 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1992 7),(R Z5829 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z6821,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z4921,Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5518 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2290 u100 100) u107 107),Z6076,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3521,(R Z6973 u95 95),Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z5218 u117 117),Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5640 u120 120),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2602 116),(R Z6364 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4058,Z7211,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4616 u43 43) u107 107),Z7548,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),(R Z5353 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1819 40),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2958 121),Z6724,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4829 u43 43) u107 107),(R Z7773 u95 95),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1128 u94 94),(R Z5448 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u40 Z2042 40),(R Z5860 u120 120),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3352,(R Z6852 u95 95),Z3352,Z3352⟩⟩,⟨⟨Z547,Z4964,Z547,Z547⟩,⟨(R Z1340 u94 94),Z5545,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2342 u110 110),Z6148,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3647,(R Z7008 u95 95),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z714 7),(R Z5247 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1572 63),(R (R (R Z5663 u43 43) u100 100) u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u116 Z2647 116),(R Z6412 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7259 u95 95),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R Z7355 u28 28),(R u65 Z21 65)⟩,⟨Z783,(R (R Z5278 u43 43) u107 107),Z783,Z783⟩,⟨(R u1 Z1678 1),(R (R Z5690 u100 100) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6496 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,Z4737,Z7639,Z270⟩,⟨(R u84 Z1008 84),(R (R Z5382 u43 43) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,(R Z5786 u120 120),Z1902,Z1902⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z440,Z4857,Z440,Z440⟩,⟨Z1184,(R (R Z5475 u43 43) u107 107),Z1184,Z1184⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5990 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨(R Z595 u80 80),Z5015,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u84 Z1422 84),(R Z5587 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u40 Z2472 40),Z6244,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3923,(R Z7078 u80 80),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4447,(R (R Z7449 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z859,(R Z5300 u120 120),Z859,Z859⟩,⟨Z1729,Z5712,Z1729,Z1729⟩,⟨Z2837,(R Z6558 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4775 u43 43) u107 107),Z7705,(R u71 Z319 71)⟩,⟨Z1049,(R Z5405 u120 120),Z1049,Z1049⟩,⟨Z1969,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z479,(R Z4880 u120 120),Z479,Z479⟩,⟨(R u57 Z1239 57),(R Z5496 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2256,Z6036,Z2256,Z2256⟩,⟨Z3488,Z6931,Z3488,Z3488⟩⟩,⟨⟨Z635,(R Z5054 u120 120),Z635,Z635⟩,⟨(R u84 Z1438 84),(R (R Z5618 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2542 121),(R (R Z6316 u80 80) u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4006,Z7159,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4591 u43 43) u107 107),(R (R Z7522 u28 28) u95 95),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),Z5332,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1765,Z5738,Z1765,Z1765⟩,⟨(R u57 Z2946 57),Z6652,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4804 u43 43) u107 107),(R Z7748 u28 28),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5433,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),Z5838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3306 126),Z6833,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z514,Z4939,Z514,Z514⟩,⟨Z1282,(R Z5524 u100 100),Z1282,Z1282⟩,⟨(R Z2294 u100 100),Z6104,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3547,Z6988,Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5225,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5645,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2629,Z6374,Z2629,Z2629⟩,⟨Z4079,(R Z7229 u95 95),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4661 u120 120),Z7581,(R Z164 u20 20)⟩,⟨(R u84 Z948 84),(R (R Z5360 u100 100) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1825 40),Z5763,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2962 121),Z6732,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4835 u120 120),(R Z7779 u95 95),(R u1 Z395 1)⟩,⟨(R u7 Z1137 7),Z5454,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2053 40),Z5954,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3359,Z6857,Z3359,Z3359⟩⟩,⟨⟨Z553,Z4977,Z553,Z553⟩,⟨Z1358,(R (R Z5552 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2347,(R Z6176 u80 80),Z2347,Z2347⟩,⟨Z3663,(R Z7038 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z722 7),(R Z5251 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5668 u100 100) u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z6422,Z2652,Z2652⟩,⟨(R Z4243 u120 120),Z7272,(R Z4243 u120 120),(R Z4243 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4263,(R Z7294 u80 80),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),Z5260,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R (R Z5674 u43 43) u100 100) u107 107),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2659,Z6446,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4679 u117 117),(R Z7593 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),Z5367,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1836 40),Z5769,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6744,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4842 u100 100),(R Z7795 u95 95),(R u1 Z404 1)⟩,⟨(R u7 Z1146 7),Z5462,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5964,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3378,Z6868,Z3378,Z3378⟩⟩,⟨⟨Z564,Z4985,Z564,Z564⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5562 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2429,Z6192,Z2429,Z2429⟩,⟨Z3691,Z7054,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4392,Z7370,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R (R Z5283 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5696 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2818 126),Z6512,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4743,(R Z7656 u95 95),Z292⟩,⟨(R u84 Z1013 84),(R (R (R Z5387 u43 43) u107 107) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5793 u43 43) u107 107) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6779 u80 80),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z457,(R Z4864 u117 117),Z457,Z457⟩,⟨(R Z1203 u20 20),Z5481,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2166,Z6002,Z2166,Z2166⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨Z609,(R (R Z5022 u43 43) u107 107),Z609,Z609⟩,⟨Z1427,Z5598,Z1427,Z1427⟩,⟨(R (R Z2503 u80 80) u110 110),Z6264,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3955,(R Z7129 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R Z7457 u80 80) u95 95),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),Z5313,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,(R (R Z5718 u43 43) u107 107),Z1746,Z1746⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6576 u95 95),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4784,(R (R Z7733 u28 28) u95 95),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),Z5418,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R (R Z5814 u43 43) u107 107) u120 120),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6802,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z484,Z4887,Z484,Z484⟩,⟨(R u57 Z1253 57),(R Z5509 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2261,Z6050,Z2261,Z2261⟩,⟨Z3500,(R Z6942 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z649,Z5206,Z649,Z649⟩,⟨Z1458,(R (R Z5623 u43 43) u107 107),Z1458,Z1458⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6348 u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4020,(R Z7189 u80 80),Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4603 u43 43) u107 107),(R Z7530 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5344,Z909,Z909⟩,⟨(R Z1790 u43 43),(R Z5744 u120 120),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2951 121),Z6713,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4811,(R Z7756 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1112,(R Z5439 u117 117),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R (R Z5847 u117 117) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,(R Z6842 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z525,(R Z4949 u120 120),Z525,Z525⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5534,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6120,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3613,(R Z6997 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5237,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1558,(R (R (R Z5654 u43 43) u100 100) u107 107),Z1558,Z1558⟩,⟨(R (R Z2634 u52 52) u179 179),Z6392,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨(R Z4107 u117 117),(R Z7249 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4275,(R (R Z7298 u80 80) u95 95),(R u1 Z14 1)⟩,⟨Z770,Z5269,Z770,Z770⟩,⟨Z1659,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6460 u95 95),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4715 u117 117),(R Z7598 u95 95),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5373 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,Z5774,Z1885,Z1885⟩,⟨(R u57 Z3020 57),Z6751,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4846 u100 100) u120 120),Z7814,(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5467,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R Z6886 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z581,(R Z4992 u100 100),Z581,Z581⟩,⟨(R Z1388 u95 95),(R Z5574 u120 120),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6204,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3754,(R Z7059 u95 95),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4407 u117 117),(R Z7416 u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z5288 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2827 63),(R (R Z6536 u28 28) u95 95),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z296,(R Z4748 u120 120),(R Z7690 u28 28),Z296⟩,⟨(R u84 Z1017 84),Z5392,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1928 40),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z3106 116),(R (R Z6784 u80 80) u95 95),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z469,(R (R Z4869 u43 43) u107 107),Z469,Z469⟩,⟨(R u84 Z1209 84),(R Z5485 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2185 u110 110),Z6014,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3447,(R Z6917 u80 80),Z3447,Z3447⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨(R u84 Z1431 84),Z5606,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z6292,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3975,(R Z7136 u28 28),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4519 u43 43) u107 107),(R Z7471 u80 80),(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z5319,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,(R (R Z5723 u43 43) u107 107),Z1758,Z1758⟩,⟨(R (R Z2877 u117 117) u127 127),Z6604,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4794,(R (R Z7738 u28 28) u95 95),(R u71 Z329 71)⟩,⟨Z1076,Z5423,Z1076,Z1076⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5824 u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u63 Z3231 63),Z6812,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z488,Z4892,Z488,Z488⟩,⟨(R u121 Z1270 121),Z5515,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2284,Z6060,Z2284,Z2284⟩,⟨Z3506,Z6964,Z3506,Z3506⟩⟩,⟨⟨Z653,Z5214,Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5632,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2589 116),Z6358,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨(R Z4038 u120 120),(R Z7198 u80 80),(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4611 u43 43) u107 107) u120 120),(R Z7538 u95 95),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R Z5349 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5754 u43 43) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),(R Z6721 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4821,(R Z7769 u95 95),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5445 u43 43) u100 100) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u40 Z2036 40),(R Z5854 u120 120),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3326,(R Z6848 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R Z544 u107 107),Z4956,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1336 u94 94),Z5540,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2334,(R Z6136 u95 95),Z2334,Z2334⟩,⟨Z3642,(R Z7003 u95 95),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z707 7),(R Z5243 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1564,(R (R Z5659 u100 100) u117 117),Z1564,Z1564⟩,⟨(R u116 Z2644 116),Z6406,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z4195,(R Z7254 u28 28),Z4195,Z4195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4316,Z7325,(R u1 Z18 1)⟩,⟨Z779,(R Z5274 u120 120),Z779,Z779⟩,⟨(R u1 Z1672 1),(R Z5685 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6484,Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4724 u120 120),Z7612,Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5378 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1895,(R Z5780 u120 120),Z1895,Z1895⟩,⟨(R u57 Z3033 57),Z6757,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4853,Z7827,(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5471,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5984,Z2136,Z2136⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨Z592,Z5010,Z592,Z592⟩,⟨(R Z1392 u95 95),(R (R Z5581 u117 117) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨Z3854,(R (R Z7072 u28 28) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R (R (R Z7444 u28 28) u80 80) u95 95),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z5294 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,Z5709,Z1723,Z1723⟩,⟨Z2832,(R Z6548 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),Z4770,(R Z7697 u95 95),(R u7 Z315 7)⟩,⟨Z1044,(R Z5400 u120 120),Z1044,Z1044⟩,⟨Z1956,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1956,Z1956⟩,⟨(R u116 Z3117 116),(R Z6789 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z476,(R (R Z4874 u43 43) u107 107),Z476,Z476⟩,⟨(R u84 Z1225 84),Z5492,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2253,Z6028,Z2253,Z2253⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩,⟨⟨Z629,Z5045,Z629,Z629⟩,⟨(R u84 Z1435 84),(R Z5613 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2525 57),(R Z6308 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3992,Z7145,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4561,Z7508,(R u65 Z66 65)⟩,⟨(R u84 Z901 84),(R Z5324 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1762 u100 100),Z5733,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2940 57),Z6632,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4800,(R Z7744 u28 28),(R u71 Z333 71)⟩,⟨Z1088,(R Z5428 u120 120),Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R (R Z5832 u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z6829 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z492,Z4927,Z492,Z492⟩,⟨(R u121 Z1277 121),Z5519,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u107 107),Z6080,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3524,Z6978,Z3524,Z3524⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5219 u120 120),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1490,Z5641,Z1490,Z1490⟩,⟨Z2611,(R Z6368 u95 95),Z2611,Z2611⟩,⟨Z4059,(R Z7217 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z141,(R Z4640 u120 120),Z7549,Z141⟩,⟨Z943,(R (R (R Z5354 u43 43) u100 100) u107 107),Z943,Z943⟩,⟨Z1820,(R (R (R Z5758 u43 43) u107 107) u120 120),Z1820,Z1820⟩,⟨(R u121 Z2959 121),Z6725,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,Z4830,(R Z7775 u95 95),Z387⟩,⟨Z1129,(R (R Z5450 u100 100) u117 117),Z1129,Z1129⟩,⟨(R u40 Z2044 40),(R Z5864 u117 117),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z3353,(R Z6853 u95 95),Z3353,Z3353⟩⟩,⟨⟨Z548,Z4966,Z548,Z548⟩,⟨Z1341,(R Z5548 u120 120),Z1341,Z1341⟩,⟨(R Z2344 u110 110),Z6160,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3649,Z7012,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z716 7),(R Z5248 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z5664 u100 100),Z1574,Z1574⟩,⟨(R u116 Z2648 116),(R Z6416 u95 95),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z4227,(R Z7261 u95 95),Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4371,(R Z7358 u28 28),(R u65 Z22 65)⟩,⟨Z784,(R (R Z5279 u43 43) u107 107),Z784,Z784⟩,⟨(R u65 Z1689 65),(R Z5691 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6500 u95 95),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,Z4738,(R Z7648 u28 28),Z287⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5383 u43 43) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1908,(R (R Z5789 u43 43) u107 107),Z1908,Z1908⟩,⟨(R (R Z3069 u107 107) u127 127),Z6763,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4859 u43 43) u107 107),Z446,Z446⟩,⟨Z1191,(R (R Z5476 u43 43) u107 107),Z1191,Z1191⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z5992 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨(R Z597 u80 80),Z5016,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1423,(R Z5588 u100 100),Z1423,Z1423⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6248,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z3927 u100 100),(R Z7085 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4453 u117 117),(R (R Z7450 u28 28) u80 80),(R u1 Z38 1)⟩,⟨Z864,Z5301,Z864,Z864⟩,⟨Z1734,(R Z5713 u117 117),Z1734,Z1734⟩,⟨(R u63 Z2839 63),(R Z6560 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4776,Z7708,(R u71 Z320 71)⟩,⟨Z1051,(R Z5409 u120 120),Z1051,Z1051⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5808 u43 43) u107 107) u120 120),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3195 126),(R Z6797 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z480,Z4881,Z480,Z480⟩,⟨(R u57 Z1242 57),Z5497,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2257,Z6040,Z2257,Z2257⟩,⟨Z3489,(R Z6934 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z641,Z5193,Z641,Z641⟩,⟨Z1439,(R (R Z5619 u43 43) u107 107),Z1439,Z1439⟩,⟨(R u121 Z2547 121),(R Z6320 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4010,(R Z7173 u80 80),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4594 u43 43) u107 107),(R Z7523 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),Z5334,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,(R Z5739 u117 117),Z1771,Z1771⟩,⟨(R u57 Z2947 57),Z6664,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4805,(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5434 u43 43) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z5839 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6835,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z515 u43 43),Z4942,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1288,(R Z5525 u100 100),Z1288,Z1288⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨Z3548,(R (R Z6992 u28 28) u95 95),Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5227,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),(R (R Z5647 u117 117) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2630,Z6376,Z2630,Z2630⟩,⟨Z4082,(R Z7238 u28 28),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4662 u120 120),(R (R Z7588 u28 28) u95 95),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),(R Z5361 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1827,(R Z5764 u117 117),Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z6733 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4836,(R Z7781 u95 95),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),(R (R Z5455 u43 43) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2054 40),Z5956,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z3372,Z6859,Z3372,Z3372⟩⟩,⟨⟨Z555,(R Z4979 u100 100),Z555,Z555⟩,⟨Z1359,(R (R Z5553 u43 43) u107 107),Z1359,Z1359⟩,⟨Z2401,Z6178,Z2401,Z2401⟩,⟨Z3665,(R Z7043 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5254 u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5669 u100 100) u120 120),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z6424,Z2655,Z2655⟩,⟨Z4246,Z7274,Z4246,Z4246⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37731 ok37731)
