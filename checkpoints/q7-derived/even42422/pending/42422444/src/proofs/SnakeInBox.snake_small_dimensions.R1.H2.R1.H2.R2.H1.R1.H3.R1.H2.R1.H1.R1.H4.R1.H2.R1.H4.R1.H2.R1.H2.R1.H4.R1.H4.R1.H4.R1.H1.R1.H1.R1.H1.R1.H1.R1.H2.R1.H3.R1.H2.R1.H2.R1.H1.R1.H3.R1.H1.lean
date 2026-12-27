import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s23873 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035940071326973980) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 105560230510656) (lf 12819226795) (lf 12819226795)) (node (lf 12986944728738600517664) (lf 999913476552638486) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424613)) (node (node (lf 1433739) (lf 1117002666804314152) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629418) (lf 999876090942701580) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1957999) (lf 891813892295540772) (lf 1957999) (lf 1957999)) (lf 126450682527755)) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 7305649318299359805448) (lf 5033746499) (lf 5033746499)) (node (lf 17181802684) (lf 936857585955946544) (lf 17181802684) (lf 17181802684)) (lf 1008906381149601846)) (node (node (lf 88859811120682653817520134) (lf 7527172402059630149686) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 1044925282898968588) (lf 6375989319) (lf 6375989319)) (lf 3309867) (lf 1117018061242564708))) (node (node (node (lf 2483134469) (lf 94561490010152) (lf 2483134469) (lf 2483134469)) (node (lf 105564995961004) (lf 109958277021768) (lf 105564995961004) (lf 105564995961004)) (node (lf 7181492323) (lf 114361558581274) (lf 7181492323) (lf 7181492323)) (lf 3441009)) (node (node (lf 9731940489) (lf 126450951569448) (lf 9731940489) (lf 9731940489)) (node (lf 12953559213) (lf 13959602264) (lf 12953559213) (lf 12953559213)) (node (lf 24696963120) (lf 1071984265669754916) (lf 24696963120) (lf 24696963120)) (lf 112155286634507)) (node (node (lf 53330676293649) (lf 1008908577555300404) (lf 53330676293649) (lf 53330676293649)) (node (lf 125358017413314) (lf 7305676339897124077576) (lf 125358017413314) (lf 125358017413314)) (node (lf 3547567) (lf 108863999901766) (lf 3547567) (lf 3547567)) (lf 900825487650652224)) (node (node (lf 1400875) (lf 8486511180285328752694) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 127552744783884) (lf 123709085524113) (lf 123709085524113)) (lf 3408183) (lf 136347495235612))) (node (node (node (lf 9740205152083120300038) (lf 5771788328) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 169332575739954) (lf 1008918473831350348) (lf 169332575739954) (lf 169332575739954)) (node (lf 61029808136231) (lf 936839992695898144) (lf 61029808136231) (lf 61029808136231)) (lf 3391869)) (node (node (lf 10256632915856606773254) (lf 8412535047308448284716) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911309471) (lf 5682272789415183171592) (lf 105015911309471) (lf 105015911309471)) (node (lf 2023543) (lf 855775194571587622) (lf 2023543) (lf 2023543)) (lf 94567060389932)) (node (node (lf 11208532131) (lf 1117002666804314164) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 999900281473581064) (lf 48933166964745) (lf 48933166964745)) (node (lf 3244303) (lf 891817185730150462) (lf 3244303) (lf 3244303)) (lf 1008916276754251848)) (node (node (lf 1351106279510458380) (lf 900822187169611834) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53332287348809) (lf 7305649325995941199894) (lf 53332287348809) (lf 53332287348809)) (lf 3506497) (lf 136347495333916))) (node (node (node (lf 80999653353768227677749252) (lf 864793387331960872) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802505322663) (lf 1117019159478976598) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904835899593) (lf 828753601907441700) (lf 136904835899593) (lf 136904835899593)) (lf 9060401163)) (node (node (lf 102265185853578) (lf 900814489246040108) (lf 102265185853578) (lf 102265185853578)) (node (lf 106115691323553) (lf 7305604282303086018568) (lf 106115691323553) (lf 106115691323553)) (node (lf 1693419988264583256) (lf 7305703380186586021930) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125353386082356)) (node (node (lf 55528894308389) (lf 125351439925300) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758980291) (lf 127557308579848) (lf 13758980291) (lf 13758980291)) (node (lf 3522845) (lf 1071984267951456326) (lf 3522845) (lf 3522845)) (lf 126452897726550)) (node (node (lf 8707709976289488437388) (lf 9150620990736868098106) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321693) (lf 891813891356016662) (lf 6510321693) (lf 6510321693)) (lf 3359063) (lf 1116994970222805020)))) (node (node (node (node (lf 548883) (lf 126450683002908) (lf 548883) (lf 548883)) (node (lf 16040583343) (lf 9150611986836148224064) (lf 16040583343) (lf 16040583343)) (node (lf 141302345490641) (lf 1044957169407737878) (lf 141302345490641) (lf 141302345490641)) (lf 3408231)) (node (node (lf 1695879) (lf 1117004865827602472) (lf 1695879) (lf 1695879)) (node (lf 105016045559979) (lf 114359947665440) (lf 105016045559979) (lf 105016045559979)) (node (lf 7449927759) (lf 127555698196516) (lf 7449927759) (lf 7449927759)) (lf 136348502523932)) (node (node (lf 14966595743) (lf 864791188308672564) (lf 14966595743) (lf 14966595743)) (node (lf 1663171) (lf 8191093033839028895752) (lf 1663171) (lf 1663171)) (node (lf 210014640521278) (lf 8781541988576371720240) (lf 210014640521278) (lf 210014640521278)) (lf 100062672109579)) (node (node (lf 127005875364007) (lf 8486403093894271664182) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448519) (lf 1044926382410612748) (lf 14027448519) (lf 14027448519)) (lf 3457325) (lf 136347495776267))) (node (node (node (lf 319495) (lf 918828887084204072) (lf 319495) (lf 319495)) (node (lf 1466419) (lf 1008916274808094792) (lf 1466419) (lf 1466419)) (node (lf 15504007363) (lf 936857584479551514) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 10805715081) (lf 864785690750517292) (lf 10805715081) (lf 10805715081)) (node (lf 4362592315) (lf 1071978764957499486) (lf 4362592315) (lf 4362592315)) (node (lf 974947) (lf 792724799788285990) (lf 974947) (lf 974947)) (lf 126450682626055)) (node (node (lf 10625756967207516209168) (lf 105558888153140) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630151028807) (lf 7305703361494888349704) (lf 56630151028807) (lf 56630151028807)) (node (lf 3227913) (lf 114362766786634) (lf 3227913) (lf 3227913)) (lf 105558888153099)) (node (node (lf 102816082665643) (lf 9150611981338590085174) (lf 102816082665643) (lf 102816082665643)) (node (lf 1008921229322190992) (lf 7010456384819777716246) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3391803) (lf 1008900880973791260))) (node (node (node (lf 106507) (lf 7113965608) (lf 106507) (lf 106507)) (node (lf 34638307581975) (lf 9150611993433217990732) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407277777095) (lf 7305703374689027883040) (lf 131407277777095) (lf 131407277777095)) (lf 3506557)) (node (node (lf 12282224791) (lf 7379535393577343860780) (lf 12282224791) (lf 12282224791)) (node (lf 864796144299262110) (lf 828744803935240200) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121147447) (lf 891803991590617126) (lf 8121147447) (lf 8121147447)) (lf 94565113888779)) (node (node (lf 11476983971) (lf 112157300195380) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 936853185225015304) (lf 15638012103) (lf 15638012103)) (node (lf 3424531) (lf 114361960693822) (lf 3424531) (lf 3424531)) (lf 1117002667811340360)) (node (node (lf 130303739125925) (lf 8486421110491804434490) (lf 130303739125925) (lf 130303739125925)) (node (lf 12691900407449987498056) (lf 828753600967917590) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211591) (lf 918834384642424860))) (node (node (node (lf 94567664820362) (lf 1116994970222805032) (lf 94567664820362) (lf 94567664820362)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117020816129425608) (lf 1044926384021225508) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060122652)) (node (node (lf 1279072873855819802) (lf 8265060173910305767468) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 106115557105825) (lf 1044919785072312328) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303956299961) (lf 8781559999676346351658) (lf 141303956299961) (lf 141303956299961)) (lf 126450682724363)) (node (node (lf 88253503491431971867082756) (lf 136347495776308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 182525104857162) (lf 1044957168468213768) (lf 182525104857162) (lf 182525104857162)) (node (lf 3277089) (lf 130855843250264) (lf 3277089) (lf 3277089)) (lf 136347495612427)) (node (node (lf 4228259887) (lf 8265042170506912530496) (lf 4228259887) (lf 4228259887)) (node (lf 6510338135) (lf 1071957876451164182) (lf 6510338135) (lf 6510338135)) (lf 3227993) (lf 1026926274868150300)))) (node (node (node (node (lf 1335431) (lf 123152416636956) (lf 1335431) (lf 1335431)) (node (lf 3288703017) (lf 918844280918343752) (lf 3288703017) (lf 3288703017)) (node (lf 140752589668560) (lf 738675007189975066) (lf 140752589668560) (lf 140752589668560)) (lf 3391851)) (node (node (lf 7600842271574581133446) (lf 136347495612456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911211163) (lf 999895882152001584) (lf 105015911211163) (lf 105015911211163)) (node (lf 16040902862) (lf 891802892078989348) (lf 16040902862) (lf 16040902862)) (lf 9060122664)) (node (node (lf 12819095703) (lf 1008906378532012084) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 6494001586253917896712) (lf 15235375299) (lf 15235375299)) (node (lf 17248821441) (lf 127555160703024) (lf 17248821441) (lf 17248821441)) (lf 102263641784378)) (node (node (lf 1035927981531652230) (lf 8412634131997808754742) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 792710506137124876) (lf 14966972619) (lf 14966972619)) (lf 3309873) (lf 100059182333980))) (node (node (node (lf 1368199) (lf 1035922479140667432) (lf 1368199) (lf 1368199)) (node (lf 3959873587) (lf 1035937872572366920) (lf 3959873587) (lf 3959873587)) (node (lf 1603345245797105700) (lf 999913476821073946) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3424633)) (node (node (lf 14027071633) (lf 1008900880973856812) (lf 14027071633) (lf 14027071633)) (node (lf 4228341791) (lf 6124949611188743929864) (lf 4228341791) (lf 4228341791)) (node (lf 13651122103079349665842) (lf 891813892429758502) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 136348502523944)) (node (node (lf 123708011454609) (lf 105560230330420) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 8191147077034557440008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 3178765) (lf 130855843856494) (lf 3178765) (lf 3178765)) (lf 1035933476472012864)) (node (node (lf 783720904639398026) (lf 7379562422871689527354) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106587207) (lf 1044919786011836438) (lf 48934106587207) (lf 48934106587207)) (lf 3244351) (lf 105557411659804))) (node (node (node (lf 1155211) (lf 900819985864507432) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 1026943867054456918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076870068535266394278) (lf 936853186835628064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255)) (node (node (lf 1515671) (lf 7379562415175108132908) (lf 1515671) (lf 1515671)) (node (lf 35738356162593) (lf 675614716802023432) (lf 35738356162593) (lf 35738356162593)) (node (lf 7986798679) (lf 999913477626380326) (lf 7986798679) (lf 7986798679)) (lf 105557411659787)) (node (node (lf 15235113123) (lf 126450683002932) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 936857583271591944) (lf 14027399305) (lf 14027399305)) (node (lf 3293463) (lf 1044957172092092478) (lf 3293463) (lf 3293463)) (lf 1026932871938015239)) (node (node (lf 130304007577765) (lf 102261695627322) (lf 130304007577765) (lf 130304007577765)) (node (lf 1549304248956297288) (lf 6494019608349008805910) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3457353) (lf 100062672109596))) (node (node (node (lf 647215) (lf 1026926274868150312) (lf 647215) (lf 647215)) (node (lf 12953526455) (lf 1035953265735155812) (lf 12953526455) (lf 12953526455)) (node (lf 1630363545429098570) (lf 7010555471708161441828) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 105557411463179)) (node (node (lf 2214846491) (lf 1026915279752052780) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 6493974564656153624584) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153058410315186360) (lf 909828291610361904) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 136347495333899)) (node (node (lf 125355869642914) (lf 8412553067204515938358) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027432139) (lf 6493929530858903093260) (lf 14027432139) (lf 14027432139)) (lf 3211559) (lf 123152416636939)) (node (node (lf 7449468971) (lf 9150485886046581620800) (lf 7449468971) (lf 7449468971)) (node (lf 15101321375) (lf 1044939577221431318) (lf 15101321375) (lf 15101321375)) (lf 3375457) (lf 918844280247222300)))) (node (node (node (node (lf 1597603) (lf 1117018059967332380) (lf 1597603) (lf 1597603)) (node (lf 91880723694654925561987088) (lf 9150503904843137646664) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1859683) (lf 7305703371390492999706) (lf 1859683) (lf 1859683)) (lf 3539307)) (node (node (lf 3288473613) (lf 1117015860944044072) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844155546) (lf 114362497802310) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 131407076245678) (lf 999913477492162596) (lf 131407076245678) (lf 131407076245678)) (lf 105562176487464)) (node (node (lf 35736342749213) (lf 1116992771199516724) (lf 35736342749213) (lf 35736342749213)) (node (lf 1876163) (lf 747672310840082440) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 114361961480254) (lf 3285391) (lf 3285391)) (lf 102261695397899)) (node (node (lf 26940786663433) (lf 1026920777310191670) (lf 26940786663433) (lf 26940786663433)) (node (lf 123709085573325) (lf 1044939576550342668) (lf 123709085573325) (lf 123709085573325)) (lf 3473717) (lf 123151745089564))) (node (node (node (lf 9740061023700435124228) (lf 102258474123304) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12282388643) (lf 1035940071327055948) (lf 12282388643) (lf 12282388643)) (node (lf 15638241445) (lf 7305649331493499338784) (lf 15638241445) (lf 15638241445)) (lf 3539321)) (node (node (lf 3422740499) (lf 1116987273641361452) (lf 3422740499) (lf 3422740499)) (node (lf 106115691405471) (lf 7305541231908302716936) (lf 106115691405471) (lf 106115691405471)) (node (lf 16510632114) (lf 999900283486847014) (lf 16510632114) (lf 16510632114)) (lf 819749693805658123)) (node (node (lf 2885984291) (lf 1008916274136809524) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 891813890416492552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3293453) (lf 127558248497246) (lf 3293453) (lf 3293453)) (lf 1116998268757737483)) (node (node (lf 26941055131661) (lf 8486367067296275890234) (lf 26941055131661) (lf 26941055131661)) (node (lf 47834326425623) (lf 8191075027137100775446) (lf 47834326425623) (lf 47834326425623)) (lf 3375425) (lf 123151745187868))) (node (node (node (lf 1155085) (lf 1026920777309929512) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 1035953265466703958) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076870067985174806694) (lf 114359947427872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539327)) (node (node (lf 12416458889) (lf 8486367059599694495788) (lf 12416458889) (lf 12416458889)) (node (lf 106115691421881) (lf 6272586614173472079880) (lf 106115691421881) (lf 106115691421881)) (node (lf 16712130743) (lf 127554489614374) (lf 16712130743) (lf 16712130743)) (lf 112155286732811)) (node (node (lf 29140078370853) (lf 1035951066443415604) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 909801897425715208) (lf 1663051) (lf 1663051)) (node (lf 3391773) (lf 127557309087814) (lf 3391773) (lf 3391773)) (lf 1117004866834595916)) (node (node (lf 8707709976289488486564) (lf 9150593969139103825978) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14899822746) (lf 792716003695263766) (lf 14899822746) (lf 14899822746)) (lf 3375437) (lf 918836583665713180))) (node (node (node (lf 1302673) (lf 1008916274136809512) (lf 1302673) (lf 1302673)) (node (lf 136352328261814) (lf 74774643146760) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906676941) (lf 8191147092427720228900) (lf 15906676941) (lf 15906676941)) (lf 9060401180)) (node (node (lf 2080595991) (lf 8486511174787770613804) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1044923083607244808) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 25502318684) (lf 127555698294832) (lf 25502318684) (lf 25502318684)) (lf 900819990092513334)) (node (node (lf 1368103) (lf 8265006136212335362102) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697804) (lf 1044923083875680268) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3162411) (lf 125351439925255)) (node (node (lf 11879702695) (lf 918839884214009920) (lf 11879702695) (lf 11879702695)) (node (lf 53332690051105) (lf 1044943975268007958) (lf 53332690051105) (lf 53332690051105)) (lf 3514795) (lf 1035937872303685660))))) (node (node (node (node (node (lf 286725) (lf 112157300195356) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 8412724209487914467392) (lf 16040452267) (lf 16040452267)) (node (lf 1585320401457348640) (lf 999881586957287446) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3457381)) (node (node (lf 1695883) (lf 1008918473160097832) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629402) (lf 1071933684980760588) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7449960551) (lf 114361558663204) (lf 7449960551) (lf 7449960551)) (lf 9060565020)) (node (node (lf 6375858207) (lf 9150620983040286703660) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 7453223270889304653832) (lf 5570617411) (lf 5570617411)) (node (lf 7449862207) (lf 891809489148756016) (lf 7449862207) (lf 7449862207)) (lf 1026920779659116598)) (node (node (lf 88859811120685952352403462) (lf 900819986804178998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 6272640659568023879692) (lf 7449731143) (lf 7449731143)) (lf 3375405) (lf 126450951569419))) (node (node (node (lf 1105927) (lf 819749693805658152) (lf 1105927) (lf 1105927)) (node (lf 97318457409680) (lf 1117002666804428872) (lf 97318457409680) (lf 97318457409680)) (node (lf 15504023779) (lf 101165405241370) (lf 15504023779) (lf 15504023779)) (lf 3457393)) (node (node (lf 10805715085) (lf 1117019159478976552) (lf 10805715085) (lf 10805715085)) (node (lf 105565801365676) (lf 122059750285406) (lf 105565801365676) (lf 105565801365676)) (node (lf 3014704) (lf 828755801064947750) (lf 3014704) (lf 3014704)) (lf 9060401192)) (node (node (lf 10625612834976808796176) (lf 102261695397940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1630279) (lf 765686709349597192) (lf 1630279) (lf 1630279)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707)) (lf 918839886160166976)) (node (node (lf 58827831877675) (lf 1008906379203444790) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322191048) (lf 1071984264059142156) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3424567) (lf 94561490010140))) (node (node (node (lf 13490069641) (lf 123151745187880) (lf 13490069641) (lf 13490069641)) (node (lf 169332575739940) (lf 9150593979034708475980) (lf 169332575739940) (lf 169332575739940)) (node (lf 13208400242012121219142) (lf 747685504979615776) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3416479)) (node (node (lf 10256777031044682629126) (lf 8486322023603420708908) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7084410014100092207262) (lf 6051207670890045292552) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 991351) (lf 8191210143922015158310) (lf 991351) (lf 991351)) (lf 1008900880973791243)) (node (node (lf 11476967587) (lf 1008918473160097844) (lf 11476967587) (lf 11476967587)) (node (lf 180325813133382) (lf 127555697967112) (lf 180325813133382) (lf 180325813133382)) (node (lf 3260687) (lf 8191246185913173721150) (lf 3260687) (lf 3260687)) (lf 1026930675263766600)) (node (node (lf 1351104630041640972) (lf 9150485882748046737466) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526963769431) (lf 936838892513165334) (lf 66526963769431) (lf 66526963769431)) (lf 3522881) (lf 837769590141796380))) (node (node (node (lf 81000833945388945089052676) (lf 102260353220648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322647) (lf 136347495776342) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117020816129425608) (lf 7305658340891777351716) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060024348)) (node (node (lf 18143888236557) (lf 8265042159511796252716) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744801) (lf 7453178234893030866952) (lf 141300197744801) (lf 141300197744801)) (node (lf 206716307161204) (lf 792726998811541546) (lf 206716307161204) (lf 206716307161204)) (lf 125351036878859)) (node (node (lf 55528088969221) (lf 1117018059967332404) (lf 55528088969221) (lf 55528088969221)) (node (lf 927853687049044106) (lf 999873890375893000) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3178785) (lf 127556905533514) (lf 3178785) (lf 3178785)) (lf 7114244107)) (node (node (lf 1433647) (lf 1116994970223198266) (lf 1433647) (lf 1433647)) (node (lf 6241755165) (lf 114361558548502) (lf 6241755165) (lf 6241755165)) (lf 3408215) (lf 900825483422728220)))) (node (node (node (node (lf 548899) (lf 7114244124) (lf 548899) (lf 548899)) (node (lf 1450033) (lf 1035933474525855808) (lf 1450033) (lf 1450033)) (node (lf 123710025113761) (lf 1071984264730230806) (lf 123710025113761) (lf 123710025113761)) (lf 3424615)) (node (node (lf 1433759) (lf 123151745466408) (lf 1433759) (lf 1433759)) (node (lf 105016045559963) (lf 999887086058979360) (lf 105016045559963) (lf 105016045559963)) (node (lf 909391) (lf 1071957877390688292) (lf 909391) (lf 909391)) (lf 136347495137291)) (node (node (lf 10671579287) (lf 900819985864507444) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 1044925282630533128) (lf 1859779) (lf 1859779)) (node (lf 210014103650366) (lf 114361021169712) (lf 210014103650366) (lf 210014103650366)) (lf 1116992772206690358)) (node (node (lf 819750800901554310) (lf 900819988146356278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966989007) (lf 765688908372852748) (lf 14966989007) (lf 14966989007)) (lf 3522861) (lf 136348770959466))) (node (node (node (lf 581639) (lf 94563771711528) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 9150593976835685220424) (lf 3691421747) (lf 3691421747)) (node (lf 15504007331) (lf 8191246166121964421146) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 11879456905) (lf 900814488306352172) (lf 11879456905) (lf 11879456905)) (node (lf 35738356211743) (lf 5534653800828964536328) (lf 35738356211743) (lf 35738356211743)) (node (lf 974899) (lf 1044931881713664038) (lf 974899) (lf 974899)) (lf 126452897726504)) (node (node (lf 12953329823) (lf 1008911876090232884) (lf 12953329823) (lf 12953329823)) (node (lf 56630687899719) (lf 7453277314084833198088) (lf 56630687899719) (lf 56630687899719)) (node (lf 3260681) (lf 13960151128) (lf 3260681) (lf 3260681)) (lf 1008911878707740736)) (node (node (lf 102815948431523) (lf 1035927976967716918) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322158224) (lf 7305604289999667413014) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440955) (lf 1026915279751708700))) (node (node (node (lf 221195) (lf 136347495333928) (lf 221195) (lf 221195)) (node (lf 65425170161687) (lf 1035940071595622476) (lf 65425170161687) (lf 65425170161687)) (node (lf 131407277777063) (lf 792721501253402656) (lf 131407277777063) (lf 131407277777063)) (lf 3539325)) (node (node (lf 100066162565254) (lf 8264979109117012951084) (lf 100066162565254) (lf 100066162565254)) (node (lf 864796144030826654) (lf 7010438362724686807048) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 974951) (lf 8191246172719034187814) (lf 974951) (lf 974951)) (lf 1116987273641295883)) (node (node (lf 12013854883) (lf 1117004865827602484) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035271) (lf 855758701897170952) (lf 128107132035271) (lf 128107132035271)) (node (lf 3162391) (lf 999913479236993086) (lf 3162391) (lf 3162391)) (lf 1117002668079775816)) (node (node (lf 130303739125901) (lf 918836585679126586) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549291054346977352) (lf 7305658333195195957270) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3227975) (lf 100061329932316))) (node (node (node (lf 112159850864778) (lf 900825483422728232) (lf 112159850864778) (lf 112159850864778)) (node (lf 9076626847213796245654) (lf 1035951066711900256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136355080093896) (lf 765702102512386084) (lf 136355080093896) (lf 136355080093896)) (lf 100064618266652)) (node (node (lf 10478164982626875817996) (lf 8412634126500250615852) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 8781343808202534502408) (lf 106115288670369) (lf 106115288670369)) (node (lf 136905775456441) (lf 127554758049834) (lf 136905775456441) (lf 136905775456441)) (lf 7113965575)) (node (node (lf 88255274378863047984037892) (lf 7379535399074901999670) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495245658989871116) (lf 1071984263790706696) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 3293473) (lf 130857454665838) (lf 3293473) (lf 3293473)) (lf 1026943869403299936)) (node (node (lf 7449485359) (lf 8412616123096857378880) (lf 7449485359) (lf 7449485359)) (node (lf 6376054863) (lf 7305766419586253045782) (lf 6376054863) (lf 6376054863)) (lf 3277145) (lf 1035933474257109020)))) (node (node (node (node (lf 1597575) (lf 1117015860944044060) (lf 1597575) (lf 1597575)) (node (lf 4362477613) (lf 8265060189303468556360) (lf 4362477613) (lf 4362477613)) (node (lf 123709957996704) (lf 828753601236353050) (lf 123709957996704) (lf 123709957996704)) (lf 3441003)) (node (node (lf 1187857) (lf 1026943867054456872) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 1071953476190060592) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040902830) (lf 1044943976207532068) (lf 16040902830) (lf 16040902830)) (lf 3489988619)) (node (node (lf 14966579351) (lf 1026920777309929524) (lf 14966579351) (lf 14966579351)) (node (lf 1646787) (lf 828753600028393480) (lf 1646787) (lf 1646787)) (node (lf 141303889002688) (lf 1071953475720118320) (lf 141303889002688) (lf 141303889002688)) (lf 1008908580172857402)) (node (node (lf 8486322024707295297670) (lf 918834386655871030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 1044931879968833548) (lf 14966972615) (lf 14966972615)) (lf 3375413) (lf 109955994943516))) (node (node (node (lf 1630343) (lf 94565113888808) (lf 1630343) (lf 1630343)) (node (lf 3959840803) (lf 9150620998433449492552) (lf 3959840803) (lf 3959840803)) (node (lf 195720855199780) (lf 127553684307994) (lf 195720855199780) (lf 195720855199780)) (lf 3449251)) (node (node (lf 14027202705) (lf 1026915279751774252) (lf 14027202705) (lf 14027202705)) (node (lf 96111964126363120197550110) (lf 6272523563778688778248) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651)) (lf 136347495235595)) (node (node (lf 1008911880453079184) (lf 1116998268757737524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 1044931879700398088) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3195149) (lf 122058139484248) (lf 3195149) (lf 3195149)) (lf 105562176831552)) (node (node (lf 837765199679471754) (lf 864793388808405050) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232775721031) (lf 7010483406417541988374) (lf 52232775721031) (lf 52232775721031)) (lf 3277119) (lf 109955995041820))) (node (node (node (lf 1269899) (lf 918834384642424872) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 1035951066443415638) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8781695141208057757862) (lf 1044939577892519968) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3441023)) (node (node (lf 1319049) (lf 864785692227010604) (lf 1319049) (lf 1319049)) (node (lf 175926223028272) (lf 8191029983444245594120) (lf 175926223028272) (lf 175926223028272)) (node (lf 7986798647) (lf 127557308825638) (lf 7986798647) (lf 7986798647)) (lf 105562444922932)) (node (node (lf 8338730055520019054755) (lf 7114244148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012041) (lf 891787498916200456) (lf 15638012041) (lf 15638012041)) (node (lf 3326231) (lf 1071984267414585406) (lf 3326231) (lf 3326231)) (lf 1026932874287022156)) (node (node (lf 103915728511117) (lf 8412724206189379584058) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966939803) (lf 828759098526138390) (lf 14966939803) (lf 14966939803)) (lf 3195211) (lf 1116992771199516700))) (node (node (node (lf 81605370723245044590002182) (lf 1035933474257109032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136902151184567) (lf 9150621013826612281444) (lf 136902151184567) (lf 136902151184567)) (node (lf 1630363545429098538) (lf 7305703376888051138596) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 109960223064092)) (node (node (lf 2214846487) (lf 1035922479141011500) (lf 2214846487) (lf 2214846487)) (node (lf 7121298999747529801888) (lf 7305631303900850290696) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140754200477880) (lf 114361558761520) (lf 140754200477880) (lf 140754200477880)) (lf 837769590141796363)) (node (node (lf 15302172834) (lf 8486340043499488362550) (lf 15302172834) (lf 15302172834)) (node (lf 15906513101) (lf 936831195260567564) (lf 15906513101) (lf 15906513101)) (lf 3227943) (lf 1117015861950873696)) (node (node (lf 4228243495) (lf 918839882871832640) (lf 4228243495) (lf 4228243495)) (node (lf 123160269275294) (lf 7453376400973216923670) (lf 123160269275294) (lf 123160269275294)) (lf 3408225) (lf 109956934729756)))) (node (node (node (node (lf 106663500660870) (lf 126450951569436) (lf 106663500660870) (lf 106663500660870)) (node (lf 106114751783085) (lf 1008916274136924232) (lf 106114751783085) (lf 106114751783085)) (node (lf 6913040483) (lf 792718202718519322) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 2214731785) (lf 1035953265466703912) (lf 2214731785) (lf 2214731785)) (node (lf 846779546229620890) (lf 999907976779907142) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 3014766) (lf 127557308809252) (lf 3014766) (lf 3014766)) (lf 105557411561483)) (node (node (lf 53328528793629) (lf 864793387331960884) (lf 53328528793629) (lf 53328528793629)) (node (lf 1679561) (lf 1044926382142177288) (lf 1679561) (lf 1679561)) (node (lf 3318163) (lf 104465953390654) (lf 3318163) (lf 3318163)) (lf 102263910383674)) (node (node (lf 26940786647049) (lf 1035927976699150390) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709085573321) (lf 1044943974596919308) (lf 123709085573321) (lf 123709085573321)) (lf 3506485) (lf 125351036780572))) (node (node (node (lf 9740205138888510980100) (lf 105557411659816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550824099) (lf 112157300277324) (lf 12550824099) (lf 12550824099)) (node (lf 15906676901) (lf 936838893184253984) (lf 15906676901) (lf 15906676901)) (lf 3187075)) (node (node (lf 10109185075051814371347) (lf 7379517379178834346028) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 106115691372719) (lf 7453115184498247565320) (lf 106115691372719) (lf 106115691372719)) (node (lf 991349) (lf 127555698212902) (lf 991349) (lf 991349)) (lf 864785695515344940)) (node (node (lf 2886000675) (lf 1026930672914726964) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 909828288926007304) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3326221) (lf 1071978769453793374) (lf 3326221) (lf 3326221)) (lf 918844284206678088)) (node (node (lf 24741897609229) (lf 7527172404258653405242) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 6125057705276382412822) (lf 52232641372183) (lf 52232641372183)) (lf 3408193) (lf 125351036878876))) (node (node (node (lf 42333143965709) (lf 1035927976698888232) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 125351439925334) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904835916005) (lf 999887084515426336) (lf 136904835916005) (lf 136904835916005)) (lf 9059926027)) (node (node (lf 101165808402568) (lf 864785693569187884) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115691421873) (lf 6493947543058389352456) (lf 106115691421873) (lf 106115691421873)) (node (lf 16577781943) (lf 1071947978161979430) (lf 16577781943) (lf 16577781943)) (lf 9060401204)) (node (node (lf 24741763391493) (lf 123152416636980) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291179273090748661770) (lf 1044946173351772168) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3440925) (lf 999907975236354118) (lf 3440925) (lf 3440925)) (lf 1117004865827602443)) (node (node (lf 8707655931444491223180) (lf 1026922976736215098) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1654938) (lf 1044931880639922198) (lf 1654938) (lf 1654938)) (lf 3391821) (lf 1008908577555300380))) (node (node (node (lf 1433745) (lf 1026930672914726952) (lf 1433745) (lf 1433745)) (node (lf 1531963) (lf 999873891919446024) (lf 1531963) (lf 1531963)) (node (lf 15906676909) (lf 1044931881579446308) (lf 15906676909) (lf 15906676909)) (lf 125351036682247)) (node (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933327044768) (lf 6272631650169745866760) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2105581) (lf 1071957878195994672) (lf 2105581) (lf 2105581)) (lf 918834388602028086)) (node (node (lf 56628540153895) (lf 8412580088802280210486) (lf 56628540153895) (lf 56628540153895)) (node (lf 5302214727) (lf 7305649320498383061004) (lf 5302214727) (lf 5302214727)) (lf 3195179) (lf 125351439925259)) (node (node (lf 12819243183) (lf 9150503900445091135552) (lf 12819243183) (lf 12819243183)) (node (lf 53332690018337) (lf 8781541974282720559126) (lf 53332690018337) (lf 53332690018337)) (lf 3539297) (lf 109958276907036))))) (node (node (node (node (node (lf 548869) (lf 1117004865827602460) (lf 548869) (lf 548869)) (node (lf 12819226791) (lf 8486529200181396406336) (lf 12819226791) (lf 12819226791)) (node (lf 1585320401457315872) (lf 127553415872534) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539301)) (node (node (lf 1302663) (lf 1026932871938015272) (lf 1302663) (lf 1302663)) (node (lf 1414164371814563866) (lf 114359276576790) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 909419) (lf 101166076330020) (lf 909419) (lf 909419)) (lf 7113768971)) (node (node (lf 10805829787) (lf 1116987273641803820) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 936838891573641224) (lf 6644359235) (lf 6644359235)) (node (lf 210014640652382) (lf 8191246178216592326704) (lf 210014640652382) (lf 210014640652382)) (lf 1035927978913873974)) (node (node (lf 100617059360931) (lf 8265042165009354391606) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 828753600296828940) (lf 7449862223) (lf 7449862223)) (lf 3391789) (lf 1117019160485757030))) (node (node (node (lf 73735) (lf 864785690750451752) (lf 73735) (lf 73735)) (node (lf 105564995960976) (lf 8412724213885960978504) (lf 105564995960976) (lf 105564995960976)) (node (lf 15369789635) (lf 7305766421785276301338) (lf 15369789635) (lf 15369789635)) (lf 3482023)) (node (node (lf 11879456909) (lf 136347495776296) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 15570960501) (lf 1564735) (lf 1564735)) (node (lf 958563) (lf 828759099599880230) (lf 958563) (lf 958563)) (lf 123154362794024)) (node (node (lf 10625756950164884652048) (lf 900825483422728244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 828759097586614280) (lf 47833655337027) (lf 47833655337027)) (node (lf 3178761) (lf 127556637884486) (lf 3178761) (lf 3178761)) (lf 918839882200645643)) (node (node (lf 90067113590792198824411146) (lf 9150593966940080570422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8265082710607389065360) (lf 5903651740395191353366) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3522871) (lf 900814488306286620))) (node (node (node (lf 109960827576454) (lf 125351036878888) (lf 109960827576454) (lf 109960827576454)) (node (lf 1499191) (lf 8486529206778466173004) (lf 1499191) (lf 1499191)) (node (lf 13208400242012121219110) (lf 1044926383752790048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3441021)) (node (node (lf 10256777044239291965446) (lf 819749697295401004) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 864796144299327662) (lf 6124994647185017716744) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 8121147495) (lf 1044939578295173158) (lf 8121147495) (lf 8121147495)) (lf 1026915279751708683)) (node (node (lf 12013838499) (lf 1026932871938015284) (lf 12013838499) (lf 12013838499)) (node (lf 180325813133320) (lf 1071957875511640072) (lf 180325813133320) (lf 180325813133320)) (node (lf 3293455) (lf 1044943977952362558) (lf 3293455) (lf 3293455)) (lf 1035937874518523976)) (node (node (lf 1351106279510409228) (lf 8265060181606887161914) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 66526426882121) (lf 738672808166719510) (lf 66526426882121) (lf 66526426882121)) (lf 3547567) (lf 864791188308672540))) (node (node (node (lf 81000834017446539126980612) (lf 1008908577555300392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 8486529217773582450784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136355080093924) (lf 936839992964333604) (lf 136355080093924) (lf 136355080093924)) (lf 2684583947)) (node (node (lf 51129505521691) (lf 8486403088396713525292) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557171377) (lf 693629115311538184) (lf 106115557171377) (lf 106115557171377)) (node (lf 1693419988264583256) (lf 1044931881982099498) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125353654517812)) (node (node (lf 29140078338053) (lf 126450951569460) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 127552476348424) (lf 1679437) (lf 1679437)) (node (lf 3211553) (lf 122059750096984) (lf 3211553) (lf 3211553)) (lf 136347495612423)) (node (node (lf 3288719403) (lf 7527172407557188288576) (lf 3288719403) (lf 3288719403)) (node (lf 1826911) (lf 101165136805910) (lf 1826911) (lf 1826911)) (lf 3424599) (lf 918839882200645660)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495612444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362477615) (lf 9150620994035402981440) (lf 4362477615) (lf 4362477615)) (node (lf 141302345490593) (lf 7010483408616565243930) (lf 141302345490593) (lf 141302345490593)) (lf 3457383)) (node (node (lf 1695903) (lf 125351037157416) (lf 1695903) (lf 1695903)) (node (lf 103916399583387) (lf 792723702222815268) (lf 103916399583387) (lf 103916399583387)) (node (lf 909359) (lf 936853187104063524) (lf 909359) (lf 909359)) (lf 94567060045864)) (node (node (lf 12819095707) (lf 918834384642424884) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8781388844198808289288) (lf 13624729795) (lf 13624729795)) (node (lf 17249018081) (lf 127557308907568) (lf 17249018081) (lf 17249018081)) (lf 864793387331960843)) (node (node (lf 1035923583015338118) (lf 9150485880549023481910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040730831) (lf 1044928581433901068) (lf 16040730831) (lf 16040730831)) (lf 3178801) (lf 94560953106460))) (node (node (node (lf 1122439) (lf 1008900880973791272) (lf 1122439) (lf 1122439)) (node (lf 3959857203) (lf 1026930673317609544) (lf 3959857203) (lf 3959857203)) (node (lf 1876069) (lf 1044943975536443418) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 14026940553) (lf 918828887084269612) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 5903588682303826657288) (lf 4362592311) (lf 4362592311)) (node (lf 811059) (lf 8781442903887011250214) (lf 811059) (lf 811059)) (lf 9060565032)) (node (node (lf 15100813457) (lf 1026926274868150324) (lf 15100813457) (lf 15100813457)) (node (lf 98530627489893313900199942) (lf 936845488643506184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3293449) (lf 122059750834270) (lf 3293449) (lf 3293449)) (lf 1008911876090232843)) (node (node (lf 102816082649251) (lf 9150620988537844842550) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229187940496) (lf 936833394954944534) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3473723) (lf 94565113888796))) (node (node (node (lf 352267) (lf 837769590141796392) (lf 352267) (lf 352267)) (node (lf 65424633159703) (lf 9150621000632472748108) (lf 65424633159703) (lf 65424633159703)) (node (lf 128108608413863) (lf 1044931881311010848) (lf 128108608413863) (lf 128108608413863)) (lf 3359103)) (node (node (lf 1319063) (lf 837764095804915756) (lf 1319063) (lf 1319063)) (node (lf 860289795624386718) (lf 7305586267904576503816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 974935) (lf 1044943976341749798) (lf 974935) (lf 974935)) (lf 100064618266676)) (node (node (lf 15235080355) (lf 123151745466420) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 8191210127429340741640) (lf 114912455614601) (lf 114912455614601)) (node (lf 3227927) (lf 999903577189843006) (lf 3227927) (lf 3227927)) (lf 112159246434380)) (node (node (lf 103915728511141) (lf 9150503897146556252218) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549304248956297302) (lf 936839992024809494) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3293511) (lf 1008906378532012060))) (node (node (node (lf 918828891648401546) (lf 105558888153128) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653869361651826838) (lf 9150621011627589025888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136355080077512) (lf 1044928583044513828) (lf 136355080077512) (lf 136355080077512)) (lf 102258473926667)) (node (node (lf 1279072873654468620) (lf 8486421102795223040044) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197695665) (lf 6051252706886319079432) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303956185273) (lf 855785096081817648) (lf 141303956185273) (lf 141303956185273)) (lf 7113965579)) (node (node (lf 125905692565667) (lf 837769592020877366) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495245658989871116) (lf 6051207673089068548108) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 3195173) (lf 127558247759960) (lf 3195173) (lf 3195173)) (lf 1035951068658057312)) (node (node (lf 3154468903) (lf 8486403099391829803072) (lf 3154468903) (lf 3154468903)) (node (lf 6376054815) (lf 855766398478565398) (lf 6376054815) (lf 6376054815)) (lf 3342681) (lf 105560230330396)))) (node (node (node (node (lf 1335435) (lf 1035953265466703900) (lf 1335435) (lf 1335435)) (node (lf 4362477609) (lf 8486421118188385828936) (lf 4362477609) (lf 4362477609)) (node (lf 140752589668512) (lf 7305658335394219212826) (lf 140752589668512) (lf 140752589668512)) (lf 3457387)) (node (node (lf 1140957193) (lf 1035951066443415592) (lf 1140957193) (lf 1140957193)) (node (lf 855787295844221098) (lf 13960151157) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16040706222) (lf 909817290588504100) (lf 16040706222) (lf 16040706222)) (lf 100064618266664)) (node (node (lf 14966841503) (lf 1035927976698888244) (lf 14966841503) (lf 14966841503)) (node (lf 1679555) (lf 7305658325498614562824) (lf 1679555) (lf 1679555)) (node (lf 3187075) (lf 1071984266475061296) (lf 3187075) (lf 3187075)) (lf 1008908580441292858)) (node (node (lf 26940786663461) (lf 9150503894947532996662) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714439) (lf 114361558466572) (lf 16040714439) (lf 16040714439)) (lf 3391797) (lf 112155286634524))) (node (node (node (lf 1122313) (lf 1116987273641295912) (lf 1122313) (lf 1122313)) (node (lf 3959840787) (lf 1117002666804592712) (lf 3959840787) (lf 3959840787)) (node (lf 15638241507) (lf 6125057710773940551712) (lf 15638241507) (lf 15638241507)) (lf 3473785)) (node (node (lf 7674638256168252833928) (lf 1035922479140732972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115691405495) (lf 6493884492663606050824) (lf 106115691405495) (lf 106115691405495)) (node (lf 2023603) (lf 114361558679590) (lf 2023603) (lf 2023603)) (lf 94561490010123)) (node (node (lf 1335331) (lf 918844280247222324) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 8781442887394336833544) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3244301) (lf 15570763864) (lf 3244301) (lf 3244301)) (lf 105560230330379)) (node (node (lf 1417261) (lf 8265006138411358617658) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 7305631311597431685142) (lf 52232775720983) (lf 52232775720983)) (lf 3309887) (lf 112155286732828))) (node (node (node (lf 1400971) (lf 100061329932328) (lf 1400971) (lf 1400971)) (node (lf 101717107957927) (lf 123152416637014) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076843046387410583718) (lf 8191246169420499304480) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473791)) (node (node (lf 1515681) (lf 8265006130714777223212) (lf 1515681) (lf 1515681)) (node (lf 175926223028256) (lf 1044917586049024008) (lf 175926223028256) (lf 175926223028256)) (node (lf 7986667575) (lf 1071971071664439334) (lf 7986667575) (lf 7986667575)) (lf 109960223064116)) (node (node (lf 1351717) (lf 136347495612468) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 8191246156226359771144) (lf 128107132035209) (lf 128107132035209)) (node (lf 3195163) (lf 114362497564742) (lf 3195163) (lf 3195163)) (lf 1035940071326973963)) (node (node (lf 130304007577741) (lf 8486511182484352008250) (lf 130304007577741) (lf 130304007577741)) (node (lf 1818826) (lf 7305703369191469744150) (lf 1818826) (lf 1818826)) (lf 3244363) (lf 864793387331960860))) (node (node (node (lf 1187979) (lf 1116998268757737512) (lf 1187979) (lf 1187979)) (node (lf 16711622839) (lf 1117018059967381604) (lf 16711622839) (lf 16711622839)) (node (lf 1630363545428901930) (lf 936845490522554404) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 112159246352412)) (node (node (lf 4228128799) (lf 1116987273641639980) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545776) (lf 936836692550352904) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905708339384) (lf 101166881636400) (lf 136905708339384) (lf 136905708339384)) (lf 864791193073483830)) (node (node (lf 125355869642914) (lf 7379562420672666271798) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027432077) (lf 675616915825278988) (lf 14027432077) (lf 14027432077)) (lf 3309863) (lf 1117015860944044043)) (node (node (lf 7449468967) (lf 8412634137495366893632) (lf 7449468967) (lf 7449468967)) (node (lf 1843297) (lf 936857584211116054) (lf 1843297) (lf 1843297)) (lf 3440993) (lf 1008916274136809500)))) (node (node (node (node (lf 872488965) (lf 1117019159478976540) (lf 872488965) (lf 872488965)) (node (lf 106114751766673) (lf 1026930672914841672) (lf 106114751766673) (lf 106114751766673)) (node (lf 7181475939) (lf 855785094605422618) (lf 7181475939) (lf 7181475939)) (lf 3375473)) (node (node (lf 3288473609) (lf 125351439925288) (lf 3288473609) (lf 3288473609)) (node (lf 12953559227) (lf 114362766237770) (lf 12953559227) (lf 12953559227)) (node (lf 24696963120) (lf 999889283538681892) (lf 24696963120) (lf 24696963120)) (lf 109960223064104)) (node (node (lf 53328528777233) (lf 900822184887795764) (lf 53328528777233) (lf 53328528777233)) (node (lf 1876169) (lf 6494019600652427411464) (lf 1876169) (lf 1876169)) (node (lf 3449251) (lf 1071961177267748926) (lf 3449251) (lf 3449251)) (lf 1116994971229945914)) (node (node (lf 1333091880732508196) (lf 1116992771199778870) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123709085556937) (lf 909804096448970764) (lf 123709085556937) (lf 123709085556937)) (lf 3522869) (lf 126450682626076))) (node (node (node (lf 79791760605864921497911300) (lf 109955995041832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102266796662946) (lf 1117004865827684428) (lf 102266796662946) (lf 102266796662946)) (node (lf 1062977070778040484) (lf 6494001599448057430048) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3219847)) (node (node (lf 1237015) (lf 819749695953223724) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 630578720528236552) (lf 106115691372703) (lf 106115691372703)) (node (lf 958565) (lf 1071957877524906022) (lf 958565) (lf 958565)) (lf 864785690750451723)) (node (node (lf 3422904355) (lf 1035937872303685684) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 114361558433800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3162383) (lf 130857454469230) (lf 3162383) (lf 3162383)) (lf 109960223178824)) (node (node (lf 26941055082509) (lf 900822185827434554) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151126) (lf 6272631657866327261206) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3440961) (lf 126450682724380))) (node (node (node (lf 42333143932933) (lf 100062672109608) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802102669479) (lf 1117018059967332438) (lf 135802102669479) (lf 135802102669479)) (node (lf 128108608659657) (lf 127554086961184) (lf 128108608659657) (lf 128108608659657)) (lf 94567060045835)) (node (node (lf 1269787) (lf 9150449846254446313516) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 828747002958528520) (lf 106115691421857) (lf 106115691421857)) (node (lf 136356019617974) (lf 1071984265803972646) (lf 136356019617974) (lf 136356019617974)) (lf 123154362794036)) (node (node (lf 55528357437477) (lf 1117015860944044084) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328513094792527882) (lf 114358336815112) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3473693) (lf 127556637098054) (lf 3473693) (lf 3473693)) (lf 123154362794070)) (node (node (lf 8707709976289488486540) (lf 9150611983537613340730) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14899822746) (lf 8781442895090918227990) (lf 14899822746) (lf 14899822746)) (lf 3457357) (lf 1026922976333217820))) (node (node (node (lf 1695889) (lf 1035937872303685672) (lf 1695889) (lf 1695889)) (node (lf 34638576115755) (lf 792710508083281932) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906480301) (lf 8781442902787499622436) (lf 15906480301) (lf 15906480301)) (lf 125353386082332)) (node (node (lf 6375596059) (lf 8486529189186280128556) (lf 6375596059) (lf 6375596059)) (node (lf 9445602263833815416992) (lf 6493992579054663139336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2105533) (lf 7305766433879904206896) (lf 2105533) (lf 2105533)) (lf 918834384642424843)) (node (node (lf 88858040197222780681601030) (lf 8486367065097252634678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 936838891842076684) (lf 6375989323) (lf 6375989323)) (lf 3244331) (lf 1117018060974129252)) (node (node (lf 16040468655) (lf 1026926274868330560) (lf 16040468655) (lf 16040468655)) (node (lf 53332555800609) (lf 936859783234404374) (lf 53332555800609) (lf 53332555800609)) (lf 3375461) (lf 1117002666804314140))))) (node (node (node (node (node (lf 286739) (lf 125351037157404) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 1026926275271098432) (lf 16040452263) (lf 16040452263)) (node (lf 1585320401323098144) (lf 1071939182068957206) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3359079)) (node (node (lf 1433735) (lf 1035940071326973992) (lf 1433735) (lf 1433735)) (node (lf 1414162721943142426) (lf 114359545012250) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 909415) (lf 999900283352629284) (lf 909415) (lf 909415)) (lf 136347495137287)) (node (node (lf 12819112095) (lf 837769590141796404) (lf 12819112095) (lf 12819112095)) (node (lf 1630403) (lf 738665111585325064) (lf 1630403) (lf 1630403)) (node (lf 210014640652350) (lf 1044943977012838448) (lf 210014640652350) (lf 210014640652350)) (lf 100064618692662)) (node (node (lf 127005875298467) (lf 8412616117599299239990) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027448523) (lf 747674509863337996) (lf 14027448523) (lf 14027448523)) (lf 3440941) (lf 1117019160754192486))) (node (node (node (lf 188423) (lf 900814488306286632) (lf 188423) (lf 188423)) (node (lf 105564995944592) (lf 8486511190180933402696) (lf 105564995944592) (lf 105564995944592)) (node (lf 15369789603) (lf 855768597501820954) (lf 15369789603) (lf 15369789603)) (lf 3539313)) (node (node (lf 14026940557) (lf 819749693805723692) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 130855843307630) (lf 35738356244535) (lf 35738356244535)) (node (lf 958547) (lf 7305703377987562766374) (lf 958547) (lf 958547)) (lf 125353386082344)) (node (node (lf 10625756967207516225552) (lf 918839882200645684) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834058006599) (lf 7010555456314998652936) (lf 47834058006599) (lf 47834058006599)) (node (lf 3211529) (lf 1071965575314260038) (lf 3211529) (lf 3211529)) (lf 105562176667712)) (node (node (lf 90068884478223274941366282) (lf 1026920777712959542) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 941365585509941392) (lf 828747003898052630) (lf 941365585509941392) (lf 941365585509941392)) (lf 3359035) (lf 918828887084204060))) (node (node (node (lf 1138699) (lf 126450682724392) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 1026932872340865100) (lf 30239992635415) (lf 30239992635415)) (node (lf 13208400242012120989734) (lf 936842191719186464) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473789)) (node (node (lf 84023517546408279781031942) (lf 9150404810258172526636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299327646) (lf 6493929528659879837704) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8121147479) (lf 936857585284857894) (lf 8121147479) (lf 8121147479)) (lf 1035922481355735084)) (node (node (lf 15235063971) (lf 1035940071326974004) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 7305766411889671651336) (lf 14027399367) (lf 14027399367)) (node (lf 3326223) (lf 1044946176975650878) (lf 3326223) (lf 3326223)) (lf 109960223342664)) (node (node (lf 97318390292621) (lf 8412634134196832010298) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769417) (lf 6494001593950499291158) (lf 66526963769417) (lf 66526963769417)) (lf 3162439) (lf 900819985864507420))) (node (node (node (lf 112711552868493) (lf 1026922976333217832) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 1026943867457142880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108541542600) (lf 747687704002871332) (lf 128108541542600) (lf 128108541542600)) (lf 94560953008139)) (node (node (lf 51129505521677) (lf 9150485875051465343020) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557171361) (lf 8191047997842755108872) (lf 106115557171361) (lf 106115557171361)) (node (lf 206716307144792) (lf 114361558712362) (lf 206716307144792) (lf 206716307144792)) (lf 126452897726516)) (node (node (lf 55528894341157) (lf 1117019159478976564) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132458688525) (lf 1071931485487562760) (lf 51132458688525) (lf 51132458688525)) (node (lf 3244321) (lf 15570960472) (lf 3244321) (lf 3244321)) (lf 136348502523990)) (node (node (lf 3288719399) (lf 900825484362317888) (lf 3288719399) (lf 3288719399)) (node (lf 53332690001999) (lf 999900282413105174) (lf 53332690001999) (lf 53332690001999)) (lf 3178841) (lf 105558888153116)))) (node (node (node (node (lf 1138823) (lf 1026943867054456860) (lf 1138823) (lf 1138823)) (node (lf 35737416605737) (lf 1116998268758081600) (lf 35737416605737) (lf 35737416605737)) (node (lf 141302345375905) (lf 7305649328194964455450) (lf 141302345375905) (lf 141302345375905)) (lf 3359083)) (node (node (lf 1695919) (lf 126450683002920) (lf 1695919) (lf 1695919)) (node (lf 105015911276699) (lf 114361021407280) (lf 105015911276699) (lf 105015911276699)) (node (lf 7449960551) (lf 936857585150640164) (lf 7449960551) (lf 7449960551)) (lf 94560953106443)) (node (node (lf 14966579355) (lf 100061329932340) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 6272640657369000624136) (lf 15235342531) (lf 15235342531)) (node (lf 17249018049) (lf 999895880608448560) (lf 17249018049) (lf 17249018049)) (lf 900822189115768890)) (node (node (lf 1035927981061849222) (lf 8265060179407863906358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 7305703363693911605260) (lf 13893198023) (lf 13893198023)) (lf 3244337) (lf 3489988636))) (node (node (node (lf 1237127) (lf 1026915279751708712) (lf 1237127) (lf 1237127)) (node (lf 3557187603) (lf 9150611991234194735176) (lf 3557187603) (lf 3557187603)) (node (lf 195720855199842) (lf 936859783502839834) (lf 195720855199842) (lf 195720855199842)) (lf 3408249)) (node (node (lf 11879587985) (lf 94563771777068) (lf 11879587985) (lf 11879587985)) (node (lf 4228341815) (lf 6051162634893771505672) (lf 4228341815) (lf 4228341815)) (node (lf 679987) (lf 855785095410728998) (lf 679987) (lf 679987)) (lf 7113867275)) (node (node (lf 15101075617) (lf 1035933474257109044) (lf 15101075617) (lf 15101075617)) (node (lf 98531217785703672605851654) (lf 792708307113869320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3326217) (lf 15570960568) (lf 3326217) (lf 3326217)) (lf 1026926277217255488)) (node (node (lf 6862972516324592599178) (lf 1116992771199942710) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151123) (lf 693636811892932630) (lf 5839151123) (lf 5839151123)) (lf 3522875) (lf 1116987273641295900))) (node (node (node (lf 614411) (lf 864791188308672552) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 1117004865827848268) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076870068535266394310) (lf 101165807894560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 1237129) (lf 9150422824656682041388) (lf 1237129) (lf 1237129)) (node (lf 1581121) (lf 936831194992132104) (lf 1581121) (lf 1581121)) (node (lf 974903) (lf 114360350081062) (lf 974903) (lf 974903)) (lf 105562176487476)) (node (node (lf 12013887651) (lf 125351037157428) (lf 12013887651) (lf 12013887651)) (node (lf 15638077641) (lf 1044939576281907208) (lf 15638077641) (lf 15638077641)) (node (lf 3277079) (lf 127556100227134) (lf 3277079) (lf 3277079)) (lf 1008918473160097803)) (node (node (lf 97318390243469) (lf 1008908577555529786) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248486510664) (lf 747680007421476886) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3342663) (lf 1026920777309929500))) (node (node (node (lf 112161729912970) (lf 1008911876090232872) (lf 112161729912970) (lf 112161729912970)) (node (lf 9076653868811560468630) (lf 1117015860944126048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61030076604459) (lf 828759099465662500) (lf 61030076604459) (lf 61030076604459)) (lf 105562176487452)) (node (node (lf 1302559) (lf 9150503889449974857772) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 6125039683181291503624) (lf 141300197695649) (lf 141300197695649)) (node (lf 140754200477928) (lf 891813893100847152) (lf 140754200477928) (lf 140754200477928)) (lf 136348502523956)) (node (node (lf 11544076450) (lf 8264979114614571089974) (lf 11544076450) (lf 11544076450)) (node (lf 182525104857100) (lf 6272568601973985820684) (lf 182525104857100) (lf 182525104857100)) (node (lf 3162407) (lf 130857453863000) (lf 3162407) (lf 3162407)) (lf 123154362876000)) (node (node (lf 4228243499) (lf 900825485704495168) (lf 4228243499) (lf 4228243499)) (node (lf 15101321423) (lf 8191210135125922136086) (lf 15101321423) (lf 15101321423)) (lf 3318163) (lf 1116998268757737500)))) (node (node (node (node (lf 1597579) (lf 125351439925276) (lf 1597579) (lf 1597579)) (node (lf 4362477585) (lf 918844282260521032) (lf 4362477585) (lf 4362477585)) (node (lf 140752589553824) (lf 747682206444732442) (lf 140752589553824) (lf 140752589553824)) (lf 3506539)) (node (node (lf 2214731789) (lf 123152416636968) (lf 2214731789) (lf 2214731789)) (node (lf 855787295844221082) (lf 114361960931390) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407076245678) (lf 114360215863332) (lf 131407076245678) (lf 131407076245678)) (lf 102263641554984)) (node (node (lf 1318945) (lf 100062672109620) (lf 1318945) (lf 1318945)) (node (lf 15369609411) (lf 936839991085285384) (lf 15369609411) (lf 15369609411)) (node (lf 3195139) (lf 891817192172601406) (lf 3195139) (lf 3195139)) (lf 1026922978682372154)) (node (node (lf 22542605918217) (lf 1008906378532274230) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 101164465717260) (lf 16040845519) (lf 16040845519)) (lf 3424565) (lf 5771690012))) (node (node (node (lf 40134925950981) (lf 100059182432296) (lf 40134925950981) (lf 40134925950981)) (node (lf 12550856883) (lf 1026932871938097228) (lf 12550856883) (lf 12550856883)) (node (lf 15906709733) (lf 6493992592248802672672) (lf 15906709733) (lf 15906709733)) (lf 3506553)) (node (node (lf 1812127763) (lf 94565113954348) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 828739306377019400) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859763) (lf 101166210547750) (lf 1859763) (lf 1859763)) (lf 819749699241558060)) (node (node (lf 2617548835) (lf 109956934729780) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 855785093397463048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3260685) (lf 130854232637528) (lf 3260685) (lf 3260685)) (lf 1116998269764829248)) (node (node (lf 26941055131685) (lf 8412580091001303466042) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 720658409657204758) (lf 48934106488855) (lf 48934106488855)) (lf 3350935) (lf 5771788316))) (node (node (node (lf 1663115) (lf 1008906378532012072) (lf 1663115) (lf 1663115)) (node (lf 105015777091751) (lf 1117015860944044118) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076870068535266164902) (lf 1044943975939096608) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506559)) (node (node (lf 1515657) (lf 8412580083304722071596) (lf 1515657) (lf 1515657)) (node (lf 175926222913568) (lf 6051225685288554807304) (lf 175926222913568) (lf 175926222913568)) (node (lf 16712130791) (lf 999890383050309670) (lf 16712130791) (lf 16712130791)) (lf 112159246352436)) (node (node (lf 29139809902627) (lf 1026943867054456884) (lf 29139809902627) (lf 29139809902627)) (node (lf 1044949476249747592) (lf 1044943974328483848) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3375389) (lf 999913479773864006) (lf 3375389) (lf 3375389)) (lf 112157300195339)) (node (node (lf 6936768500368374268044) (lf 1008908578226700346) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1818778) (lf 7453277321781414592534) (lf 1818778) (lf 1818778)) (lf 3342667) (lf 900822184887795740))) (node (node (node (lf 1187975) (lf 109956934729768) (lf 1187975) (lf 1187975)) (node (lf 16711688377) (lf 1117019159479009382) (lf 16711688377) (lf 16711688377)) (node (lf 1630361895557480490) (lf 792723700276658212) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 112155286536203)) (node (node (lf 6375612447) (lf 8412724198492798189612) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 720650713075810312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140754200363192) (lf 999900284157935664) (lf 140754200363192) (lf 140754200363192)) (lf 864791188308672523)) (node (node (lf 15302230181) (lf 864791189785149494) (lf 15302230181) (lf 15302230181)) (node (lf 130306155323533) (lf 720652912099065868) (lf 130306155323533) (lf 130306155323533)) (lf 3457321) (lf 1035953265466703883)) (node (node (lf 11879702699) (lf 8486421113790339317824) (lf 11879702699) (lf 11879702699)) (node (lf 53332690051161) (lf 8191246163922941165590) (lf 53332690051161) (lf 53332690051161)) (lf 3490145) (lf 1026930672914726940)))) (node (node (node (node (lf 2483101701) (lf 136347495776284) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 1035937872303800392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6778806339) (lf 891813891624452122) (lf 6778806339) (lf 6778806339)) (lf 3408241)) (node (node (lf 3288604689) (lf 1117018059967332392) (lf 3288604689) (lf 3288604689)) (node (lf 12685107373) (lf 999910175803162698) (lf 12685107373) (lf 12685107373)) (node (lf 24696963120) (lf 127554355396644) (lf 24696963120) (lf 24696963120)) (lf 112159246352424)) (node (node (lf 53330676293661) (lf 102260353220660) (lf 53330676293661) (lf 53330676293661)) (node (lf 1876173) (lf 828755799051681800) (lf 1876173) (lf 1876173)) (node (lf 3482023) (lf 114362498351174) (lf 3482023) (lf 3482023)) (lf 1116994970222805003)) (node (node (lf 1333091880732491784) (lf 8412724203990356328502) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 123709085556881) (lf 999876089399148556) (lf 123709085556881) (lf 123709085556881)) (lf 3359031) (lf 7113867292))) (node (node (node (lf 9740205152082650513412) (lf 112155286732840) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1387172460461703204) (lf 8412724216084984234060) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1892455) (lf 828753601639006240) (lf 1892455) (lf 1892455)) (lf 3375485)) (node (node (lf 47832447049751) (lf 8264961094718503436332) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911309487) (lf 1044912088490803208) (lf 105015911309487) (lf 105015911309487)) (node (lf 958517) (lf 936853187238281254) (lf 958517) (lf 958517)) (lf 900814492534374444)) (node (node (lf 6644129827) (lf 109958276907060) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 101164197281800) (lf 1646665) (lf 1646665)) (node (lf 3211535) (lf 936857586895470654) (lf 3211535) (lf 3211535)) (lf 109960491614280)) (node (node (lf 1351106279510458404) (lf 8265042167208377647162) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038389123694614) (lf 6493992586751244533782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3473729) (lf 7113965596))) (node (node (node (lf 42334217805837) (lf 1116992771199516712) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 126450951569494) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904835915977) (lf 6494001601647080685604) (lf 136904835915977) (lf 136904835915977)) (lf 105562176487435)) (node (node (lf 85231410240267290920763402) (lf 7527172396562072010796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 7010456377123196321800) (lf 106115691389105) (lf 106115691389105)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929)) (lf 123154631229492)) (node (node (lf 29139809902597) (lf 1035953265466703924) (lf 29139809902597) (lf 29139809902597)) (node (lf 13893214411) (lf 999913475613114376) (lf 13893214411) (lf 13893214411)) (node (lf 3490077) (lf 1071965570348023878) (lf 3490077) (lf 3490077)) (lf 125353386082390)) (node (node (lf 8707709974640019669132) (lf 1035930175990972474) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510321741) (lf 855785094336987158) (lf 6510321741) (lf 6510321741)) (lf 3490125) (lf 102261695397916))) (node (node (node (lf 1302667) (lf 109958276907048) (lf 1302667) (lf 1302667)) (node (lf 34638576050203) (lf 114358605488140) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307430383788) (lf 855785095276511268) (lf 130307430383788) (lf 130307430383788)) (lf 126452897726492)) (node (node (lf 4228112407) (lf 1026915280154820652) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 828752500516749320) (lf 1597507) (lf 1597507)) (node (lf 1941693) (lf 1044939578966261808) (lf 1941693) (lf 1941693)) (lf 100064618528822)) (node (node (lf 88859811084653856798556166) (lf 864791191127326774) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 738667310608580620) (lf 7449731147) (lf 7449731147)) (lf 3260715) (lf 1117018059967332363)) (node (node (lf 11745452199) (lf 1035933474257289280) (lf 11745452199) (lf 11745452199)) (node (lf 1585320401457348696) (lf 114359276339222) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391845) (lf 1026932871938015260))))))
set_option maxRecDepth 524288 in
private def p23873 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18942e846038c4a180a258c64f0961181e327860e8bdb193c30345b78b6e17b22f5c61b0bd515a630d8568801b18f4006456d8c7a15b227cc64b09f1190632484f88c53190427c45498c8e13e228bc64509f112c631484b08177152405d400d8a2e003272dc09b004a396a6fcc0291bf1384605b80271c2138de25f8e369d1b135c6f44dcd80aa37321a6c0ad069901be028806e831700c40c5436380ae0d8a0c9c0310325063e018818e831b00c40c64191806206420d9c055036506be02a81ae836301540d8433780660cda065c02f019501ae028806a80db014403640e180a6038219cc03306710cee019833a9b630c346d84da7815a369a745c4790a01396e72d80388b131664177c6250b1105c6177850108f205c2744c5110542361a2f7c07b092d0cf6019833c8b6315342d845b582120fca17dc5ef0b690bce17d84fd05e5175e2db85d69d0f012404c81bd00420182705c2d11c153a160ef80a504493a0e13882248a87014c0878e808407080c24c4045805a0112039c54300e53a0605987d58716024228ac51500c91f0e3e182ad0fa9048e16881229cff171c2924e7d8c4e17142e182d69ca339440934e65860239926fcc1ed1bf117262e485d38c7a174a73dc05503ee02422c8c0730b22030a73cc0a51cef00c40fc80909cdb03ec0258e6c9ceb01f404782229ce7081c24a4e718ca21412737c2490ae939b605b82491c4d39ae00e80649cd301f4112457d8a5215f22a3c54700e5399e03c808b04453996237835c8a7b14f40394dfb9bf605fa731c2a9109925b6156896c9cc300940cb801f00713876046808b0929163e294858e9c0b026c0cc81e70aeb009470e85ef0aea05f400380031c093876012852d0aa238722d9c61b0b65381e0398e07024d14fe00680730a7e145a2c0c5ef0b01397e0a181dc8b9f16dc2e745158a2a01ca72ec14302dd396e71481229c27050470941a584fe06926f9c0311be539660fd82c89c9f022c7274e57809a0692720c4bb1c81395615482d29ca707640ef80a51c9916a632185a89ca315342b34e4f80f2089219ac03307120c1c19a4e4d83f20892725c12f082d392631885bc9c8f138c722c4f90c5e190c3204e438b3215de31285769be707e46f94e418986138a71fc45b087938f610a82d28c6318cc31845458a8a01ca71dc4bf045a090271cc4cd07d2142271bc22d047d0b3608682cc9c6b08c415782829c67028c0344e31871a1252326c64f0c9a379a717c209092938b60a0816e9c4b12fc1168e248af7069c039853f0af515e631d85789c57121445045738c5615ca714c5670a5318ac2944e27804e01cc2c880c69c4b08fc6eb82828b4f193c2d345338c7a14ca711c63f0a11173625d863f1bcd148e291864d0a1115be6c085fc8a6318f42bd451b81e2038c03980630a2b14f431d853082c715bc2ba85150a3614942e681628a831504039416382c600f2710c073065e15042e5c62b0b95387e05b85189c3b00e400080c09c37015c1c380909c33164403945198a3201ca2a6c62b0a9916462a6862b0a81146628c85428a97146c2c84163800a0cba034c05100d1057e31d854a82b7056c0b1815f1165385e013801f0136385601c8df780e637dc2924e13840a00c412b818a8a9f058452845198a32153c0604e019c0215ba708c0f90181383e31d856e8aab18f42aa45c78c76171a29fc63d0a7d38362b181249c17048c704c0731c0f37dc2b14e05818200e4701c54b1c0318ec2924dff8a3615d26fec6510c23190c3084dfb8aea01cc28d85449bf304ec0be458d843201cc2c68df78c7614f26fac07900f60b326f9c141031537c6018820502820632311c49d0a3f147c3114def8986141c6c1cd8309c137b60198307067137ae00c816e9b0b141c31fc64d0a46169631f84f8858f130c6c242c5858e022c16243ad878e0eb2290c5210b49375e6eb85a6829b052c0a684b89bd3117c2774de7898614226e9cdd30b4d379631785958c86165228ec6310a3a16f41694ddb89f2100c6ed86409bc71364287827309e537860a2801a9bbf133c284459f8c9e167a6eec08f07e5376e32185f28b2f165c16a851d0b7937663268dd78c9e164a6eac2411b6713e46d985969ba7193c31645e18c9e17826e8c55b1b9f18cc2cb4dcd83fe06c26e5c50d09dd37262828dc789361934327861c875b13841ff86310c6617d21d1c3a300fa0eb26e2c4cf055a093a6e1c50d09ed370614f829a9b7f0a842804dbd80660cd26ddc61b0a9d36e60418089003536de25e84331b6b13e43008db38c6619120a2c145028e12e26d8c033071e0cd26d7c03309de135c19e4dad8a1e13da6d5c4d709e936a603b80850265369e0168355008936961c583aa9b47089404581329b4311b423384d70971367e01680ab0089367601683530089366e05782eb044936660fe84969b2f103c2804d95881214026c9c5110a010d361c4834c9b2300b4056835100890d361a683aa9b1f13e416986410c8616ea6c6c4bb09c610c46c5c62f0bff190c2ff4d8989f2162431286469b0f11f4280439b87360e840484d8589c6141c6c1c62d1b03193c3264d7f8a1a35f613a84f29af712ec1e384e689cb12ec26484e49af3084c2514d7784620a9c1404d7587be0da26b9cd7313060f1c4cb4d7387860f144c24d7182f60672270c4bb09c1) (q (ReplayFast.packedGroup 6 0xbc5f383b7010e13cc28787271d661a8c10a8cf69f87022404283f29f830fcc5f34b4d805e00b4569824916993efe69184411a753ef624385049f770ab46ef8fb985a63ede2e186589f6b06545994fb3810e01dc1124fb1853a0be27d7c199032e31ba7d6c03300623eae21184549f5300cc0168b391f4f06646774fa5811201dc1d5463383ce18ca0b1c16302fd3e8e1ca8336988b31340cc8c448bdf01f42f74fa183d602642a04f9f829a062a7cec07700ea0c2400d40c781fe031a7cdc0a100893e662a4860f08e13c3614e8f0c9f2f18bc7cac5ff085d3e4e26284e09b7f14446df4f91883a10ba7c7c1071e353e3630f84a29f17017c7c4c5490bba0dba6bacdcf0bf23ba41204755890a10743aa847084db0f7c1368d749f0f120c21084709f0b0ab416a4f8385ea082c24e4f6d8a1e3db27b1c4bf1ec5328e6518cb308de32f27c0c5f90c413dfe26b8f7d8a1e13c224fc61f093d3dee28784f28bc317841de4f3f855e3cfa7bcc15d08653a8e0788ea28a7f0c0429f4f77873a105a7bacd810a0d3dce120859d0c7213827b8c4c31c8d3dbe2648ef29edb0a843bb4f6b80a201540ee81d708f63d427b4c4311ecf180c2cc4f65845609027b1cdb31c6d3bce2718ef30c690f66041807f00ae014c1f983d89ec31324723c4bb1c8d3d7e02b805307b53d761f28dde9eb7152428f849a9eb3183c2d64f578a92180c2174f558c1e11ca7a9c1dd010201d41124f51802a05ca7a7ced908e53d3631185489e8b16747a24f4b845a37527a4c08100ea088a7a3c51f0a913d1631c84e29e8707fc0a4818c9e8307e479d4f3f834616942d38280829f053c0a884b89e7b01340f285449e7705040c64f3987e63cde03c83a88b9317241ae4f3581660ea205bc0b70b213cce027837d0a793cc604c809f15593cbe0cb813702d10436086829101c13cb626585069e5702bc08480909e530e5419d4f2783ee088a326c64d0c593c966b78cd9088235726c5cd8b09c53c8e20e84309e43084c6c74f1f9d9e11ca78ec49d0b6f147c31a452f8b6e14ba5c1c1e503ce2e0a06fc0f9016e037a78dc055040202422c8c0270b213c6621c81729e2f04e40dd8e569e2b10a4789c4db0971042e08580ca9c3303cc70c80c49e2311cc113c2a503420a52110c22700f60882787cdcf0b793c3615a823705293c2e243849c8f0704bc3c14f09883610c2783c4450bda17f2782c5f70cad3c0e28785009e0312142834eff8c1e11d277ec397092d3a9613b84f28f07105c20a82fd1d4a0bda3bbc47b0a011a06340831f0eee1e0c77dc41d1d8e1d5621786e98bf2184a340c7550dd20f8c34046e98092013c3aa836d0bba1ba477cc4bf0a913bde2ec836c9deb1524779c51f09453bc6053806c9ddf08ac2ce823e9ddb045c20a4eeb8c5e3902774c4ad085d0a1615482849dcf0f942824ee58c0e160a771c5ab1b9e38ea770c3e507ad11d624284749dbf157c32045d98c0e1762212c427084a006a765c3e11d95392672482d49dbb084c0e04edb853e140276cc60f0a913b5e2d2822d0b4e0a1a76ac29d0a013b4e11682869da3013c024836a9d8f013c0268ec69d9f18c43094ecd9c8a13822adcec90ab53b2e0258049023e03aa764c63109c13b1e20e8476859b080414882cc9d8b17742ae437f809e0dfc29e4ea981623aa2761c32f1cfe00f23eac10901621f52760c10b01c13afe03e807b09293af60558d9c9d7703fc12480c09d73088c75bc08f074d0c3e1c583f285e30c3c25c42e985e20ba42804eb5826e3984700817c9d6702cc1124eb1805e04440484eaf85ca1402756c1fd043d3aae05983a69d53102c0994ea783f6089215cc2b901213a960fd81151d013a8e00e80e31cb53a861cb82089d3f0e4c19e4e9d860e3a6e1c98dbc9d3308b41404e97803a00e274ac3211d2700640b94e91871236f2747c23f1cdb16542dd82d29cd705140b94e6587120e9270bc07b00f20b22706c3071b79381600c83209c0714f470642098412125a6fdc3070679368e008816e83b705140ba41d783b613fc0eb463d8c7a14d2327c43902ed192e053837500d9192627c86478b860b52185c30b0971191601c8e031c21190e10482ca8c7b14a401c463b8c8216ce2fb83fe86d30da4136c5df0c81099613284b504d915fe2bf85b30565145602485148c6700a46fd451b812e146a0b1c02b02c518ae0798e16834b01340d24629809e3992312c1f31cd9186e0578da28c2b03cc702460b809239aa01ec025007900e60128038807f009401f403b804a00ea020c0250081037e02580de82fb00a40be4065809201920d3c04d034d0cbe015832e80c30124030435b809e0d6a196c02b06590cce0158332866300ac1984181805206020c1c029030505fe014817e818f009c06340c3804e030a062c0270189030601380c080c701240314241897e0902121c4bf048508fe25f823e86bb013c1ae44e38976138a273c4bb09cd10ce25e8432885f12f42174431897a10c205dc63301751806319860a8bcb18cc2f245a38c66168a2fcc6330c0117a632186288bb7190c2ed45858c8616122acc6430ab1171631585e88a7b18ec29e45c38b8a170a2d7c5c50b5d16762e2859c8b1717142c545618b8a15822fbc5f90bed177e2fc85de8abf17e42af460f8c4a1852306c6250c19177631285dc8ba3) (ReplayFast.packedGroup 6 0x14040428033006200bc0318ed505b20b940708cfd194e2f546248b8f18e63064124809b003a065c3224063806600c47d98ca718922e3c639809b003a398429385330c16018c0da81bb01c63384151828d1831103620480331fde348a204c08700661444206840f0c661024661463380663ecc680440f8a22021c1a0840f08123ecc685440f9a0a3592206c33f011201dc018802f0046004404e8633068219740cc840d1aca300c6b68f19081e0e9c64e8c5b06ca0dd400f80f306522e7a206c511010e0214017840d081231645ff8615048a09241658d488cbb335c2048cce8c6700cc018863319961024181463383ce0664319809d0cba03fc737465d8a1a18943584633806600bc5fb840917e902de2a08033005a02dc5a8802d16ba15cc0168b31006200bc0088b17159e2d841db8f19160a1634288850d081a3ecc57a8b2d032a1ac404f8023098639043168d810a0a14241c182d10cbe3862312c64d1c81163606a84168ae700b459e40b78a822cc4017802d0816036c19f808900ee02dc1d3432983ce04dc0de83288a6b01dc03443298a2a019419485350ae605fa29cc2e51d6514de0ca8632816f02dc144c011063e05ca05bcd0f0a822cc41b2837106ea0dcc1448537010e01dc05b82250a3700b459940b79a1e1504598836506e20dd41b982890a6e36542058089010e00cc0188b69053e02dc14684951fee1b042298fd30d8d02de018802d1e62008c29c80b716322bdc5ac8abd160e2b940f3804f06f6146a29cc033006200b458a8af315722c04570819501c6198a05bc031005e00b456a8b1b15f22d6c57483b703ce03cc027837b016d14de20584091daa14e429b80111b7e05ba29cc02d1b2a0b94599428986e60dd41b883650a822cc420584091a1e02140198031005e00b40088f1905123b5429b8d9505b20b940708b2716522c445978af1158e2cac55a8adb076e0dec04b86248a6f0b3c10585370542078229bcff5005a3cc40438033005e008c00881af0cba1634555853716022b0c5768b0301e62ab41bd8e088a6f00c4017802d0042019429b85390ad2152c10c819515de2b14556c0f3024d2aae018802d03ce0794587458d805a3cc40198031005e008c55c8aad155e2aec5588aab170603cc0ca837b0b193fd6043802d002206d40d78ff3155e06dc559428980223c641b9837506e21504598840b010e00cc017802d1d6636545b4829f05121aec7f88ff5037a2c0456183b7160d1aee35d82150d193fe67a28f64851300cc018802f005a008c5948b11165e2bc45638b2b156a03cc1db804f06f6025c70c8b2705160a2456d8b1d03da02da5b4c37116d13fde0168ff11fe63fd6019802f005a2af455c83b715553fce0dc81bd15f53fc639382130d812da604280e107b52d560dd8b1c96630cfc044808700ee00b40088b4116aa2d7c5b48f191fde13ec27e85111d661c9c1d38b3106ea084c0f086c09fdf035420a4fed86e60e9a36ec1610db93f1e0cb8c828a830cfc04480850a820fcc7e3454181120214016854107e62d8a7efc4ab048115066878b4d0a821dca713c5951ec915061e2875c860700cc0188cc6849b0cfc7d24247811201dc1d34009888207d42a085cb0666002418283031c4e093412384e1096218b2687c3f5169a3f7c687802d011201dc19f83ab16b93fae211843c8a37008428d4fb59f6a2c6a7f4c689023e1cda7f3c08700ee11b423d82229fcb0ca40bf4d0f9fca0cfc0088fe706823fa427386370bee10141ff83e11e32343a72dc41b085d355e0f98e6e9a1f026c044808700ee00c401783ab17fe333c64b80f3003e065c09b80391cb614941678e0f1a1e00c4667802f17fe079c30a817f048a355a7f4cfe706823f9419f8b4d011201dc01880110756333c78c8c97032e1ac27f3cb4d1fbe0cfc044807700663fa27f2cfe51fcd3fa61d58d549fcf2d347ef80331ab93f961a0833f011201dc1d58d6688af1654121445388ae12cc2294fe39a6a0d046924fe18986141270cc24903e638627efc3c707821d9a7eec31f08d9379e1548de69fb7021c04282d905953f663178fd78b2a08fa7eac16708653b0e21b83208007002c0018ec29fa700cc016832b16ad3df626c82731ef93a3e1158e8e9fa3085416b4bbb876e2eea7e7c033006200b458a8c6398c6066c6534fcd842a1bd27e5c195032e2cba7e2cf091ad33d9c11f4d57810a00cc0178bff1aaa09242208d490c8635a2687c2251a153026152826e969b3f0c7e28277181200c466b802f180635945a68b551f8a021c04282751a1e1a5412482cb1a99343e0cc8d059d66343a604cb4d16aa00bc6828c011f8e00bc1a78c088e031c043b6817b0d4934167e28277006200cc5a683b71996355c5aa8fc5010e021413a8d050d2a09241658d429a0b00c40198ccb010e0664661ceb31a092d56019802f005a2d8c56983b716a92d367e28087010a330c7e5827704ea0b2c5a686fe9f973f1413b802f1f8a021c04287271f9609d416586ff055a2fba7e5c7271f8a330c13a86a30dfe1b6c0cc81970492091c7474cc3810e0214018827704ea1c9c16586ff055a330a7e4c2150e4d3f167e18fc49f8f00bc019808900ee0eac6b28c011aae0d041db873c9f8b00bc01980311a6634b46918be719720edc7e284d709b21d8437f817b0d453f1669980331a46))) (q (ReplayFast.packedGroup 6 0x15ce262841b1f2e138a2a0c19903ce385229cc089010e125229bcd830a0914d609b85368a37395c2c08f3c8a2b16f4207c6311c81102616b84070bee17021bfc2a50c490dde1b883a68653084c16b430381fe355a176c1eb06fd0ba60cb8c728587139c146c5b709350a2e124861480cb06f4032424d9e3a139a123c2ed1d5d06c609b817c82e3121c2214101890e0ab479640b78b3a090a031c4c709c10026031802d016e0024123810116ba06c41f2802d076605c43ae80d5058506c6019802d16a10406019802f02020c0c0d88bf51a020ed414541b1806635520b8c0d508250406018802f0682333c5ff828d1a15002605b806307ca0cfc0448077005e008c008800903620934080834106ee05c45ec8c0505d202740cc865f1e32365c5e283a7176e007c1b2837501ee0ca45ba4171867e018c05b800903620934080834106ee05c41468d1082e3018c08080b7036209341dd833f07ca022403b82e902e10dde1f2808900ee00c40178bcf19b20ba41dd81708203018c05b81b1049a0f9419f808900ee00cc018802f020233245e583b505d205c4666410180c602dc00481b1049a0f9419f808900ee00cc0178023002204045ea82e9013a06640f38bf90cbe3c646cb83a717822ed41b8801f01ee2fcc01c8f330a49040603180b7036209341f2833f011201dc01981011a060ba41da8d0702e310241d3410183ce00240cc809d00c604040d8824d07ca15d4737824502e20dda206c4e31bca09021bbc0331a823fbc04380850a220b2a0d8c009006602dc0318031005e06c46908be5196e33d4146c3bb0517066435141b18066018c018802f06822f846588fa902e30ed43514009816e018c19f808900ee00cc018802f005a00245928b3916262b2459f83810766079c080824d074e0dd455b80db06ca1984011812f0e4e084c10b851500021642004c24d016e018c1f2833f0112021c03b8033005e00b400882e9051a2cbc5a98ad1070204041dd840d074e002427d847d06ee10547f886c1036205c455e4009805a198453c8031163200bc568803316a6008c280828b1b2e13b43938af70ece085c16880091bdd10360168b65051b018c1f280b7067e103428d865f081e0ecc145828c881f00cc0168b56881b0f94174833f0112021c03b8033005e00b400883a7081e2ca456683b5081a140420a847d06ee1b047f881b102e22ae2207c077067e02241d383e505d20ecc204440d8a220a320b8c1711fe51026008865f1e320dd40f086c10a0213b428887670e4e35e42db8e4085d313f47f7428d9f921a8a145c5110a020b9c20a40b780c602dc145828d048d0b0e1fd8af4851b0b947d9428b89fa13fc1f2833f0112021c03b83ab082a0ba475940b7867e022403b802f005a02dc12383ab0cbe365c06d4247806615cc68f83411a5502de03180b705da3eca05bc3e50a02035420a80b71f6507361a08d66816f0cfc7d2802d05be0734123828b04ee3f9c05b428b805a2d72144c3bb0eb9091e1c08031005e008c1a08c59199e2ffc6a4809b0776198470c41cd867e3e940198d5904ee3f9a05bc34116c1018e0438541016e10240318341039a091c6958d9b082d091e19f8341081200bc016865f0a02103406d80870a71073605b80630682150420481cd0a8202dc0318341051210340198031005e091c7f18c5d19b23014688809b01e618540cc81e71cde09147ed8d4e848f150405b806306820a242068031005e00441238bb717b22f3c78c819903ce2f14145853516ea06f4346428b805e0d040188bcf026e026c0428023053e03845d7804b01e239842928e0f1fca14f2123c541016e018c1a0840d1a1e0cfc0428031002600441238ca918963c6404d80f318ee007c0cb81371cc21494293852b0af215b42b48125024e0b3c14581b5053e05ac070842d18360c84071837517210a2e0188ca90a6a0a8c5c8827b01c6306c1468ce303da3c5a123c541016e018c1a0840d1a1e00c4008809d048e310c78c80f318ce007c0cd80390a5615a40928127059e0b4466082c3053e0a2c29a8c1701c62e1a161c087010a00c407082c3182e0914322440d881603546994247816e018c1a0824706ca0dc42078375036a1634206804f1739103e05b80630332091c1a0833f0a6a18cc18f865d081e2e5c0de8c848cbb00440ba463d82ce090c7b38432881f103c32e4247867e091a319c1990d1916360f38199068200441b28371081a2ddc5ce8f1906f618ac5bf440d8332027400e863c85131024144833f0cbe1402144c341039b163469540638a8202dc204803300c6163468f40638a8202dc206840b005e00b406d80b70a8210342058409067e01dc019802f00c6315c5fc809b01e618cc32f8501051201ac5cd81cd1fb635120e6c02f00662fe4079809b006233340f982491cde1bec30a866b032e341c02f8c93039a1ada144c02f00662fe40188ccd1fb635140f98e6f032e0a24649465f811201dc7f64633805e00cc5fc8031199a091430a8d07010e01dc74145ab832e3ad2031c077067e02241d383650a8202dc206840b0812004478c837306ea140403186330b55197610986988b570cfc20780111e320c7c2d5463d8c7a182a2d5c46d04ea16aa319c20b03323f3a2d5c20b0d221a64353869504261aec6ba829f03ae16ac34b81a11aed103e13b8fdc80c7) (q (ReplayFast.packedGroup 6 0x16fa1d2c08d0749422e10a88d0a113127430f90830c39421e108849ca10b121481d50838c223604788508184263d3283fc2771b5941f61f48d82a0f71214722507984ea13d282fd05f07b541de2658a1ea0eb084c24e48d58c3e3c2a437c86f11aa0854416486f842608444375073892233ea838c485099e1412837c4851ce317a47384f9387220d8a2dbd0390b6e3e4a836c5a51b023f82835c207031541a61158dd49e27108c7894ecd89f2167411f84ab1d993c7e78f84e2a0cf08440df458d899e1632007c053001e4172832d0590529418e1e18936a0c310842418472a0bf0e441f94b8389762e0a82ec2970532015482c505b80a6015414c4d4b9a960fec62850598476006a82bc42702a541560f985aaa0a70f7c1ff4dd5897e3752828c0a70755413e1ef863aa09b0c241b14e1f804e387a825c3e9099a121428245b38c820fa41e085b29e5b12147f042c3890a0b0a788c421091e3c44796504988b613d2823c50f1d1941162438dc8a0873ee42834fff856a3ffa820c159047d40fe271903d8c6a147c371503b9e3a390281cc487093540de22a8451206b0e546de5033890a40c61468e40a05f05140b74f3984563ce2816c1591f793d2e2648f4aa057006c11d865ca053143c76a502782ce36362618d8c90070f841ef88029faf121c1464d8d9c82363431784ad1fad40960aa8f38a04735542735021854a147280fc4bf1dbd2e761f08b9ca03b0f0c1e38a20a037059c0b0882ca033136c21584b8a02f059c0b08834a02b164414a501382c220c2808ccb503322cf2807c4bb1d99403618483209ed30f145284a4382b2224a51fcf690485204e4ae83e10f81203e11b82bf05292016407880507be204a407c3e307c2290a3ffc80f07be0f843ff47e587be0f843f2479987c61e62407ca3f07c6203a805c4db0cb9402608f8f84a00f401c4a183e30f71401e1ef83e10f6940164a283e30f753bbe25f8eeea0070ab46c75001846e136425c4fff84e22af27fec4bf0bd1147628e84e29ff70ab47474d8b9b163e426fecf871bfa3fd27fbc1611d1d20960b3816110493fc62ce8ff09feb123c26585049fe705746c64ff1895608fa7f7c11f1f413fb61f485049fcb0cac1e28fe49fcf111c0bd88489fcb138431a860d08853f8e20d84c51b1933f6210848f19f93f7e0e280e705ad3f6e7b382429fb33ee47224f07846e136c13544e59e0e13927e9c2270a0d3f3e26284e29f9304bc20a4fbd845608fa05bc0b709f13ece06e83d69f53059c121436d80be0db210fc0b3043d3bbe77784f89f4b002437c4649823e19227d1c38708213e8615685969f33082c0ee4f97814e01aa7c5c50305a53dee0b08f089e9712fc7664f3d846e3c5279ccfd91c813cce04782ca8c8f191c32c4f31846e0b0414a4f2f8ab216ea6dac41d1b6a10c2783c22b1fb13c0e20e8f989df7135c22c4eeb823e316a76ccd5509c13b4e78283fe9d9f02341654ec989863b2275ac2a11e053abe25d84bd12c529561e383c514a93aa600487488e4300243904e99897612fc3774b77898e2dda741c0ad008939be15285089cc314342804e45899e0ab42834dd79bae3a62712c4bf1e95374e1548e411ba63a626f2ce3b1bca39020a8c151028610f270acd83081f103c3294e09855a245a2cbc5971ec937be2f485170c5e373c7ef84e29b9b3d944d74d9b88b6108c6b24d9788363d5a6cac61f0935360e2658fbc9aef107455c4d6d9e1212740ca844484d30b041344d6589ae113a505c4871415355e6e782429aab115c3174d0f820a0be2682c0cb01b5340e78489d48c9b19342704cfd8656110a670c2a913b9332622c845108be36f2661c087003533061ce841098c736045ff4c59890a37ba625c59d048131262ce8f64988711d42428c178c1e19542834b8f899e0ab45c74bff890e3cb25f9c5e91dd52f3e1388264976f0aa471246d580121b525dac2151de919ce0048672973f3b3c23a4b9d823e03a25c7c17b0b192e1e15282f8970739142734b7787863b325bac3e31f1505c6265817096d301247d04b5b87163ce2032c02100c918a600f8f2e834b07bc0d242c786f618a212ac4bb058d052e0a58254966309dc7bd4b27855a377a321c1150c8504260848ea88c17025430540038882000a350c04b009a3b4a349c6930d423b442ee8ef8961f059c0e14b038d9211ec3bd4af78282062a350c4bf009e013435084790eae2bce76c84748d431a8425f877b1db2013c02684748d432bdc579847d0eae3b1c20e86130bf22ae43504af7809a01240b381c30b1612fc27c4af38d923b1c20e86130bf22ae43474abd846e099a55cc16108611b8e242849a8d271a4c55c82110d6a11ec3718efb0dd92ae6376848515721ad40278049009a07042c18abb8c0e11d255cc47b0dc61bb47638ab78c22127a558c15d1e112aae0fc819084ab09540c74a798282063a038c0710661058e25185b709cd000e00181628ebb121c2428a308d8f136c211844e8d8302ac11241cd96c207346ac46bb9f021272346c13703e605f2330c10f01c1197625c830b0c8b10ac00d4537898614da319c4491f4516460a48dcc85d3318c0cc82e88927124c2c887a302c21eaa2c8c15902ba1eea249c78d0f36059c3c744918922023c249458d890e141c32985a30c02093c25684448aeb106c78484871e0d) (ReplayFast.packedGroup 6 0x360433f8ff50d05332e26084e10c5a36048898ccb164e1b32665c2730982138431b85f722261004665866aa227004c26086cf0dea332e1158f728dcf34742208d168ceb002439e40138dce09cc009911319960f0c1e3873d06362f3c33a9127a0d21bfa665c089010a0fcc665801304e6449c26084e10c9a18dc2fb91290cd60f841ff5129806200bc66b82491805449e5e79112a24b0a943264bcf810a2f3c15a80e0a227022404283f307ad2f3e018802f179d19d61f083df0ce93f0e004873d063a15cc3af4fc1845a0a0a665c3e519960214714c0e107ad332e1398bfb07ca1b9c00984c10cf20f84665872b04563d947b9859b07f6157c7d980e8999700c401782b5179d2fee1f482728dcf004c13986db0786022404283f307d21b9c0188033199600bc5fb864d1a46092413886cc8dcf09cc36d83e9011202141f98013078600c466b84c117f61b9c26d86cd0bc20ee40178c0297f7110429b45e18c9a09242f08062802709cc00986ef0db60fa45a647739c5200ea36ec4c10a12141412484410e16136c3c2401384e6002436e8b4d1f861db418d808900261dbe1b183d48edb0fa439e46dd81120214018802f0ece1dbc3b68bc907e61b723b6c76f00121d2425f8273006200bc18d87590ee62fec38582650ed60a943b64bfb84923d942c98d810ed6377a3b9c76f0ece02240428033005e2f845f283b31f811dbe00487490d621dbc5fd877321e3022403b8033005a0c6c1d4835697f71d9c0448077006600c418d83a9198e0edc667477380121d24358877304e21c2a3b9c2730112021403b801102f61e1422e831b07e61dac3be81730752058464c476f811201dc018802f005a004418d83a9159e2f3418e819702e62f0a3b6c4c107be388a3b5c3e90ecd1d060428ed501c11cae1f486fe8e03000406146dd806600c465883bb197109ae018802f096e12cc13546a59626110459c4575890e2fea139c2730d4914e6853815503420762229c033006200bc26d9113096e09ba139c53904e50a262118033006243c2139c72b0ede1dcc5a680090e82114c3b68487006600bc139876b08c2302c1448d6084e700243a084530eda132c2438d6d17fe0a9413987010dba15d2139c031005e09cc1324d6d8836194432986550bfe180428f8d6c88a700cc018845f08a53f5e2628fd709c54486108903a8edf40cc3b7472b8e56085489080310066114c004874108be1dcc81d84850edd448e26d8458a2431cac10a8077010e08943b691210ee63c2e26284e30c6a147c7855121842a00cc0178b4d090e34241448bdc8aeb132c2ba406581320192768c3df1da1444623d91109d5f12fc7574d7f89b235fa70cc0291c31146601385188f0714443c14f0587fe3c14284511f897a17a288ec21d0436024288dc1a103ad392672484e29e1f3c3c8864401823e0f84200511983c2077c10d81b2a22f0aa4821511585522472661c0811985437626190dca227136c22a5111884e05b421e415182a206ca604cc090a3918ee1f4863a837f068c0df4eed87ca3bb416a4ce3845a4442635c50318fd0a6e029805505352e4608a829697172e2c6718b91037631da5c5cc6b036e06f45c54c6b96fe06e4635511185520a0a1d2c0790749443e59f8cf5033232da86ec4cd21b9185662e8b651a22301430a8cd8a21b0aa416a510b9a3634cc2818d36a1ef3e4c1ed4faf89b6441c25c4e63855225aa430c8611cc6213a57fd0f715fe3ebc630419d82b20672884c1591c6d441e11c801a859300c404382c8a1ff044c06d50f7a1fe43da430c2ad055e2182882c0090d39440e1f283d4a20325fc247897ca1ff066c0ca8b12a1fb2d0c67c819919753b5e25f8ed692db0aa44b650fb9a3633d41688c4ea1f3085442150f7994a3ebc59250f5847a0c2a879c5a30ca52676261899ca1e3116c26b8454a1df09d41334dd79c6e0aa46eb4713845a08ac4b747118e260fa43884dd99bb23912876c17b1b8943ae10a8fbaa1d30aa45ff4a8f951e3bd2164c02f010a0b2413250e7842a1a72872c4570c3d242648482af12353d3610a8f4c9fc324cc10a884a881f103c7f042b9856e0ae2871c4851b9143861c98356a1bf131c39e50dd8996298286dc07b00f20b2a86cc90302ce259a86bc41d08e143561f28b26a1a707ec16550d1898e1472867c2ad05a50936242824c9b2b17fc6ca50cd82ba42f24cec4cd099e2672865cfb70a0d37a626b850d1bd143262868f76a18f143475250c5855a18fc5ff4399873e0e64048452387ca148a5bbc4bb16ed430e26484e28c8b08a46ea442988521912860c40f1e593fce20e8ff28c9b130c3264ec99c723b2432945e18bc218b285fc4bd02ce02da6dac485097a17a42d28db50c3e181c24e81b7214d146e0f2851a9eeb3dd430e4fd9855a12147ec5015846e405455e50bd842a1aec79150bb8bf23c2285cc4d7166142de2428505216b15bc79150b3841e3ee2858c215093942be2dd8328a15b12142668e70a157085473e50a9964e37666ec8fbc982f305c853c41d08e5429624284729ecf05847b350a382b2226a850d08d09453d9e7de8f671e45427e6b48f229cfb39f4251509d842635e484dd08d05a542667c084a29eab152420e8f549e1f3c3c12050978842134c241909582f61112849c2f10679424625e8db4a11f081c7cf508d8a3e)))) (q (q (ReplayFast.packedGroup 6 0x2fea0fdc37300b2004432f831d1839003e1fa82cf012e2ee405e8c0301de0dcc27f8511022e10541c580e701c6012405983a706260d3c1a3800f1ab614ac2b4812701ea0aec02981fb01a20b7c5f842bb859e15a409380f505760b7c35142bb85762e9a0fdc2f701b607ec758400f801e2b845668053005e03443c1400f8a22045c20a838b01660fd400781fb05be2b7402982b39d62036a007c117059e0bdc17d800f0cc20344560400f801e0acc042810f20b90bee0688aca856702cc1c58e7701ea049c2b385690b8a0acc0f181f31d0200bc56242b380560f94039837b07060acc1e884bb20d90ace57283d316b102f660180ef06e6144408b84150716039c04b8bb900920b3c1fa8027017a03cc1888053021e03841e9827b01b609c409385670ad6158c29485c505f6356c56c831d07420d1c62d82df1cee0acc5c38b4b16b22c641bd81f30a790ace58a8b4703e609241594c5b80a613fc02c82f9057204340088c1d82e6075c23f4ad98a2210541e9802706e613fc1c5804907ea0cd41d380b305f2043456c8b87165e2d64591837b03ca14f25c3c3b707952b665a983d118b6391a56bc4ff074e17340598b86862303cc05e80e3012e332c09385670a5217146ad83cb076e2b84123c347066903be6018511022e10541c580e3012e2ee416783f51daa198428080ef07420d1c1888ccb048e2ab42b385290b8a356c1e583b715c10c4633080e3012e034415d852b1b310aee08982cf0ad2049c07a80cb183a0aec7af8eb0848f0b3c07180971582356c2958569024e03d456b8ba681df144404b8bb901c6045c20a8ed50cc2140460182cf07ea091c6ad852b0ad2049c07780f501e62b5c60e8511082a198406d802f0196097c13182bb1ebe12e41cc831095af0b64351c0d11751091e3518511012e2ee40718117082a3b543308dbf0a020b3c1fa8ae51a9603d409385670b8a0f2c2638da9048e2b6c0dc81bd15b2397456b4dbb86020dec1974da9919236a44554247848e2b726d4cf451c75352e56f82d915b91a8e2888bb9022e105476a850107ea19840718059022e0b3c6a586a301a2332a6a5c097022e0b3c1e885c50bd6159c2958aad024e03d46a580d11b332b746adc01d0075352e06d82d91751332e04b8ae5175e00740798773024d316e26484c71305315603c808d074d313e1c3904c98470d641ea4c03822e144420b4bfb91ce017c50c428384620a0a0bac01b063205d25e7c01921e92f2e0798e5101812ee608b8511172f364420b4b4d9ad23f523b6ccb10492345a3b5c50d082d1d866a58d4883ff108c71f4149829207fc0c5438f81563932186c38f061a0cf2395cbff042a3ee20fec1fd1cd23662388c20703211b761f78fa307a91a8e5cb8c4f0d1b038c3308c228cff082c251465b87863b222f0c4c5091e1412188c3d707b60c447c945b1890a3654791459b890e3c242ad85ff054a187c7c142bd89363e04217412b82560af4179457f8c1a19522adcbff0ade3c2213ec4bb07c62fca09ec27d027a15fc72b4539883a180c307853908610fde25e8f54877311046924369829a063a0a5c14b067a424c00c825d031d0b8e1bd830106590b761a38e9c84e70b8c16e850081d332dc1248d1a818f0584219402382c23f12009c273011202141f98033006200bc1eb80c7169a008c26680130dde0f0c6ad8cd718060ee42f086cd0cd22f3c6d48eeb0d9d004e5a683d506b20f5c009827301d21a245a68e9904e60f841fb83c10e920c6c1b4875887ef2d341398d3301aa316c7f48dd5179e08ac38540e9899a0f5c06e8085006600c401783c31ab6335c60183b90bc203a42ad80e104f63dcc326822f03e603fc75d85b1056503a601883d7010a00bc070866b046e44941374023969a09cc00987670cf2130c36d83d701ba00c401783e101d21c9c08f8b9d1f42008c2ab86ff04523604737826e81d32f3c89340c7811202141f983d701ba09cc00983e90db603a406383f70ece130c2ad87270cb63dca2adc55b17390fde13983e9005e00b459883f71b521bfc13a80da87ef0fa43938fa1023e19e2074c27307d2022404283f307ae03741fb83fb0b361c9c5e786ff0cf23d946e880e88cb709cc1f48031045608b437f8fff0e21166e1fb83e907ae037433c901f1739008e12086790b36157c5ce4013802636a41398023169a00bc01680db09d60024878876c8047008c00982730cb60f0c39382730046196c1e186db0cf2047c7e18fa10ec2136c37f465b802609cc7f48013004636a43b3827301120214019802f0ed60fcc5dc83b718a90f9e7db910c8047004c011865b011202141f98b4d04e60f9c0198031005e356c66b8c030dba195c2fb84010d11196e009802307ce09cc043808517f61d9c26c82cb0e560ab468d84eb1a9d0f9e139873707ce2d32011c013004619fc13983e787d21c9a011c2730cfe008c08f8273018f0fa433c40238cfe09cc66584c109c218bc2ac865b04e6130427086390b860b5c10a802307ce1a8a011c27309c218e42e182d7042e085416a81e9020600240198031005e008c03985470a8a36ec2e78dff1ee63b64115822f0d1a0fa42db80c706622f2a32dcecb0cb5332e33f827307d21b6a341c3df0bd119fe1398013098213843168d811996136c33f8d830e6119fe26084e10c6e17dc20084db0c5a) (q (ReplayFast.packedGroup 6 0x2abe02a8053046e3702556caad15962abc0db8ab4959706e40dd8afc95830abc711412581c6049203fc08300fe0fca559c05500a62aca14cc05500a60a7c14c4ab3853a0a62556cab315f606f458e4a43844a075a4bec485224123de1f185e891833e446c586050956312a453c51307e6136479947db853e006c0d590648f5b0d7c1f783d48d470f7c1f187da8d1b077c052806a85270a4c25c465f8552432c88645ed87c217a20c0c137032e06022e9c84312ae057445845cda036290c47b45c582c21e822a7c54f1115163e256823e8ad7171c2f345679cfe0b8a0bfc1e702fd15961ba806a8ac7136c1374555845a068c1434539a16a3c02298c4d32129107e21084831e3d0676721819c879b17b42c94333841614e2193c15d1e450c461028f9e85f70f6c33083d485db06ac6e042e582c2363216fc47b08790b760878b9085b7441c80542cd859a3ed458542cd859a06640cb8c7a859b31a40cd8caa858f065458d40c3828205ca030c0c303360b6a005c3971c5d00160de8099001600142b885330ada0184032816b07c6107c7ab42bb890e132c6e4428f93720abc4be40038706000a12ec3890675092e7db8f8483f71044058841482eb227c4258167106904a60ac815d12c503be077891302b22302077c16102ba229a06fc1991711030e00f82ba801f003c28881170496105476a82e4817b06440c6825d0299003e16e828f058e092c16783f5001e025c09485650a66155407781170a22105c20a838b177213fc1b980bd05fa0be4176827b056a0adc1d382fb059a3a1c16f80df02ea0a440fd80c285bf2f64563834117a90b361b9838b074e09ec2aa809705be0b340ba80df178a2b0c1a08bc085f710ec74a42df8a6601640eb82fb064210dc75f82df00c21eb400e848516190bee02c81d7063211fa00bc01706410bb6288841505cb19841ed42df80b22e2c585834119250b7616381170a220cd420b428f858e045c2888417066a025c16783f5001e04a42b385291ab60b1c2e280ef17720b7421682df09be11b414742df801e0b1c077811717720b7a16ec097059e0fd400781290ace14a46ad82c70b8a03bc08b8bb905ba0b7e06d82770ff90b7606d82710f8e1ecc3fb84c90a220fd4271828f0c5e10dc2ca8ed51c761f5a163c2cf07ea003c04b81290ace171429480ef022e144420b8bb9067e0d3c1a38d5b051f2b545b28b8716ad092e08b851103ca105a077c511022e105c06880ef03cb0dc462740ef8a221054089802f1ebe0f6c3c1829d01c1030e0108e8716aa0182007c0c31772038c007833f1806045c28882cf07ea10541c580ef049609ec14e8ed5056e0ad417e83730cbe03440ba8053021a0a3c15c83d3066a07ec16e81e515aa10dc190830b09d611b20f2c3e5054a039c04b82cf155a159c2b285cb0b8a14c42e981e516562c74594837b06020b1c1db8333166a10fc75041e585be0edc59081b903ca3c5c72b8b01026a10ec0b942df8b9a0f3216ec09715a22d4c5ac8b2f1646009c079837b0372146c09a813b03162c620fdc0d1067e025c02c82dd024e03cc0fd8437180a0d045fc42dd803a025c02c85670aca14a42e98039067e3afc0fd843708760b74683819b19250b761a08d6319d60b1c6b741fb864211fc00c817303ad05d6068833f06e60e2c04b83f502ea009c07981270ace158c29482dd1c1a07ea16ec37307162b6c627849515c60bb4575424b8a22300c0078bb901c6030c08b84150cc2092c16c82dd15ba038c3468341183d0b6e2c782188497144408b84150cc2300c007833f012e2ee407180c3071603bc16783f50a020bf41b980d102ea03cc09385670a52171419a81fb15c22b9417283b7086e0f3426f846c83f70cfc00e81fb05ca0d0421b83270642006478c41fb803a00e460c82df0332384c60a4175867e07ec1838ec3176103be16d80bc8187003c6018bb9022e144406182f705e60a7420a8661071602cc19f80e3022e0cd406d8113019635fc60f82e51fba0e9a061c511022e105428881171806003c19f838b01de0be414e86610a22045c601800f067e2ee4071838b01de0be4150800901ce0b3c1fa82fb02ea0c64061824b01a20a8427f8311084e10f47168dbd15c22eac60c8c2505163052125c3f5059e2ee407180e7001e300c288833f071603bc08b82f905420bec0ba80c301a2300c007833f01c6025c5dc82cf07ea092c2b38127155a0e8607a8ba8849710e418c85291d220b7a061c09706460b9421c80d103f6030c0798001024e159c294854d0b8a0c9c1a083b715be03141e6824b1c8d0c9e5728c1b05763042188cf5f003505d6004833f012e0b3c1908019002e0c1c0ba827701a207ec07981270ace14a416f846d05c90bee601800f067e2ee4071838b062a0c7c13b846d05ca36f461642e598660d0457440c3812e01240fd802701e6049c2b385690a52153406182df076e0c9c6138c1b03d201ca16fcae1181e306400e82bb833600e20fdcac1175e0d045d540ef85ca02f628083731d55003e07784ff1806144408b841501ce038c04b8bb907ea02f400782fd01a207ec5608baf1ab614ac2f583d105760d3c5d842bb86e60e2c1f28ad683f7045c28880ef09fe003c17e82f9082a04541528c0306e60f94073805900a6038408682b704ee07ec1cd82bb08f63a540eb42bb8b9a) (ReplayFast.packedGroup 6 0x1e6641a821310e911ce0a0831d02e5107e1c18b2087433acc0478d8883db138c3178611116e06dc239413b898a107a07fc3df0f3103ee09d81ed034d032603e80c881e303c407c80f301fe3032078c3a101e203ec5d943a187422e926c7c079011a0eaa69ec29d05292d565aa8044877334f41dc8cba9b1302cc1d5419f9c86067a6b6cb9d07c23b7a323c64717fd358e1d983b517d5114625a84b708a1356e10a8ff69a9713242064ce1897637ba66ec2a9199533667d08f65022e164c20a8d8121a9332e28a82d4999312147ad47c589be09e23e1c7c305520abc3e249c5812a3a5a483c2ad0552241a3ecc9c507c21f62660c9d907c21f82636c22d18c7058484f4c4583ae3d0c166465f823e197a61ac2af1bbd0d0e27086350ba20d0a092c0f1024930762658c1c984b03cc0624ac1899a3fb255ec36105f50b1e0cd82c692d314447e4496580a239e24b0c0951ab504ae138812a92b714346604565814e15924a9c2a12231252625f8ecc927f131c7f2493189ae33221bcc3df06d50cd66d8833506f121261a38e64824b025c09247bf83f23caa2a2c02701fe15121bbc38706ed195e28684108c9b369c6954571840a064229bc4bb0a9217a4301862f09c612a421744098af60a1a202c3e91e0906263df8405126215c44ad811f0312212410a84088313254c0c484058ae2256c4a98537078610144b44537880a25a44a984cd09c218bc25d85e90ae214dc4ad440592a613342b8895b07d209dc326893f20fe101432b492386b2440a141cfb305051bb62438f5a8dd70fa4560465b9bf60d5a0c4c9310ae2256c1e183c112d2062449f440588be3dfa064c07907e5018e4a980c9127e10144b4857112b60f0c03186370bee0ffc1ef831b12911016064893f080a24c483f850f184a195e23089651092316c4b04405819224fc4a98189880a062432844058ae2256c83e8e3912ca3824200c27500c906262b8831b200e0c7463140c98ae2254c4ad86eb0dda0f0420289690c9a24c406486570bee10043df40c9926215c44ad907d1c72248c4b282a51c12135c13a8abd019206241f9884900fa0e2c10a822519e519362b8895b0a1e193432b907d184a2592326c57112b60f042fb83ff0a6f0f843df44058782196c0318537075a18dc245848d07c217dc0b18405013e1934705424b823e092a48bc18702a515c62b88969186a35fc48b4c35909231142b88969186a0f9486390eb1261318e88f8960988b15c44b48c3507ca130426c84d7122e254c4b28d83090e194c3008c45127e0cac7f34c45986a0f942b8896909ae25946c186530c02121c2488c4512a6136448b84c1109205ec62d844712c2118460583b71add316e2438d6d1b05313e26682a91caa3edc2844c4b8bfe10642174c458ae225a461a811317e735fc06548b79e3a138a2b8c4bb17e6390431a851f094615c449885111092084445b82a10f7e0f8c6c38948986b30d42868969098614444988849042a3bca61ec2371e2530d62088c2783ca0f52612c4d71d492e3e23e8eda8ae30854424406588be36aa014c45b1ef9008649e892512162e3c41e400d890a121c53b4005832a04dc01481bd004201242b880050a6615b40068e8700ca05a41178c1f87c6375260ec421091e1112326c0f701ea193260dc05f07c636240e246bb84221aea0b8c41b1b0615fc0b84bb1890a36547c84b6f9eea126a15ec487057915ee026857a95f72ec457d8b6e983308548674c159fb63c22608c3e10f49303e21b8466980b318c2fe48d58bfe2352601c3df1de92fee08f8e7c97b3058405b4bd58c42180429840b7897e02da5e8c16708ad2f160b0882a9247254c4988923177b0aa471c4bb984aa3aa25dbc44b0e212ec602c8afb177a06f45e842f185e236f2051c0a300d92ebe2888ed48ad71214853432d87020fec1d9832d0ad60f2a578c08d1e6d14fe027853e8a8300942a04aef88e63d641404aed814601aa4bbc96d12ed28fe0b08a3e95632ac45768af1032e30f2576c19b032a2bba558cc3715da066461a46bb890e1aec5584bab897e363a134ccdd1942065c5b540c9819208dc1344ba987c613e25c9c3e30a2d2e3614f81d89703426c24e41bb83762e4c5c081b717192e9e27d84ff05e92e4623e83a6857b106c15e4b8b9b6640b25c4ccd9049230125b8c251076a377a5b6c19b06892d6608a83f284cf12dc259826683772d6467281bb18f52d660de81b918d9071e05281c71e4d2d5603d818a96a70e1c1a78376830305246f981de807b060400f803c969705340c64633860e18ca5a3c34b1d212cbe11c90189657026c01d4b23829e06ca1d2c37107492c862a985cf06612c7608880ca961b050478c403d9c0200f24dbc0f503d214f24bdcee31f8118ce1a4863292e73384504497192e225ec15789b692e30ab41548970851f0a3c15682a912e525e64bc82af13692bee57d81bb036e2dc257dcb6d03722efa575c0f3076e03121cac39506792ba67a18f4103bd10261f0840895cb322465d81971685037e5c980df157d2b8e6228af895c30aa4156896e95bf0ab47314add907620944384adb897e2dd256cc4cd20ed2b5e1548d8e8497092c5934ad1897a3c0a227c4b5096e113a324c3e10c912b361168f0e8a7f0dec29f4acb88f636fa13fce370b2a16ec6eb8bb704fe0b4a14dc2370535))) (q (ReplayFast.packedGroup 6 0x1dc11180630006144417e826f0e161adc14684790e0e36547f98702851b1c2c13e86fa84df09c4001406380c60f944b4800280c7000c288812f1eee25a413790c30c5e18b42ca8d81099241c47b2806284df1bbc3ac86630d110836001802f005a04bc06d4203832e2f1a042c48320e9000e001808504ea0834101826f0d621a9c2b986aa84df00440018085040605cc1068275010e01dc018802d044a11941664269898a19a2101c31d04050836101808509b6083422e8fac841b000c042820d04ea0a34134877d0d4e085428e84c70ebd09a61468269042a09a40018085041a09d4146826f0dde058416985bb051317fc2ca858f157109be1468269041a0b9486886da84d3000c04282750d62083412a84850d590836042828d006200bc1528563046e08341548696841b0a3410a8031010a136c019802f054a158c25b84590902000c13a82690dde083436d426980620214019802f054a158c00880030406114c22e8173010e01dc1128237045209d4146826902c208fc6398bbf18ee16741db86391c821d9a134c2a90e2d083626388b68407000c042827500120a340198031005e1a7436a820302c21d0c10684db084611642408bb9054a158c11b82a90e1d0836001808504ea3aa4004869d0daa080c235800902c21d0c0ac86bf08f605541468031005e00b416382df1fd612dc259874504de131481042038006021436a82751d52002434e8011041a0a243a28fcf098a18bc31a85950c1a08fc71b84ad04521c3c134816f0592110c10184448593123c3a3420380121d147548089005e11042078bb9054a350439e82030776302a134c089010e00cc018802d192631a4220849904d10a2600484db1f5a0b943a1420d851a000c04286d504ea3aa4004869d08d6085426d820d047e167431c90df09c50836018802f045212ac6044085841a002404287490df21b54004869d051a004439e82c902aa05cc7de82890b321d142bb82151ae10b26004869d051a021c03b8033006200bc11282150ce605843a1828905921d12339c031005e2efc747824918bd19a624188b68b2f30345f7420d863a08342cb800304f2432400944138456352a106c20d0ce612f41468669042a104c34f86630d2119a6251861f0b2a3d9433486d707c63bd2339c67d0dc21d4c331c22b183d191e20d8a3e8b2f03540014413842a198a164c17b178e329c1db8ca8841b083413c8002841b004c6f487050d2a1bfc0438077044a3f340448087006600bc2438497041902163e28003851a000c25d8413006200bc01680db022e02141648265054a0c6c33c82d50d9e1d32164c0850db600b401780db022e0a347d086fe810b0b24016802f01b6045c1468003006202143668265054a332a164c003098e00b4017841301b6045c01882c904ca131c18e840d09c612b4115862f1f2a1c0a164c28d054a3922001c003005e00b406d81170ece000c377828d010a2b3438582c90e39103e220840e859300c401782651e0e0a943238784810b0a340438085048a0ab416582c881d303a45f24413851a0024018802f0826099415286990ce61d0c08b86d505aa16ec2ca8597048519ce00184130d3200bc0188265054a3aa425d811700120a3418f86730e760b54367c8f70b751a66017802d01b5165e0b091048827002437c828d005e00b420982a501b61b5408b85968827002439e828d055a0b26017841317be0edc68d4003800609ac80082c880071a64001828d00121b3c72286550a3e439c24e46cf890a1d1a209c033006200bc209469980063e9229bc4d709e5000e29b845f010e022424b8077044a000c3828695090e3f3467d4003851a14dc22f8087010a0b2c044849700ee089419f82ad000508365ee8d09076e344a001c033006200b46768d1d1a2e2cdc6578215041a085c00144138eda2faa146c721051a021c03b8031005a004420987370a6e118434c82250cdf05cc57f45379b86004a209c4130e620a340438077006200bc0168699044a3f3c57f862f0c5a05542ca8d810a6e1bd413282a517fd14de7de86ce8827104c146808700ee00c40168699044a43f2209c08700ee004422e8699044a05cc1468031005a2bfa146c013082614dc39b84c3051a1204337428d851a1382391c19b163119be018802d0d3219bc81d8b670332336a337c4850e6515d66068bec8a6f1c840448087006600bc6f48731092e132c24387271abe301c1dd8d991add104e3908089010e00cc017872708261cdc6f48da90e62125c1d983b50ae9104e3938537099a01dc019802f09c618b46c0866f07660ed45fc83d501aa2d4c209466f9e5a1cca29bc66f0e420f946d4873706360c74391872f07c614da6d4c7270e4202240438de90e62125c24384cd006600bc6cc8d61076e302a6ccc4610e5e316c34c4d97897a365a6cac4c709921bfa227c4b7096a1154847844e9afb08c411689109a9b13646be46e9884e050421e45d38dd2435a2e6c5cd0ba52d562378cf0961b2e5404c8cf28d8f162c0df447388e6011403e8e0d08e60114363807d1ce51b1e0a0847316aa011403d8f3b161a1b1a20fc237097103161db841f0189350e0258e1e86630e0c1984d41853e0a52606cc0d07760ed46a04c0d9a860edc6a64bd380560e0c7104bb387662f825d2c10702651b1e0a086c702e52c8667783b717a5) (q (ReplayFast.packedGroup 6 0x220c14187268d471a8c3ec479997aa1e625cbc4250971290e02a805100ea020452146d78dae3aca051c0a31de2105a06cc0d9172d28fe51f8b4e962b0ba458a819516512f5610a8bd48cd319a47914305860a2f4a5eac21111b92f2e3c683e110592ee610a8bfa8f4f1dcc80783df0f4d2e2604680e096e3207c1f08a6e96cf1ebc1f088fa96cb20641f08a6896c742ec28b465ba1c2196a5aac81d07c62932570caed1f2e105a4bccae112f1064e047819296a70dcc23f4b3ba1fe3412535cebf1d5926ce0478ece92ef29ac71c8a5e92db25dc157896d13651a3634681d8963f29b41f48a60963b14342794b19a0be0f5a155c2ab19452bee73a8d8895cb105c20a80b307160e9a571c1f91f3d2b7e02f81c495632d9462e8ba11d4630ca556c3e910f118566a78b890c2929061f1911e947f2b541248b1a8027004c2a34993932634aa29bc50f0a6d1c8e3918fcb160e066463b472399521c8c6334a13812e381a155ca1303320aaa509ccdf16aa33ea17bc73b05ed174e2e98f2293ef0e2c20a40df95c6003c06f49c781663ae24dbc48516dd11be6988d2908de339a4c9cb3d0682347a03bce1d00ed234e05883a8914f2f5424d47eb8d2e229c1f187e719fa1faa453c9f313ca33f44fb4883938e0f8c3ee48278f7e0c241ed48259e2a0b6a3cec8250f3a40cc3e88f7107c60c7c4c948258f3a40cc4d3881589860624720862f0bfe3ba4206481187c23dc2034ce3300d2200e1cf8416811311f4044479d8f3a104c0c447f5855e2ffa3f8c05500a23d4a3edc7850f3d1f5e1f18f608fab015402881de8f93055479c47c587be391a3cec79d0992138c3168d8120f50aae59d8b4508de2c7a128cf9b1d7a078205fc2ab017e09423cec79d0992138c31784bb0b2a1f1447b8f650f611f1618f8f65124d1e7626484e30c5e16546c5879c8f7f43dc1eb479d9eca24b23cac2151ca91e160b08fbc8f070844469477d833233b23b9c3e117051db64128add02ba22a23b3c3df1ec11d7e25f88f68eb3132c62d47539ebe1a7a12fc25f16391d362668b708a7f00ac29f4541813a15023a4c09f136d00f60cb803c8e8f04544534061813a018209ec1ef0279114e14c84528d7f0bec1b1808d01c21afa1c6c38d074d1c5e401871707c629023a2c6d71c611d0e40383e3146d1d0640b83e3148d1cf627d84fd03b11cee58e80da8e6f1444725473386b211d2398c99f07c21f3a397c79b07c62212393c99107c61f3a228c4b51f3e1142390c2ad106d1c7638e83e107c6263a07fc0ff11060f843ca42b9853a0ae238ec7c907be1f3238bc80310211c3e3ce83e3110d1c2e40a83e314891c1e470870582b221da381c3e3142d1b6e796892308e90e6e7a186da82630e6c09882a105f11bfe2118fab0df70c1c81b46d586321b5231fc3df0c7e2b0237cc2371e211bd64918f868ddf023c19e46e180f601aa36dc18d03f2076236bc07b011e0ea236ac42308851b3e49082a912551b3603581dc884f109c00d40b580de02d2363c30900351afe1eb839105f51ade80e8a288b2316447ff42c189260f842e642bf857e0b0404846b1862a006a356c3f3021e0f6a355c17303b11a9e08a80908d3f0c4c00d469d86022f4a34cc1a11a811a5e3f183e313c91a561058ef28d23285c344c3e30ff5103e51483df142d0ae615c840e8cfb390431a851f0dc628b233ccf65031119be33789c3131a0a0c2c9823104822502141c2af1b02169c6ef83e5050519ce1b8900c8cdf19cc33786731bca242a33ac0dd1dc119ce4b58413123919be1578e410c4a18bc1f285a91f6638d2044c485011119ae56f897515be0abc4d846698bfa181c853465d842a21da2c7c7e307c227a22c6c7c707c226122bbc7d707c226fa2b1c56307c60f8450945638fea0f7c3f8454380f63ada25bc83d02ce209a24cce8503b1123e2638e46814b0294036400180023782241c0010f7d0b6e00082da88530004214445d8002386a229c0010fb5110e0008fae884b0004212440f800241921cdc00122390ae600082b8873300041cc43338002441a173c00120b10b66000902a8593000432e42c780023e3a153c0011cf50a360008f1a84df00043c1426b80021f52111c0010a8502460008090841b00041cd401b8002006a0e8c0dd1ad906be08f8fd0824f11f475a4087810e3c8a078c2a70c91022628f83330939021e363860480ef0e5c1f9406388d610f2018c329211a41d2009c5d706b9000e0598e76800300040018277041a004a000c001006100ce288812f05ed00c6358800300260834138869108261a52017c3e506fd00266908cb7088234da000c0011d52000433a8001098e004c001820d04e2002436a8ff90df100b664e8b63032e335a000c001002500460bd858c8003000c00082710002000c2888031005a004401982a10a0211ec017866e8067021c03b8031005a0044111816f15fd00be1358089010e00cc018802d03a21254572912308c90006031866b00c60004017870b00060a8428886cd05ca140423d8702805f09bc1064001810e01dc018802d0446368c57f8031005a021c03b82231b460a340348063000614441fa833f005e00442808ed50e820b9c16c81af156203c41638003059e00bc0168aad15f6026c5e5812700021dca163c00304e21ada146c28d025e000a146c4ff010e) (ReplayFast.packedGroup 6 0x2422c8ce410c5e16540c485910cea19ec3c28f7107c2225a33dc811134519d60f682a107da18de23e8d928b231f440c48e410c5e16543ed41ed9c8218d428f86e303da39043178595031223143c2883283db390431785ff204e062420e8f23098612140f644838bfe3c8c0c443ed827e0554720862f0bfe10ca09fc591006e0fb47b88483146e00bc4fa89450ea23904317862d0c6e18446c08883027e291a1f6c591006e19fc2418f7107c619ec40388171c8219d4317862d04f618446c0813f8d2a0f941f683eb07aa0d6484284850db6085c1098471027e146a34acf5f1fea1c2c348cb2f0d073cf400d467f805e00dc2c8827d0fd119d63168d810c5e16a43dd87dd19c619d46f3459f9b02167c3a646378c5e165471d462582f6257a2f0c4890889174659787528b23164424181b30ba2409c2f08aaf046e20942b988c11495178617288288ba3130c6c581888b23120c0d982371ee20f8c2b985411036390426d862f189612e22a0c4c31b15120e017879c8857121c49f4427928e0f8c3de44079b222cea11cc42b0471101626686ea826301d409840f981f2350a1d6c4cd08090e060b08f3886ff08ac116884c868b084460d402f805e0d147b8838101fd0d1626180370ffe391a017c5111c8218d428f802f054204bc4b483e50c4a0a9433f82f885d70b741f9429b9c8218d428f86e3031100be017829b204e0d141758828868b409c1a2827d0f190d1681382ea853700bc14d8e410c5e17fc1a28f79107d0d16720862f0bfe29047bc878e85370bac410402f805e00dc14d83ad09b6390431785950986391c39790052212220c1a1c5911e190a6e01b802f0536390431785950b0a130c723872f200a056488488831e1a0684833429b9c8218d428f903911f900be017803709760a6c1a18e410c5e0d1441688290ece208a1a1c037005e0a6c720862f0bfe3de401b802f05360d0c17288ac868700dc017829b09861f142e68d8d11610a6e1a18e410c5e165414d837f11d50a6e720862f0b2a130c3e285cd12ae3ef44cf402f853600dc2618e41005e18bc31685ff1ee21f64219842f092612b41f1840d107d0a6e14d8e410c5e17fc01b8f79005e2f5214dc03705d60eb2017c969005e0a6a1d6c8eb04fa1eaa1cdc21103890d16813834510850d0e449834311090e067b882e5200d0dfe4a2902d13210bae1728f710f460f8c456429b92d21cdc1c5812f0a220a7455982f915ca02cc73382a7052a04ae11d869e806f00dc095826788460c6410ecf5f088506160c2839a843727dc20b4151884e12e2095c31d0256130c10d903f02a1086e26184e30c6a147c3718f710d220f8c1e2880a82a328ec1e28a1682570c7410d8037098604ac273862f0c2218b46c086350a3e18345c1821d0fd60544126c6f50bc105463168d810c5e184436d8c59049a05440d082a5042608dc6a088ec843b40e4525421b89ce18d428f8b8307c616dc24d84851035076652a86b682a318bc2ca89c91c76251a095c31d00c7018c01b84df025611ec150821d00d60e040a88ae908d60ad416f827104cd06ce17d83090d7d04ae09580631cce39d418c829a8257018c28880371e92271c73a8411082e120c17082eb019a0992031c03709be018c23d82a103b20dfc0d94063806e04ac26f8bed04e208dc789806282a311ec10d81df070211ac0a8438188f60a840ef837f80aa1b5214dc3f30edd08e611c8916836711ec15081d9053606ca030c1e900c10a6e14d84b308d60b7a031c29d056a40545d384b300c506ce235911103650a6e14e829b046e2e5a1a2c683107d0d0e1ef8f70814b12145144059a07e062201bc31d06fe01646b984c909c618bc2ca8f65006d0166052847b0f3a0a84346814906fe0e8c5f784e70c6a17441a1805913020d140b1819b033231921a1c4e70c5e176c052847b0f3a0a841bf80590e3a1e9a02cc03706fe01642b18f4a80b300dc273862f0c6a17442ca8bef09923ef45b68ef2806f1e7405282a106fe401c01b890d1222242c6bd83c70f5100de1bf8939014a11ec3ce82a10d1a05241bf83a30f9a132427186370bee18d42e8900717de016436c8935075a0d0c203834501ee0e0401b81630a82066c6324059814a0dfc26490070f3a11ec271862f0bb60a8434a80588f9b1324271837f200e02943ce82a112861ea631785db08f61e9e0b1820b00b3078402c836e814b0dfc3d387d7041612ec05283c70ac63bd2052c37f07462fbc3d387d7014a082c47487a9117e263c3e6815900be2df23d4c4c909c618bc2ca902d0f5123a67b789108f4f0dfc5f787a706fe2fea3ebcbef06fe2ffc3d389490f531ea41e385631ec222ea3d4c7a9117e1f5c474494986fe0e8c108815918e91e9e273862f0b2a252460387a71705301e3d488bf11d20f8c7a54bff8976401c5fd8ef5042222ac1e388b08f4f1c7426487a692930564816871d12912fee8038b8297df0dfc07f8b831ec2215c1e38850967f321459f819b19e90dfe18e879d0e6e25a41c583a701660f94097851117de0a741bf82f897df1e7439b8c5517db03844134beb81c22c6249cc939078e418a5f2c96d0cd60cac14749539f363af40eb4939929a0f1449c436d87c60db20c2cf43030a1262370c1ab0d190ae610a82688367254c37081b2835b06b415c4bd59c8218b42618e470fb3))))) (q (q (q (ReplayFast.packedGroup 6 0x8440ae80868bef1964780459189b243ba26ec113061d118e1098ffa846305dc1108c7a83b7136421187c5097103960ac90e480cf03d429e403380660c7c11840338066283403389ad055a118a033c59109ba076c00680e513c208dc118847d053e00cc5068d41101e3cc4152869521ba019c7cc90428b2303944f081db053e08c46c380330a2508c61188a7716aa16943038d8101ca27840198a0d20f626b411b848503b643747808505054a0f946a083d503421cca107c31508a5076e40e81db120600cc506821312ce083c53990d91aae161c2de8fde841f076c18f8b5483b7228c0198a0d103a240c107896702b212fc60d8a4d063e076a26ec1a114e6228c0198a0d14ee003410a8ab70ad503960198a0d0552259c25f881d115a38ec56685930b4e3f0407284f88067259c0198a4d103a1d7c30f800d093500ce019847d12ce207425f82a1126e00347ad4463899e29dc0068dc71e0100ce00689030066207453683e111461f44118c4bf12cd076e5398db514ed00ce1188a7321b200cc2c8831b08c6003424884dd03b632822c8c231036611fc5d7439ba05a05642cc82ef073508c62fb85910bee27844818b55046229da2fbc90312ce12fc2888033135a0a747458b550a2e373c81688a28463259c25f8033135a08c479f403392ce12fc4748b551b6617dc481803313c2259c11688e08bef09c447482a112ce12fc5aa87870c8217dc1378a6d128a0c745198a6107821ada4a2c96711d22d545398bd9114524fe0ac9066926f0f846c98a6c91d3259c53b84850066207425f90dd0b2229b458f83e11ce100ce13888e9098229dc15a829d00662c7c87148e99e1a3d0c7ff48e1a082228a391c893111a1c8c449879b07c219447fe88448e47412c44e4705855a21422cbcd490e0a2d22101c2030e4515d62cb857490ef0fa47698ac08d4f0e2c35347f39256084c4584705868234fa0bacd83149904a60ba87050252405c45c473f9cce343a383c22d046220da382c89f025224022c4c4bb0b11197626b90488b1313e47f88e4689e3135c23343e787d2018a1a2c4d709e1093e267824f21e6377a103c42308b6135c81b8af7011e081c6de8d9a836f0f9c5de419d890e28ca031c063126d04ee108817b033a40b2031c7f30b12287425f887700c623840ac8345063e2842031c063143e04ec4f381b70a1e3f5c51141b78276279c15085890eee287209dc063143e121c0318a1f02760a943958876827704ec6ec89830e7e26f411b8a2100c6287c56c81b70caa14141f2865d0c3e18446118f868cbb018c81c8a1e836f018c50f860f0a3e418483a81a11a82238209dc65d036e1cfc4de8589143a12fc38288e108f60a7c5108063143e108456c9061027618643078a231e9e170c32a82d70a0a39841fc8a1a836f1cfc4de806315b2162450e81a1036e410c15282ad130608dc6a08706836f06840aa820b036e238423d8b8c8e7f018c56c82a911d2141c311c8ad0cb1018e49b8063143a162643b81610b622882240c211037d018e031873f0da9018e0318481130616244708877042224dc81686230b3116264c1858908b6288c861862f0b2a24fc0aa8fbd126d24fe2c4845b0fb2288a2c4c9830846018c16f911102aa24dc79c8a2309ae41ac37f42f1842a3fea031c87705e2279c51089370b12260c0318f671439018e4c1893f144624dc3e4831f00c524fe287893989ae116c277458993ce24dc2428589143a00a48188a228b1305846bb86690c0a06842ce8f0d1c6e26f2178ca21042a421451184d7090a085449b82cf093a187c30e86270bfe36042e18d771c8a395450e8983137a366c22d823705e2213468a41bf82b206fc2c49108922f0ab4859907a91d7436c75348e9890a2882462c7eb1189235e25e84bf12752316438821111ad22fe0548d9c915b167471d4897a22a2492441cd0716ae066466641b183ce06540d84005826e00140ca817e8dd71bac56e892d02b2235a0efc1df03c207de0fb86c08f5313f427d82211c9e0a9c0ef44b78f5212da2b7c56f1b0509fe10a827e90db144474543cda12e0f347b2481b88923ca2174c1550fb1080e10182e91036065458a83b71589206e58083b715850ba6174819b03322eea101c81b076e2efc1018ac68b2f358c2cb47838f0620ac109886c8f0708543c1482d84423acc059882c909b023c734482d811e2e42414c1491556075a412c3e109a1206e58a8c729023136458e48079e8a090a278c45b09e11fae10a8213105d08e60d582388deb051437a47e987ca37223eec31900351f6e1f290e28aff13347fa857f19f91f6618f80368faf121c3e8cf47210d054618c833302a11f3625f88448f8b0c5c19947bb88ca31ea3d6c22108da31ea3d5c89907c21e823d4c16102ba22aa3d3c16121211e3626584cd111d1dbe80988b48edb06240b0876c8d8f10a459790010d8e0bea3b6c18902ce20ca132c4d9169609923b3c48514691d4e4f3904b13dd1d466028e5a8e9b12f4268470ba15a28d2268c4d1090e1c2a2b7c56f1cb51c2e1f48e708deb053c34646b7949a2c7c82946918d221ada375c42d0ed91b6624281888d6f2af416d46959ebe1eb4048467f9cce0bca33dc177005d164639b837105f5101e0978969080e1cda0f6cd4508823312044c79d1c8216440f682a10c6a02241f646758352) (q (ReplayFast.packedGroup 6 0xc744e98865065b058410a830988ae3e3217fcde313690a06130831b12421a8c67042618612276417f82610b6e2752130c30913b20bfc273862f0b2a248418489d90502108c3ec815504c2136c18bc23f045212e2130c30913b20bfc140896f09921384317859504c10c2643282ff050226fc18489b51bc60c5c13b907f13aa273c19584871a42206c69b430986121364140871502a10c26432896f059e0a0413489d5042a128c3108601212e275a17fc2810e2a0bfc4ec830909b20542184c92105020c7c35182ff13b20a044328309062f42e4134430992de219425f828113aa04ec46583091eda26d2184c96f218a275217fc9bf078a273a140c28113b2274c49082e510c90a061408b3104ee12d42598da11b590a064e9828105fe1c5436342ff93a62484432816113aa26d4681821511a90a0643282638502098a130c2610fb10b8e4b787c90fb10a2e1318864850309a413cc9d312de26d44bc8d5b124109a64b789b50846116c4eb907b122e1944465859504c20b7a131c9d512421c4c011426182aa3ef4490425b942e26ec46f848112690966242887684af085456b4255853e1be2117cd4717e22d3c5cc8d4504c6353a0f7cc6b190d07ae5cd8341157d068e3be8b36830f00cc448832b1101060e6838ccd17f2315c6a2828b16ad03be07788371046059c42c4129825232220b2c2611695058e14e8df48133068c1404097812e0264626415d856a0c5c229415b984e195a090cb45033233ea062c6a516890306154825480db12fc5c5403d855212142669042807300f403681eb0072409c0388ef30952426421840718426084441d406d82ee07ac01c803d00da3f8c03882791b1a22a445a82150ba21eb2038c17703d600e401e806d044231bc10a8d8d115101b66c68820807b07ac375803d0426085401c806d0c5e17fc7c8876c80db138c263882a807b01b401c81eb007a409c5e2406d83d6131c779403d90820574457403983d605dc11088c5007200f403680d5186d01b60f58039118a1bac28a82d6807b23140bb822104b631ba01cc03908da0cfc2328163118a07ac0bb82210182061c0f78279007a0d3c63a403d8dd600f40ad882f02ca211201ec03d0126025c04d8121165a2ad42e6839d00d900f619f81ef01a210fc062822f007a2b1c59a8b2908962bac1db8b110aa2154c09b8dff0b9e01c40c1403d887e2cac01e852502be095c2258d0915d62f7212bcbc715d6329a117c43f0892113459a803d1959031619f81ef01a210fc1178ac701e60314594834b165908be19f8b2b0a4a0cfc068834f069234040af85c7087e36ec5758bd700ae0c2416d41ef822e10fc0bb8c6f164a007c04d8b2b007a149403385c70896113467d8cef06620e0c1978dbb07660bfc6788cf700ae0b6c59d418782ee0914264827909c631bc31a86eb0a3e104c6bc88b2818300e41a9846c807323140f58177044231ec67c86eb04f207bc134803901ae05dc1668187027e3d7c358403999f205dc63d882f108a059412b824519f2026c12c803917b61494079815f184a0304263822f081909a611088c503d605dc63d825b8dd60b5c2de863109c6131c2df851f1af223c20f7c17718f607bc16b85bd0c62138c26288fd2146257a0f7c1ef19f2095e06b8b3283df33e40bb8c7b004a026c12c8bdb01e6096c0bc82571e8633fc672804d03de0b8c1348f0b12bd09a609c815911fa13147e78269081a18d42bd84ad0c1a1782171c89b0c56131424488b684b700d41668cab11360c0c262851c84b3091412d82591956415467f4163918a058c0f542bf85123e320f5c22102ee1e640948c6f0f5a09e42e887ba83c73ff40c441bd86fe0902092cd1516d6066c6504123890e38aa08cc0251bee2caa069c3711c09033604f812280cf32dc06983f502320cb4658802b196a15945c28049019a32cc1bd82e3037a2c4c4b0809503d6149429583b3076e15a465c8bc90716102c0898c3f16760494609805301c2024415f81e300ce32ba0dec2e3065a32c465a8cb706a2033c0de8bc885c70cb46588cb5196e0d0417140cd996a0cb46588cb71b222c4c1a08cb51b222c4c2b28b85065a32c44b0852b0ad217ac65b80d307ea2e1c1e58bc90766033465c83d31826049461f432d848e32d2171cd911625034e65a80d302320b8c1c383a885c70b8c1a88b13067e034c08c8849196232dc659832d19720e2c1d4432d86020ecc19681eb187e2bb45c242e38746034e0698cb1062a2d1c65d40d381a630fc65b837119660c0417180cf16260d0419684dd197107ae1a081ea85c7034c65d81191b3a036a069ccb706ea0dc45c28cb301a603345898bc904c70d041db81eb8ace25820dec3b700c5046665a80930166029c0568b851626007408c8cbd037a00ec4e281eb221d06f608c8cbd015a2c4c0de8cb703d70d0465d8633196106f60f28cb3037a091c65841bd996e14942e38119197a02b45898025014e2e1402480b1187e02cc652837b05c636ec3a483b3087e32bc7508cb8823302cc65281eb015a2c4c01280a7170a007402480b1187e024c1238cb1070632dc1a08b2b0a4a149c29687490a7a14cc2a58caf01e62f241318c611d0e06f408c8aff0431098e03c80750196097c131830b000117de374906a89a7134c156848720850a06242828115de16bc25485f6810f) (ReplayFast.packedGroup 6 0x3e47608ae7069a30aa07ccbf7069a2b4a05dc3bf060a12c205cc3e9091a13342578233077e14fc136405b875e08d405d402b84f60dbc02f80e318623b0460080078a8a14642c080070172069c143402786ca09ec5ad80c9004e0fcc1c883930056038c1b7402b8056016c7608c2f0d3a30a202dcbfd0d3a2fd2015c3b701c230a2013c365021e044c0158bad004e146407680070172017c204402b81c603e40358b72802700a41b28087091a122c1fa84cd07d20f8403b825916b6016c08e811b00262d641f98a97021e044c1578a8701f22a12009c39107262a7454c804f00560c04009405b87ea0964014836516b6129c043848d0916121c26683e907c201dc2018a890be617d42f885b50ab2176c2f28d8107220e4c7688509186a2a7454c82b100560c041ae85d50bae172c2a68547065e016c1e08e11077909660148365010e1234245848707ea13341f483e100ee2a8c1d1833f04b22a2c4698389070e2a6c54f83010b9236ea12cc3f507460cfc08e811b04b20e241c38a9b153e0c040278bd284b30e8c19f83a91e6a02b40538a9114f62a0401289610a522da2043c3e9099a372203bc4851ce2021c5ad8077154d021e5548745154500a616f802909e20f841f484cd07ea0f6404384bd1c4639c420282a9090a096485c845712fd096634889ae83c729d42428dc72095021e043802907c20fa418d8279078209641ff81e30be50b7e247808700520f841948bbd0ca2447c18d82de8653123c2788033010e00a41f083e9099a0c6c16f84bd1ce2101424289ab1bc6282a16fc27914e20f0412c41b797b20e72043c31f0053021c0db8028810f139c1f082df036e021a16fc4d107c20b7c49a838117b209e216fc4e107c20fa41e083ad07fe0abc2f9911f08ae2642043c9f513ca12f42d9402989c20f8418e802913ca0f0412c89f88053134421184d708b609ec1fa850f00520ca421e82df010e13fc41383110e7e2faa270c4e1063a13c41f08a190782096452744e189e20f841f48a49097a1d3488f8405006617cc4ca85d109c22862278c3e116ed139e13d84dc89a30fa426683f509ce13c450a848720fa385432f865314322794268893489e3139c1f0848f0782096452544e7891e2002270c3c107fd13462fc907f1cb6134481481b289a312fc21b87ff09a103ae6e184f11639016e02d811d01d5137618d81b289ab0ca40ff44c9a0f6131671386508953085484241db8bd219442dd85170b460ab480182d5042e076a247c4cd07d24112244c84f023e1e42066c0f50199119653c882888af3d7c36341318a2204c2225caaf088506b60248a12810302040d64431955e1b52206c35312a502fe26a80be826301e409844078a1a0f9e6e18d7f0ed610546d38b3a879709c469a439d873a12fc41e439d873a21e41c0886b0f26047c0318aad07c2376a1cec83d070221ac1bd8d7f0e0a21442868fa11eca045c2c984151b023d721c0c37b217221f40318793107a12fc1c0882510f10e061bd827705ef378c2034251854211ec12882f686f7220472086350a3e1b8c43f43298632081a193c9f10426239a0dbc11f036d0a2e13c831f10a21f1c4c084bf07c6152430785171b9e17a43288e3b0486375417f896b02aa08a445d803708f60a7c4c6828b13150bfe25f851702b2355a145cf1103fe262213cc28b05fe261c13c8de313d50bfe17f83e504f227ac4b483e714490bfe17f85931b0241c451642ff9eca24ea13cc279130e21ec10a8fd9145909e61458d7f04f10a2e33e8a2e807b085401e4279944a09e4145811f0fed0a2e46b85e90b763f4443d4279944a0f843fb41db845639145938eef1b8a0e1407b853480b306240ed827900b2378c4ae427984f22574488903d218509e60428bb112ae11ec75a81db9256076c0c4848504f1076e49581db1222210c10a8fd90311076e0c48485010a24ac1459085093a2e044ae861f054a1b3c308829f046e0a540d081db21490a2e87c892a8503121c6e3408789ae116c37f4085810e0214495829d05160a044ae850f0db222c442182110312127430f85ff064e255c18e8e8b08b60e8c8038aa51de9021e145828112ba021449588b110860624130808712ae00a44888d7d01310a2e421895905022574042892b0db206244588de31222425c3008621210d021636c88b1108608440c4828112ba0b3c110828b12b2108404286210c0214c448882e384ea41ca145c18911621b6442190cd12ae0a044ae845b059e0884108831f063a0e8c6864281831222c44be884281330abc04c4059929a131c02c41db8dbe1074210895703b6256213cd00703120b3c13c84a5083212a42108d8512b21b3c156891109b6107a13cc943200e06243dc82cf129a133414088b10fe609e402f806f14fa29ac5414281a00e062424784cd12ba09e425e8957063a11ec1d18aa70922387426b842308b62fac80085f70dfd09e62d28e710c0e0f94611847081cf09e40b38213038a12fc121859d0b2a13e42dd80e7065109e60b38d570b0d01866458cfb1a3a01845a24269909a3aaa0cfc21102b2067c820426390ca0a0413c8865136a0854490828112de0b8c4ec826909a62752130c86504c2098c4e94261863a0982131c28104c20bfc4ec828b208e098a198c1611ad210ca17fc28112de0e0449042818502276417f892104c2))) (q (ReplayFast.packedGroup 6 0x94434287570ee20f8c3498e6084a3013c0268475090a185c30786110bbe195430f907b04a209cc858866484e7013c02483e306d509460e1874f1afe1bf2107c28104a209cc107867684a31a143ab8ecb1d8a3b42107c04f009a3b2c2ae85610c1e0ac2023c00b049a1cd4392824d0ce20f8c0278049009a3bdc23a400b853e070c126804f009a11f4730800b0e5a19c439a83e108ea183c77c86d08017083c0e18b8f053e11f4730824d008e013c026831502a2114c1e9829100161d1c67482d9090e1a02107c1c3053e11f473083d504a20b8410786850ee2047c1f08ecb0ac217ec20142e187aa0d8402382e084a30f541b0804704a20b8626084cb05b21a02128c3d503860a7c23e8e61041e1dc41f48762841f0d84027804d18860a9422941c3849a013c02687390d1609441f1875b0ed213340e186cb0f12310c15282a9041e1c7a128c251097e1bc216fc4750e690ac623b84a509f10aae38686a10da10a1e76b86d084db09b42c586271af109b6024804d1db90936009868b05561b2c3c4826d050e012c5d786f10e3e15542d682ef0bba0932155c2871b7e09b2143c7890d1609b428884ff0de21a4c1f1875b1b0e3a2c36582870efd070e3c486b30de2012402681590556160c0e142ab809e013455d4287809201347638ee5161d09b6009826c85030f841ef867684ef3bfc2d6426d84da1a2a139c04f009201341bc85d908e909b6378877507c212fc128c04f009a2bcc3c4424d809e01240268b0f0efe0db418f875a846b10b426f8038800b11040024087810e01620e6c4cf136d058e72f81e082a3006c17382ec8297026c04f8b32828f0b0c0c4413b82c216c208ec3fb1931046e1a48e9a80c30644047814a804f0abc00840239bda0732009c2770026054428784f71bc6008c48780611226118448580270afe0622013c0131bc6009c48740618026378c01188370026008c6f18151121e1d64013c01307ca0fa40a380588047004c0a8850f09e6130425a84870046009c48f829d00c20a9469e82f50342082c250861f0c2241840c44061890e141c32986011082425c0c4402782a20a043fa402382a2004c24782f700b1004e25f81511bc6008c17b802705ee008c0a8850f09e612cc25a84f71bc6368408d8487097e0c6c00983e90ade18fc4c8402382a2121c29b850f09ee378c16780230872047411a817b0276004403382a5176e2aac030411d9d7a22fc08e8d9d02c60bca11ac50f09ee008c230839d0a6e37b421c82f7049a094411a899284a3143c27b8461073a14dc6f6843702a20944139839d05ea0a7412c8597055e0984247886284b30c7c1d1425195f6264a126c50f09ee11846f1873b1a0a094433f402385ee054428785371bc6008c25f824d111a224c412879a849b396c6248604833f0dcc1d141938bde0e3208dc85513321aec0b088bd0542166a011c22b02f604ec033811b05420f3401188fe82a70ce419d8019032505460a981510a1e13dc29b8de3033e11841a78177049a23f44618831049f08ac198424d849e216c126889a849f0564641419f82a60bdc0a8850f09ee14dc6f18ded08ce10e412789a1112a289c0cf88f8849f143c27b853708ce10b429b8ded02a6054425f8de304b22394145839d045608446ea8c03049d096628784f70872054c0a884bf0a6e378c12c899b111e23cc0cfc22b02b2067c6408341190909661e083e9209e18ec127c3e1063e2002126c22b02ce2d3211ac1270745054e28782a10eee143c0a982a11b0e413417b86ad07a9054e28784f30542361c27b811d1bc614dc08d82f702a212fc26084b3096a023423383131632032c6dc80e1046a114c1488359054a054c0aa824d14ca09b4522424d886617f46c08977090a174a11ac49101c2114c14880db054a054c1708155046a0aac53887171b6d08d64db88a084670d8c17d41d984222b7a0a8c2f702a1069e550863a82a301640a883e90a1e13cc26090e30311054629b8950828f04bc2878414823b3af445f82fc823715c455582f4823312f43e640f98e6e0bec1b881b2817704b440140b99ee202ec05c80f902320f1452d880b063e0f8c51d411984f21fec18f870281f3205405cc54101763d7c05c879d1c8218bc31685950c22360412680f904ce2cbc358811881f303e413c83c514b103e63ec831f02aa090c21340b98172130c3ed8968817702ec263831b063a03e46c58119a00a043e09f81551aaa390207cc13f02aa06246c6874081773d7c18d8313063a04fc00d8001028e13043a180891b1608742b98a5e817302e41e383c30176018a05ccf5f0176076402c84131ae6230405c87d902a20554260880681773d7c18d8313063a1c5c09f87ff000213046c540b99ed209e2043ce3b04c101de108821511b50176244885680b70e74108908a80573f1c59e4029845642a41568fbb032a093a013c31f0e3a1bb2009c85706360c744cf80590e3a2f62003c3e107d213341fa802906ca01dc043848709161234009904f1c46169432084051bb60f0415885a70abe177c08e8ed1004e001c06e80e306f20d641ee400787c200a400986410bbe0dbc1f483e100520fd4266836500ee021c245848d0026413c71184051bb60ac42d285a70c82177c08e8ed1090e0f042af8027005617a42f1851704f6017402f8119000e016c05c80bb0762) (q (ReplayFast.packedGroup 6 0x6dc139839d00b606fc4d8823721120b1c4f641b789fe040c13c82b904ae13ec3bb88d1036e040c13c847905721a5c12bc4ff020609e427d877704ae096c1f187a5073a025c08184fb02b2118c6a6827284b713fc27d810304f21ddc04b8479142e237c24282131fb209cc1ce825b046e422416e4257820609e425f84f90016170c139839d04ae38f415282ff05810b7650a82c784ea0d12160c09709b213fc27d8777119209d480a41b780da0e7209ec62321d1040e08184b7073a0ae402d82be820711f4081813b081e06da09dc13b0739040e1638103073a1a245ec4103858209140da82dd073a12ac24281610cd242f485b8539020604f216ecc6307390b1e23e82b913ca285c24282c70c3e42c41ce42c78bfe35dc1ce42c188fa0ae41608981142e13244f242c1858211f415c84fb090a06dc1f180630f8e1f8c2668fd9055a37641058c1702aa2b8488d42c18572262c4f7868900150ae60098096804f009c1ce42b5873a0ad409d890a856b133c3aa87db184507be0f78c8a843b2f441088f8c812f025c14d8097056a087413c42b5812e0a6c21690331fae28c4209828504e50876172837a833b30444714097812e2502005c4bf218a002a04bc7fd097e06744568ba91432067404b89f1115a1964874803304f61d2c55e8429043a19ba0cec76713860ae413c819d11ce0a7c15a898d046e018c51a84cd058217e46bb837a8583184c3298fd30ad50ae604b89f1073a08540ce88e7053e0ad44c68237146a121484484310065067615a898d046e025c4f880e704f20e7407290751e26067215ac097097e27c415a88e7064e039c13c831f14320f8c80142b5812e27c415a8279055a356c1bd42b5853e1d2c159c47b02630c7c3ee81ab02da1a3204bc097138604c44738941056a28d204bc13111ce25043fe829d05660f841f18a2b143221b413c8a3500c6059c242841d099a355c3098653012e11c2159c13111ce250477c82ef05720acc4c642b98262239c4a08f0d034224fc1ce41318ffa0a841608a2b0a220ae44e182c704f2361c51a8a19090a0f8c568835902620f5215cca3512820ae4163c2c1159628aa160ca350ffa0f844a084bf0bd21944825806285730e741168c6304f10ad6240837a856701b41bd413180c604c411b898d07ca0acc4a08511171e28d450c90710ca21d7c3fe41319282018c150874b07ca0b7415c851107de1ddc0988279099a0a9415a8509131a19442ca878507390ae603183e5056725043fe84bf14560f843854131853e0a540988674856306243de878f05721ec2155c11f0f1d04a60bb812885171cc416084e4850f137c142846a838337ac0e08b890f7d07b62ba815b03da354a139c28b1215056e404815b14720f8c14389ff12a212fc5da888e83d33d0c729415b82b60c7c52c415b83d2056c2168d7f14a6052c447846712a22f641ef831b1471056e4cd82ab14a62544262828713fe254459383e504e618e40ad8e41006509ce7228b27070a0ab411585c30b3a148416982d51f7a371404f80f704e50aae4cd828713fe0aac83d8a5e85570a1c4ff86590b8640244044287802600cc72086350a3e1b8c52f41e980662544720862f0bfe223c0b08f2314bd03d622d84d71b9503366a883fb18a501ce07a81e9019a15a4039423982da08e2142c29b0846136c720862f0b2a1f640aa8316850305b43ee41db82ee04fa005c00b03b509de0058e0284e7002c29a426d80163862039c00b00e5098621c8c8284a305841ce418d99860632126c9b316b107660ac81d8809f047c027423386e20d8a107c08b0195080602280ad1a5d070e0b1817280ab080402a82c7056507066f58232835f2994449817b133d052e26c907881db121440f409792461412027c5ed215d01364a587c100be22e2025c3bb00c501260a5809716f1002e076862f0382012c340800b038601242618487116e0854357404b8016070c3bd8049059e1e74025804d1c8218bc2d48285187a1c62024c00b0092138c261800a809301243178611009e013423a862f0b2a19e43844049835e18bc02481c18c223b1c005818905ca1aba024c1c30092070c0c440498c5e083c126829d03822c0c36480491b261dc2024c5db009e01241bc815d0ead07063178585009201340e082110d5d09362d486a10e31083e3bd81c38016013c0268b9f1c8106be027804d035e18bc30882de835f002c27184c70e5103b6720800b835e093434d81af049a1b4407686f700161af4024839a81db070c107824d035e012c0248d7f0e5a0f84076820f049a06bc0e18d7f0e5a0f8480f86d0835f002c13686b5001609b4347820f001609b412886c31d96157c2e081ae84a3070c286826d001635fc35c868f042a09b400581c305e2134c0b0868112721b12042cd7f0109083e12686710016199c0278049009a3b742c1860708ea1a12023c3e30b49002e005804f009a011c107868504ee0942107c04b009e01341f0820f1d9615742ab860f0b4e11d41428718841f0934025804d050e1c32023c00b041e011a128c24d0096013433682850ce1083e027804d08ea18642d7820f049a0aaa107c04f009a11d430786550c3216bc0e1804b050a41ec1308d7f0de5011e126800b0386012c02687190e6a1dc414282a90b5e1d8c32c84cd0a120f940ad400b83860a7c0058047041e) (ReplayFast.packedGroup 6 0x76e18d81da837f17143e04185903207ac48081e3030a282439b8963097e06fc17d837116ea29220f5c1e3030a28240df89dd12c608b43c082a104de09c44d482410506164a0f1ca5d03c629a20dfca5d099a3abc53a81bf16ca29a41f4906e837f0614504829d10321e046c989630e6e09bc13889a906e6198c52441b792f638ec06e85930a460f5a0cec4bf0b49061644f819d059e00e40c282a5055a06dc4d44185830a38f20dbc237113e085414f8295034229d424290890066136c24f8611214a106425c419d859e25cc0c282cf12e638f20c2ca750b72360478084cd14b9051e15286990db504f623d829f046e05b40d590571e1a061209dc30b0641045608a89fd1762280208ac31f13e624a425f8a0119920f8c3f34103827e055412140fd816e41a4077400f81ea003c05d80d708720802007c00f063e02ea06fc33507124142007c0b9017603d421c800f0746359a007c79d017603d421c8319087600841678acb0a2204bc4b48737175e01bc10d86611ebe0e9c3ee80b31bea050417980df01a236f4558818303d60d040078af881eb1f6405dc79d02063d7c07a8511025e105c4b483ef07e202ec18a86b10732020407c40f58172022407a80fd051602e407a8f4b01121f3c4cf84f11331040e33d80fd81fa022401083c702060b0c40b410380420f1c3b9410189e2296a07ec0f501fa0224209899e81fb03d41508637011204fc0aa8f390e4e162207ac0890042051c1e2894e81cf0e8c3b040c19c8218e42e1862d1b0218bc2d48ce31ba633746f38e55018203f40f8809f070a15ea072c2ad0b2616546c085bb1dda2c9a05fc3e30b11029614f8776812f058414440639f7a16745d4403d822a0b2a018c48514e100a604d85aa804f40247978b9c8043025c00980310fc600840148097004e14341ce893900c60292018c0310042025c01480270a1a0e74031893904f209fc63689ee806300c401380971afe00a4010839d00c626c4178896a80630e7401880290042009c04b8063007a3ef46bf8974807b00c401480970042009c286803d0b32180c76d88d112723f5413c4031812e009c6bf803080c700f404b815502c207fc13c40318042025c01480270a1a00f401882791db6018c1568d5b0739018e07388ba8063009c07a8096804300844f6802900421fe401883e3142a0c7c13c813b146100c601484bf176a0e72014c0311216025c013850d073a004c4928029022e10541f290ea8063025c6bf8026805342ac49240278052009c04b802108ae24f2013c021004e025c031801313d9009e072839d00c6009c05f827900620a24328875281cb025c6f18028817f025c072802880c7008405f8027097e018c2f687f880c7194405f802700c61d7456040bf8052025c05f80e588b6052a05fc031073a029613c8215057d00c601e809702aa07fc05f402780520084513802704ce09e2013c39d00b2009c4f481610512187c05290b0804f00a412280268053025c009803113d200a413c87e307c2018c1f484bd12ea133c738848513dd00a601e809709aa00a202dc05b1fa102fe1288278810b0ab42d085bb0ca2371405f82d3164e39140fa809f07d609da018c031073a0ab410a90a11c7900c61ce8273121616345ec4029812e004c010893d0042018c4c48a2713da0fa4014839c804f025c6f1898480430ae421f802700620082013c39d0062039411580270b421824876909713dd009e25f80270bd100c6018843f012e021408089ef027a270411b839d0e560a946a08f430b2104061ce8031010a12fc01385e90ca2169430382550c3e182421f875d183a12747a681951ec626c2042c08500610396013898b0f4e09ca02dd11f0b7500c6018805b04260b3c013843f09221d741ce87d104422a4a02dc031073a025c24382cf087e08543958221055a0b8c45d404b897a312427c40318572249402588d0804f025c009805b004e242c01888ab010b0e7449284870e56085444b829f046e42240c44027804e016c01888ab01ca247202dc05b004e016c1158031007a025c04288c9205223440ce8100810b016c115803d012e0214814829f1cc2018c081819d8ca205e62ca82408207040483e89e881cb00f404b829f1cc240a42c782ad00220e72042c245007a025c1ce80111d6a19aa02dc031012e016c45d8d7f0339016e02d803d010a03944b5813d1b7e25d2072cd7f012d02162bb8563012e049c09e858e80b700c401e80972052016c4688edb0a1a163a02dc39d090e132c04b872b042a1274152861f0c4217fc2ca86011ef609cc11b8241095a013e0278444806300c4025c487073a039484340318062121c02584cb012e242c48e805b1bc6249202dc213222d00c601e8097205224940258487036a025c485839d210e18740188d811b060fe4042404f82f21642025c39d099605ec24390870c4218742d186011b0214c42238d83095a012c129403d807a040c15c805b124a025c23c847d11ae22ac3d9804f010900f602d82b9124a00f410a839c807b016c49a803d08f6062446b84851eb60f8c3d9403d807a040c11b805b09fe13ec04b818908fe121484482c71279040e02d818900b6242c15c892509fe13ec15a82790eee22ac1098fd8807b0e7402d82b9124a24740c4803d00c5016e08182790572095c4f784ff09f61ddc4688097090a)))) (q (q (ReplayFast.packedGroup 6 0x1b409f40819ebe076c0408b2f0d0608740d94081843a02141f1827304de133413c808102ae0abc0db4081843a02141f1813f043a02141f1827304f208ac08682410b2616546c085bb0102306412d40819ebe144414e8737025e25a436e882707ca377c15282f915ca02cc111831301021a7a042c0970132021430f86e300c5025e10e809f036502160608257010a05740868595012e40b40c28acb04a9027e12b80c1013e13340ed84db046e107c7898419030a2ae403180ed04690216115809f051204341fa8179055a16ec04282d4846b1d542fe83591b023b9c1ea421d863e08060c28bb100c5076e01984cb090e40e46e4861f07ca18441ea83591f0e018a0abc1c307c6055a086c10d063e0a2a086c28b0402018c7af821d053611f418a8edb08a6054428982a5021a3c344db84cf03b5087603182b1030a059c79186050b3a3ea2100c18505420ad41588c6d00c5076e0f183e1013106fe3c68d848263353c1db8bf08173045415688548047008c010408980b225ec131404b809602e2039c5b30041018e1008063046a04c404481db189e08540394089811206fc10e822d853e0aca098c089037e11ec10e822d053e04c2116c3e507ae03740c48063046a076c154897a837f06fc116818500c608d415681891ab601ca0dfc063030a08d40c481bf00e6025c10a85bb0c3e3e2c24e41bf837e099c18a821d05760b6c01941bf830a062412983e317b201ca007c00f037d061600781848253003c094404d801e0132076c00f01d9061e00781868067003c0194175801e05d215ac00f0f550ac600788128543003c660429b801e2d9a006c00f00190a560078fe08517003c4024289801e1a1a143c00f0ec90a1600783c88507003c1e74281801e0f4213fc00f14ad09f6007895484f3003c4ca4277801e23ba139c00f129509be0078a3c84cf003c527425b801e27ea12bc00f0f41095600787ae84a7003c40f4251801e24ca122c00f123108d60078a0e845b003c4d7421d801e1e2a100c00f14c507fe007889883eb003c47d41eb801e23720f1c00f1349076e00789e28387003c4e641c1801e233a0dcc00f118d057600787ee82af003c3f04147801e21a209fc00f1111043e00788f48207003c4484101801e22e207ac00f1069030600787c0817f003c42540bb801e21d205cc00f10bd027e007880c8133003c3e94063801e022404c8a4f1d122dc40314099801e207c1f180638312003c04c80630309026604c80b9187a003c0448189054211ec6c98a6f013e293c1ef9069135d02e60078089054211ec6c98a6f013e293c1ef800d0936147c77c8188813f003c0448189054211ec6c98b71097e145c6e78dcd0112057404cc00f13c6207c04c8a6f000e298a04cc0891d1206ca044c00f03122414044800f0132207c0c489051df20bbc18f8a4f03b2229204cc00f103e0f8c18f8a4e811301cc10e818480e7003c452406397b22292029c00f090a2412018c487006100e604f8072806f3e6c6cf81c2805f084410a88d8801f00e40078f7100a600dc0aa8e410c5e16541219006801f00e43ec8039005e1e74007831d050d003e01c8099005e0c746f5879d050a0ce424880b902de050472e8221063e003c0378f7107c63c945d08d1119d606e4476402f8176026401c802f1c8218bc2ca90330312022403188cc817700e414e886d006e10ec5d7409980722b2c01c80990f3a390431c85c30c6200bc25d80bb017e07d45c9831f139502fe2548fd7050a26e205dc79d007239043178595005e02ec2548fd700c60a1449740bb9c8218bc2ca803900c6062204cc0390f3a30f409e8aaf0fb9003e0078053863e00e2007c039006e003c7af8280801f00e401b815500a6003c0e0902f1cba136c78680b920460ac2029c31d0073026401780bf017605dc01c83d707ca04fc1ed836106b23904317859500a60304044c1590485014e7af808911fe37f416d88fc807302640bb813f062a02fc05d80990172137c029801b165e11a41e58038818325f40c440bf83b602668198089005e02640c48e41017212ec40b86311726291c811815708fa1de431c85c3036a0c546df8a071c7a0304152845313b50266044881714ce0224080402f805e0c7c04c402f805e0fd407f8f70805f00bc18f80bf1c8218bc25d810f11ee20fa05fce410c5e16543c78103063e00be0178e410c5a360431786110112211405f8de510ce3c3444e81a10db502fe04488451c8218e405f88ad10cd02fe044802f1c8218b46c0862f0c22137c11b8039098622740a38f008133390431a851f01121b8c44e406385d238da017c0630f3a078c0178837104220e43838099031100be1bf80f5063602fc01740f5a04a03d20f1c1e300c71e740f58e8903fe2b2c0178155011212ec42c879b00c622120f1c79d03d608040f180ba84030a74436802f040202fc13e878e817f05541008413017e1e42100c83f0826214a0f5c1eb00b107fe0448845063a003a0f5c41310ad02261f685410536022417281eb03fe390431785ff062a10bc72d8419089622820ffce410c5e17fc7c88e410c5e165414d8e3b01122af418d80210e36274416d89df083610aa0fac79f0fbe1e543f641f19ea2290a0f5ce410c5e18440f584852182248c86b41eb846a0224138876d046a10b426f8177191211b40f1c31b0cf5) (q (ReplayFast.packedGroup 6 0x11ec0b686bf053e1b82019ce9d0065009e64f8b0b036e324a00bc3df021a0f940e883d6800f005c009800b004e143400381151082016c49c804707ca43ac027405b8026002c08a821502b6134c027cd7f121d011e005850d082219cc1ea40178016133400b80270a1a001c18f86d901d603543f48414804f004c02c83e1002e009c08a8841023e016c18f894e804f001c02c817907c2011a00bc01700b2401c003804f004d005e00b800701820f9436c80b71b9103b66b08d6f036e2daa05fc0bf059a1c82060c00b0a1a10440fd837707a902fe0098115040620ea027c179008f1b6443b40178016001c00b84d708b6372c02740178016011c26b8007009e02ec2a180171c0a091c214818b1c62116205dc00b09ae2c7406a876a809f401c02c83a3004e05e40d340278026009a023c00b0026001c6bf827500b20e8c6958179004f04545dc8840800f002c00384010016009c05b8313063a001c18d804712be211480286e5090e08543958333093a0a9430f86210bd21804252804e808f009c18d84bd057a211c2138bb4804f004c18e831b124e24b449783e31b2d001e0058013004e04543698047125e37a402c80071236002c26b831305b1011e009831b124e0f8c18e8d971259009e013831d0636243c489890d097a0f8c0238059023e0fa46ed4047863a002c6f489151b2e244a013c00b063a0c6c01380590a1a011c1f28411082a002c06a834f1b85011e5938d8121d620fc08c8046804f092c1f283d701ba009a05bc4cb099a056a04fc35f07a9004e009800a813311741ea4097841e0642042cbe91a760ed469b400980ce00247df83b5176500460ad89970022222a040c50319ed01ce5648b39018a01be1db815a80db2cdc68d81b71bda345a031cb3718fe066c676405f976a224a02bc1790f05014e3cd8871112621647f78844809b0c741d1404b81ae008a007c00b09de135c011400d87b60c7c339400b843a0034005804b04020c6435f400b801a002c007821d04b5003e005800d03d60574006825107c63be4177809e801708741008081001e09dc1398e25097e067400581c321023c846c08279187a140c0ba400f801e0874100808100a6017c02b804c801f020412a80c1097e003a029c2010102014c08080579c4a12fc00581c1037230f407a405384260874100831d00de02040068f8914fe29f42a1821e801f003c84040339b620f52007c48500c5003605d800d001e2ebc2888737025e0dcc0198ae5063a2d4a019c00d001e1cdc0f283db1b222ebc1b9851100d204bc10d8fb1056e0a4424a8b53017e10ec21b81250376014a007c0f9001b02ec00780810636003425f8032801b0204006805700b2078c0fa4057863602040398081063e061413e90bf021d00ce36c8032801f0204006800f097e3abc36c831d0065003e0408085001e015c13e80590db218fa02bc0810bd2194427c858b03c601b40ec80970205003e08781f500a618fa006c00d09b6003c07b8342801f09c4007800d09b602dc02b83d501161ab41cb8063164611ba02bc00d001e09c405b809900ae08d42368d2e816f2d6c5788e2881330034211831907b2110a007c31f063611b400782710251003e0768081030a018c6db87a7001e040c0ff8007028d00ce13e822b00b1003609f800d04660c74019831f090e124411c4085810a09ca006c00d063a04fa006c13f08d6026418f8491001a32846f6803308d6053c6b081b304fa05640874099806611ac09f8deb06720c7c04c814f030e06cc05b827c830f349471680d71106271c39b40b79bd60ce409f846b063e053c0aa80b70325053e019846b090e061c0a741938066043c24381b3029f35840c98d58816f0844121859905de02dc0e24099806611ac1d18aa51ab2061c0d9810f04de09fc1ef87d68117022c6ee406d84aa01b412b408584ee021413c406d810201b404c4127824e11f426b85011cc21fc427686b1029e0514597840d0e7a393c30d8d04842f1aac0a0873c81bf037c1d140f79bc602ee0768063090a12fc0408f5a809708b40c28063009608dc242841d097a020414f81b504f603b42a485a50bd2145c56883f70c1e36042dd8dcf034202ec6a084ab099a0a9411f8115050e142c5d582d502720df410b80f68097018c1168185083a12f404085490c0603b455c804a845b03b425f8081053e018c11685e90b4a08dc61e86510c0e3c44019422d81da020425f85e90ca2018c4ce8f01054a0a6411642639a3e06dc59e42538faa1bd400d41e383c601b40ff424587ae0f6c1f7904c81ef03dc28d4239874610fc2358d6a846b2cbc34f40b7810202da119cacb027f061404084bd01eb1bb401940b7816e013205fc13f01ea02fc56d8256845705e443b422799b2281201fc33f007d00ee19f803a80830cfc0204223867e0a12102c33f0505076e19f828080430c9401041b7868200820d9c32b004105e61e08020827b08e409e4165870e08ca0abc1570ae1046e183811a814712f45b1406980d2028a0abc20502c9043608f8dda81db020407680631d5e3322076c0ed021a055c61e824482af018c14f847b099e055c0318d9304a20a547ec415784fa01641f490e2821b03b414f8063017e00cc2108487114e1b8c122861f0c3a08dc84140ed863e06ca05dd0a5044e3c0204fc1d90175025e8258062810b) (ReplayFast.packedGroup 6 0x2102cb5102f70e4c6fd400180722b3c103800115e900e6068800480032c5c0bd8001061a37ec1c983d480032c5c18e8005016e04dc01c84fb09fa0004582417b96ba2d441ab83b7016e08140ad85e702f6057c575420781aa0012101c0d70009080600280d7003e00145b08095821e02dc04a836883ff01ac0eb401380262e9201ec013007907f6009886e80a7004c02941278026089a005c127001502e600980b883ef004c24c4089802602220f8c01303e100be009802e83eb004c5f2414b8296002a0f9c0130f0507ae49c800a80bb004c02e41e9880e002a0f3c3e700150796009826880e3004c03841e38026434a0efc0130f51076e00988c483b3081c00541d1802608c20e6c01310590716009884c8387004c43041c18026393a0ddc65d001506e600983a0836b099400541b180261fc20d7c0130dad069e00989b2834b004c4bc41a1802625b20cec0130f85064e32b800a831b2fcc005418b802625c20c3c013051d061600986c082ff004c375417d80260e3a0bac01303f905c66e5800a82db1dac005416b8026385a0b4c01321b5059e009910082bb37a4005415980261f920abd00100150546498800a829f3bec00541479aca002a0a0ce61001504fe4ad800a8273004c32141098026042209bce8d001504d66e1800a826736ac005412f80260a8a094c4f700150496277800a822f13b400541158a1a002a087c4eb00150436274800a82071364005410189ae002a07dc01312fd03e600982c481ef004c09940f58026280a078c013044903ae22d800a816f117c00540a38026088204ec01310e501de230800a808313d4005403589e6002a000c00b1d263d4428084e90001007e009800b0082007c01a800506ae0c1c03b84fb09fa13a4110831b063a39ac12940778016004c4268dae80c3004c4754041803e0104686402984ea002a00fc00b000a007c13a800b08c2001427580d50052310404d8e6b01d500a6005845f000a13ac1b4401f8082007c014800b032e117c230809500c2128c241861e80c31894489403f802608840bb8c748053007c0cb80410611007e005845f08c2010400f8309108e211484c8f08803f007c2b68527007d007e009800b026e007c2308041005205ac43881b504422a3c73e8d0b022e0ff43b585cc8053004c09b801f008201840b484a30c4e170c41d909d05ae0ab40f9802880c301042518d750c410106009800b00c2066404e80050146010413a80d101aa14ac3b585eb00ee325c5e18c3b03b60c0c08e824d191901de00580610332001418e827501aa1dac18d80ff013a01042928e0f0a4e15b4009819900a6005c0b380768147002c18e800502ee06d40b98143026a055418d80610332079c04e804104ea0354292852d0ed603fc2bc8e0f0a9605f40bf8219087e028c0d78c1500b1028e08c80a3188e3bbc15540a39cae03c4051879a80c30184005831d000a030c66984eb1cd50186030819b19363194189800b08be001427580b680c30274030809501d7002c00280d108be13ac1b4834918ca333c6638bcd003e0edc01d40b7829a063204ac00b04ea0012030c00b006a00141ab827500260c4c002809500c237ec74f83951366334466a8503197d0256005831d0636135c6f48e8d09f613f4129801701fe03f203bc1b120d218a2032c0130499015e0098114807300140cb80d716c100ae00989071211005e003878e800b002c0028d2f08be03d402b8c83002e025400580051a5e118422f802b006234c2015c00b000a34bc22f8490802f002c0028d2f08c200ac01b87230016001401580371a5e117c54a831b057a004c05b86a910e622540ad888707d20f7c601863f002e376c711848b007100ae00580051a5634bc230845f0056042c5f1806501d60edc03b40eb802602dc08a815b055a121c5b7406590b2215442d83b5076e05c202bc00b000a019402b403b807614bc10240578016001469784610056015c08584d91cd501de1a48d1e80af002c0028d2f08c22f8c7498d2b00ee34b474f8d1f076e015a03bcbe3076a015e248815b090e34c2015cd2f0016004c002806508c2015c641802b04421bac67987eb04261dbc77082ba8057002c02b800500ca01dc6738f4300ce00ac07580f5892234c2075c00b000a0194091402b8026320c0ca802b03ee33ca03bc0770016015c641800508c201942488d31006202560b086d880ef002c0d081b500ae0014032807700ce025427984fb09fa004c0f440958016004c0028065096a13640ab8dc110c2346203bc00500ae320c09c8c21012a149401f8353167900fe00f803e80af002c002846118423d447498177036a054400d813502860504673806700ee2cf402b80950a4a01044e2809d172a073c67940958af2383c0d280fb039a37e203bc3530009015e00981b5000a308459e901119e6393c0e78e59172a346404a801d034a15f401d40379022002a002c00b0026001426b865d09e613ec27e80771f3600dc0ef800b0026001432e807709ae13cc27d84fd006e320c58e8d2b0442173402b8cf2806f00dc0bb40779a562cf40db80331a3d00166f68d2b1a3e06dc59e8f9b1a5606dc59e8b95008a004c6978ebd19e62a542f784671a62098421c800500ce3d0c206848500ee048a060c01901330b9c0d58d4080b7023403e808f07160262027c319063e))) (q (q (ReplayFast.packedGroup 6 0x5ca031c03d038a00646fd400980ce01440d0818703860ee4004807707ca1d640c5405197be1b9c68b806f1a35010e00f831b003e00f405581c5030a074c0ea804300a23cd40024051827e01aa021c141011500f600f803d06aa001201ec03d003e04a427d84fd03c2028418d806a807b007c18d803d025213f47b5801f008601440a1869e80a304a427e84fb0d9900f61a9801f803e367c0058115007a079a00fc01900a20014233801f063e079200fc019000a014423385650872303c0018aff03c20a7c07c801e80a304d40474019820204cc05b8035022a024c0594003800602a40a480c7003204040dd803501861cf200cc0030152031c0a48051031e15c453c80190e22025c39e80c10252031404a80631a6e01fc6428d1b0db23e6c0b08077031502560628d2719de320468b86d90336058459c818b00ee3e6a031c0c5015a1b6406f8c7f00c6058404a8f9a81bf121c0c340ad9a3a02b45f440c582460312054c0030152031e0e081c512c902a600180c7020600d427e84fb008200dc0548216818f040c02080371e86071c05b800a8007031c0818037006a010403d84fb09fa06c406f8f43016e113400581c1038a05f4001826281bf06c40ee81c1038a000c00240c78292119408081bb006a13ec27e8181042d03160e18d1c816b041c08880da8167040409980b7006a045400540b1836e00146c88b24815b0edc0d040a980ee002a053c067024203142208fa6808b002c002834f1a49002e053800b008a01d603a80150d61002e005808f800a01ec12e83a3063e119c69281b71685002e080803509f6002c06f80048017040401a84fd026606ec005807b000a363c18784fd09f6029c1ba81e1015206dc5a0808f164902a6677808f1a45029e1d1800480173a4c190800b02ed01ee03d8101026600d405b84fd014e33d40028d8f07460c3c699800b011d029e03d8133016e024a03fd10f14f22cfa03dc07b1a66017c69b807f1a55025603b803080ff032404580f100fe0c3c353826b022643ec0da819101d2059a03dc07b0126001418d81ae812706e4002407b892201ec0ad809307ca02540538b3f1be2442a053c07b02b602547a1809319ea00bc239873d0c9a04a204ac093221e193469a409387d2225203dc49100f5023e0f983e903f901ee2438d368033063c0c880190ddd01e6089818c80db045420a405f81163bf202ecd8f061e0eac1c383d4807b22fc09a4039824606fa00bcb491a7e06dc6a44015802a02b40004015802a00e4212803d00f2017400c809900be0b9c00b806d0972043c0f4406d863e01b201cc03908ce00f203cc03d0072119c0b48015084a055c02e406d874602d202fc039007a017400a8467014604f40b480c0807b017c88880a3007201f403d849700320cdc00b809300f201b401180a7074604540fd8023074605c4081803d031a03b40c881650c2a060c11781b707062be456a8b1b076e09b2036c31f00bf00e400b807d00f23814011805f06e20fcc1ea405d8072017403e807b092e008c059816b00320cdc03c814b0196064403683f303da070c0fa888280bb00e402e831f08cd017600c801500ba0ccc0818b971c09017e1cf816c80bb01e403e801900720cdc036805f01960fcc02e808e80bf017c12c806d80f2005c00c816d073e03843df405f88ce00e600a8429020201f403d8019029a12540a84017803201f46de8017016202a403e807b092a00540118429028d005e00b831f025a01f42da904d07a9005e00b8466803f070c036401780fa01ec00a810108522cbc7cf8495029d000600280d502da005c002800101ae007c007810f00ba016425f8095007210dc08d81f108fa0b2411482410b32180c06387ff00be03d204ac05d000a000406b801f001e043c00b8029012a03ac029811b03e23b6c164823d01f206940a68cbf1692065c646411b8b9a07f401f40958002001406b801f001e043c23384350632020e28080830971023e07c81a50aea0042041cf5f00360b9c027812e80bb0174000800501ae007c0078005021e035400080d700a6020c5828c3b023a06dc74e8c8e810700040bc8057000a043c00b80d50052035c0478095036e066c0418d01089a054a04acaf5165a06541688b1706222d22047c00102f2015c002810f002e0354068802901ae082c5718083159e2bd458b811f0f961edc7b282491cd9020e0db81971882331c1fd811b19a10176002800101ae007c007810f002e00a45ae8053192e066c0cb8d0b15c6333a029c4391cd5005e002800101ae03540b6801f001e043c00b8053063e03fc21a86450971014e00b800501aa05b400f802900a618f425f80830a0235d428b8bcb053e070c07c837f037a31441028d490b26167c02e4083802e000400280d701aa05b400f800f0052014c31e810f09fe00e45d8808301fe191409d4083801620ca01cc001000a035c27d8c0f001d007e0008005022e0434002802901ae012c5b08d67036e35641838e0d206a020c04784510591000600280d7003e000401c8ace8003007c5ae8001000a08041038095042a2d7c10180d515e908560bd80b716c10256002809506ad081e1008b5d000a2c5c1038af5005201741248b49040601945af42059116015c324879684070ed41fd888a84032d740ae819307ca0aec0ad83b70409000600f82010406) (ReplayFast.packedGroup 6 0x40928101000600140008125020237b400483f501f200f400681a103ea05e46ae400d819a353a000c00100120fd407c80330052005c01e83d707aa0e940704001804a00241fa81a102f23d7c5e7802900a6070c00d814d001a00f4000400d80120fa4016400980120694005816d001a00240d2800b02da00440368247000a049408081f518ae15940ce86611736038c61640118012001418e81370316061c015864703850026005802101f2004400482471d0600345a78d4f036e3512008c16d0013006402b899700b20014004801080430064002831d026e056c010800b02da1d44528402181f200641a7802f00160d446a78bf1169e314c111809b01e6179c01d815f0e01006607c8019004e0084017831b006e0d2c5ad8574806f0d1c01c4021803203e401b8020807b0e2c18783a50d5900860028125020237b401040398262351201bc027033e00940028bcf0a023d7c00d812f05f6013c069402781f2002c1238021001b00941a78bcf00da1984002800d002900866a2802f02610066005816d01f200840b683d701ba0062010c3e5099a14243288595010d00663b08088800b13f427d80050362001a002c007000a1a7c002831b09fa008427d86f4800b007c27e8027004213ec00381b1006e00642148039000a1bea01bc037004e000a01cc4fb09fa007c00381b1004e008400c8429000a115201bc4fb09fa001c0d8811503720e8c358837502c5006601384fb063a3fac18c81d8801304dc00581eb19b20024445854f05e10026156801902d2002406480e6806b12144d3848510ba03ec19681888007012c001402f81a2000a014c0d70005009e08b8002804b043c0014021821a000a00fc0290005001e00180070632003c21a8437022e043c041401582da086c1d38f5f002a006a005c0d50005001e001800f022e002c014801f01de05fc2e6849301ca3d94003401f8006007c00784670c9e009c08b800b005e07cc0fe81db01b212f421986030a9202ec21985ff0c3e17f46c0864b0ce62ec424d848d091600945bf8b07192232541b3802106b617542eb85290a762714108860a804b133401a8025036e2dec02383e5021201e42848c3917820b4407981ac806b2c041d983b7161201e4561402f804e007c0518c7718e606dc01f8d9115f9009e001801f001e002c01480a31bda112407581771d3a091c706819303fa17340d38c7918fa140c638401f801e0d3c005801f03fa0c742e6803e803f000c00f80d502d9007e1a7800f8006028c007801f022a057406a80d1082a0f940bd82bb02b600bc6838d11076e2f6a00fc00f063a002c0fe85cd03a1003e7af8033003e003c1d1800900b9003e00180d70052003c025810d089e0b2200fc00300663d7c06b802901a20354051811502e201a40b6821b0202007c1d38543002a05a42f780bd0fba05bc7ce822f01da0b3405f84870e1e03f200fc00301aa01b41f281710202130406b8115006600a418f817721c6009c0c482bb01de1db4093401980ba0002005c0a30016006418e8177006a001c3d18071003e124c5468c02806b000c1fa802901fa05643ff832d01fd007e00387b48033002c1fa801387460002005c3f5063600240008da5013e0eaa004c31b00e9001627e84fb0292085c0fc8df303ed000e002800b00060d3c09a40038016000c1a78004800701ec0058019000a04a402084fd096a040c001801306460ecc00f8d3907160194187805f05d6044c004401f800601ec00983b3076e010408180190322025c0458be68027007c0228019000a0e246fd4003803e000c0f98cf88017007c009800a803f000c0514013803e000c0518019002600d401b81b3005f00bc4188213013900de00181f2806b02c467a401380060014051801904ba004c0f98cee8027001400c825d1a46348400983b517c2042c1eb401f800a102c0f440038006040c009803509f613f40d8801f0dea1a7a00fc0030636004e01b80930015000e0098003011a032a001c013000607040654003808600e4009803d003e000c00c805500c60cf4028820f092d015624880c480a3019c0d180a7030d010e01c80130216007c14f905b02560a5a01cc013021600f40d3816904be03e402a8dc0802700f400f80190006010c15281a702d203e4104806100a202d406d828d0026045409a8b8f00ee2bb408c81d700720554397855b0e1d0146033910f00c60cf4053807302b6066459040438086006424840438032010c0288dfa80c743f457f80771d250146021803d00fa023403f83930712064a021c03d0006019c00c8051008601ac885806300e501ae035808d00fa010c0018019003e00240338051007a0e2c037807f81ee3412037c29f022a00d425a8d410282000c03381c903962bfc586812317c60c0c5a2406b8006006400f8009053e416c01e806b022a00d425a8d41052e06a4037820d012204b420b406f820a036a035c043000600640338051007a01ec03980630b6a036a031c06b0242066404040438006006400f800900ce014401e81c1038a018c1538d41096a00d408a807b07e601cc0358041032e01dc0f781cf008501ae09180850171018e0e080af1a09010e0e281c1054e350425a823b006a05cc0ef403d803e0064001803d038207140ba80ab03c60a9c02180cf00c600246a084b5047600d402081df00ee)) (q (ReplayFast.packedGroup 3 0x91c036801101da1c4409c82cd030618540db8ad5147e0edc42a4011801a002c0b680090aca00a40078c450245001e005816d000200140e68edb000d00360148009001a0f541868011062605941ab4011801a0f540088371009a4032008c00900450036004800d00b6008c004865a801b0034000829f000d0036002800100120bac25a81248013000c012800100120c6c00381f10d3e03040d58145003e05a403081fe8013000c0008005000e2e3c0058009002a3a4c0018467000e07c400080050852002c5c7802515ca2b84122829303ad00260038001000a2e3c00940038002001405280068003007c00584dd000a) (ReplayFast.packedGroup 2 0x14004800102020492000c009001a002c0b681710206000401480030aca001c189800f03e21a7c248809900c2012400881230db200c4127803480230024017800b02da091c6b08b6b18162e8c6b783b7003a00ea003c00300020014003817702e62e3c7024007801a001c004802902e2040c017800b02da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23873 : (runProg 6 (evenMask 217) (s23873,get4 s23873 0) p23873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h52 h54 h56 h63 h64 h76 h84 h90 h106 h107 h108 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u76 (R u74 Z470 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z479 74) 76) 106)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s23873 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5007 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R (R Z5621 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2477 u64 64),(R Z7284 u40 40),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3778⟩,⟨⟨(R u71 Z325 71),(R Z5136 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6089,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2825,(R Z7524 u28 28),Z2825,Z2825⟩,(R Z4103 u78 78)⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z6799,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7713 u40 40),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,Z4342⟩,⟨⟨Z941,Z5443,Z941,Z941⟩,⟨(R u7 Z1995 7),(R Z6957 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3524,Z4688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5057 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5676 u107 107) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2518 57),(R (R Z7357 u28 28) u40 40),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3828⟩,⟨⟨(R u71 Z361 71),(R (R Z5183 u84 84) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1541 126),(R (R Z6673 u40 40) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7566 u52 52),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,(R Z4147 u84 84)⟩,⟨⟨Z778,(R Z5333 u90 90),Z778,Z778⟩,⟨(R u98 (R Z1761 u66 66) 98),Z6822,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z3339,(R (R Z7750 u28 28) u108 108),Z3339,Z3339⟩,Z4422⟩,⟨⟨Z1023,Z5489,Z1023,Z1023⟩,⟨Z2074,(R (R Z7032 u52 52) u108 108),Z2074,Z2074⟩,Z3574,(R (R Z4919 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5079 u84 84) u90 90) u107 107),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),(R Z5734 u117 117),(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2632,(R Z7418 u40 40),Z2632,Z2632⟩,Z3874⟩,⟨⟨(R Z514 u12 12),Z5216,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1591,Z6748,Z1591,Z1591⟩,⟨Z3018,(R Z7601 u108 108),Z3018,Z3018⟩,(R Z4218 u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5361 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z6845 u28 28),Z1827,Z1827⟩,⟨Z3385,(R Z7778 u108 108),Z3385,Z3385⟩,Z4486⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5528 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2247,Z7208,Z2247,Z2247⟩,Z3618,(R (R Z4950 u78 78) u90 90)⟩⟩,⟨⟨⟨Z268,(R Z5102 u84 84),Z268,Z268⟩,⟨Z1385,(R Z5809 u107 107),Z1385,Z1385⟩,⟨Z2706,(R Z7491 u28 28),Z2706,Z2706⟩,(R Z3939 u107 107)⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R Z5249 u107 107),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1640,Z6772,Z1640,Z1640⟩,⟨(R (R Z3092 u52 52) u64 64),Z7636,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4290 u90 90)⟩,⟨⟨Z879,(R (R Z5404 u90 90) u117 117),Z879,Z879⟩,⟨(R u109 Z1902 109),(R (R Z6876 u40 40) u52 52),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z3458,(R Z7832 u52 52),Z3458,Z3458⟩,(R Z4602 u107 107)⟩,⟨⟨Z1128,Z5579,Z1128,Z1128⟩,⟨(R u62 Z2364 62),(R Z7250 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3716,(R Z4977 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5024 u78 78) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1175 71),Z5641,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2488,(R Z7290 u52 52),Z2488,Z2488⟩,Z3786⟩,⟨⟨(R u71 Z329 71),(R Z5146 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1475,(R Z6329 u40 40),Z1475,Z1475⟩,⟨(R u56 Z2831 56),(R (R Z7529 u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4114 u78 78)⟩,⟨⟨(R u71 Z740 71),(R Z5314 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6803,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7717,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4355 u117 117)⟩,⟨⟨Z961,Z5449,Z961,Z961⟩,⟨(R u71 Z2010 71),(R Z6969 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3531,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5062 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1235,(R Z5689 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2547 121),(R Z7378 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u71 Z365 71),(R Z5195 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u63 Z1557 63),Z6705,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2939 57),(R Z7584 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4169 u84 84)⟩,⟨⟨(R Z784 u12 12),(R (R Z5343 u90 90) u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1771,Z6832,Z1771,Z1771⟩,⟨Z3353,(R (R Z7754 u28 28) u40 40),Z3353,Z3353⟩,(R Z4435 u107 107)⟩,⟨⟨Z1051,Z5497,Z1051,Z1051⟩,⟨(R Z2080 u120 120),Z7179,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3591,(R Z4930 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,⟨Z2645,Z7437,Z2645,Z2645⟩,Z3878⟩,⟨⟨(R u76 Z525 76),Z5223,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1603 u127 127),(R Z6754 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z3022 57),(R Z7614 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z849 65),(R (R Z5369 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1847 98),(R Z6851 u40 40),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3405,(R (R Z7787 u40 40) u108 108),Z3405,Z3405⟩,Z4506⟩,⟨⟨Z1109,Z5537,Z1109,Z1109⟩,⟨(R Z2263 u42 42),(R Z7217 u28 28),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3644,(R Z4955 u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z5113 u84 84),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨(R Z2716 u84 84),(R Z7499 u52 52),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R (R Z4058 u78 78) u90 90)⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z5261,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,⟨Z1646,(R Z6777 u52 52),Z1646,Z1646⟩,⟨Z3104,Z7677,Z3104,Z3104⟩,(R Z4295 u90 90)⟩,⟨⟨Z885,(R (R Z5413 u90 90) u117 117),Z885,Z885⟩,⟨(R (R (R Z1945 u34 34) u40 40) u54 54),(R Z6881 u52 52),(R (R (R Z1945 u34 34) u40 40) u54 54),(R (R (R Z1945 u34 34) u40 40) u54 54)⟩,⟨Z3472,(R (R Z7845 u40 40) u108 108),Z3472,Z3472⟩,(R Z4615 u107 107)⟩,⟨⟨(R u7 Z1137 7),Z5591,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u63 Z2407 63),(R Z7256 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3727,(R Z4985 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5038 u78 78) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 Z1195 56),(R Z5654 u107 107),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7316 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3803⟩,⟨⟨(R u71 Z333 71),(R (R Z5163 u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1487,Z6521,Z1487,Z1487⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7548 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5320 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z6807,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z3306 126),(R (R Z7728 u52 52) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4386 u107 107)⟩,⟨⟨(R Z968 u84 84),Z5458,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6988 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3550,(R (R Z4906 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5068 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5698 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7389 u40 40),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3860⟩,⟨⟨(R u71 Z369 71),(R Z5201 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1569 63),Z6718,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7590 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4182 u84 84)⟩,⟨⟨Z804,(R (R Z5348 u90 90) u117 117),Z804,Z804⟩,⟨Z1790,Z6836,Z1790,Z1790⟩,⟨Z3372,(R (R Z7762 u28 28) u40 40),Z3372,Z3372⟩,Z4450⟩,⟨⟨(R Z1072 u117 117),Z5509,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2191,(R Z7186 u52 52),Z2191,Z2191⟩,Z3609,(R (R Z4939 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5090 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5796 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2661,(R Z7456 u40 40),Z2661,Z2661⟩,Z3882⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z5235,(R u76 (R u74 Z575 74) 76),(R u76 (R u74 Z575 74) 76)⟩,⟨Z1614,(R Z6760 u108 108),Z1614,Z1614⟩,⟨(R u57 Z3032 57),(R Z7624 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5385 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1857 98),(R Z6864 u40 40),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3428,(R Z7794 u52 52),Z3428,Z3428⟩,Z4529⟩,⟨⟨Z1115,(R (R Z5555 u107 107) u117 117),Z1115,Z1115⟩,⟨(R (R Z2268 u12 12) u42 42),Z7227,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3656,(R (R Z4962 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5121 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u76 Z1426 76),(R Z5853 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7513,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4071 u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z5279 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,Z6782,Z1652,Z1652⟩,⟨(R Z3119 u122 122),(R Z7691 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5425,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u98 Z1951 98),Z6906,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3500,(R Z4659 u117 117)⟩,⟨⟨(R u7 Z1145 7),Z5596,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u109 Z2431 109),(R Z7263 u52 52),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3758,(R Z4991 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5045 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1203,Z5661,Z1203,Z1203⟩,⟨Z2507,Z7346,Z2507,Z2507⟩,Z3809⟩,⟨⟨(R u7 Z337 7),(R Z5176 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1497 u125 125),(R Z6633 u40 40),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7558 u40 40),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4138 u84 84)⟩,⟨⟨Z761,(R Z5325 u90 90),Z761,Z761⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z6814 u108 108),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z3324,(R (R Z7736 u28 28) u40 40),Z3324,Z3324⟩,(R Z4407 u117 117)⟩,⟨⟨Z976,(R Z5475 u107 107),Z976,Z976⟩,⟨Z2058,(R Z7007 u52 52),Z2058,Z2058⟩,Z3568,(R (R Z4914 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5074 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5720 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u98 Z2602 98),Z7404,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3864⟩,⟨⟨(R u1 Z401 1),(R Z5206 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1582,Z6724,Z1582,Z1582⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7594 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,Z4195⟩,⟨⟨(R u1 Z817 1),(R Z5356 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z6841 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3378,(R (R Z7766 u28 28) u52 52),Z3378,Z3378⟩,Z4463⟩,⟨⟨Z1079,Z5516,Z1079,Z1079⟩,⟨Z2204,Z7199,Z2204,Z2204⟩,Z3614,(R (R Z4945 u78 78) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5096 u84 84),Z247,Z247⟩,⟨Z1373,(R Z5802 u107 107),Z1373,Z1373⟩,⟨Z2665,(R (R Z7479 u40 40) u108 108),Z2665,Z2665⟩,Z3886⟩,⟨⟨(R u76 Z589 76),Z5242,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1633,Z6767,Z1633,Z1633⟩,⟨(R u121 Z3048 121),(R (R Z7628 u52 52) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4271 u90 90)⟩,⟨⟨Z875,(R Z5398 u90 90),Z875,Z875⟩,⟨Z1871,(R Z6870 u108 108),Z1871,Z1871⟩,⟨Z3452,(R (R Z7825 u40 40) u52 52),Z3452,Z3452⟩,Z4546⟩,⟨⟨Z1124,Z5570,Z1124,Z1124⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7244 u108 108),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3671,(R Z4968 u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5131 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6013 u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2815 126),Z7519,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4086 u78 78) u107 107)⟩,⟨⟨(R u7 Z716 7),Z5293,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R Z6791 u52 52),Z1656,Z1656⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R Z7695 u28 28) u52 52),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩,Z4322⟩,⟨⟨Z917,Z5436,Z917,Z917⟩,⟨(R Z1974 u110 110),(R Z6944 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3517,(R Z4677 u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z5604 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2458,(R Z7276 u52 52),Z2458,Z2458⟩,Z3763,(R Z4997 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5008 u78 78) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1171 71),Z5632,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7287 u108 108),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3780⟩,⟨⟨(R u71 Z326 71),(R Z5141 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6097,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u56 Z2826 56),(R (R Z7526 u28 28) u40 40),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4106 u78 78) u117 117)⟩,⟨⟨(R u7 Z725 7),Z5305,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z6800,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u63 Z3231 63),(R Z7714 u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4346⟩,⟨⟨Z943,(R Z5445 u107 107),Z943,Z943⟩,⟨(R u7 Z1996 7),Z6959,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3527,(R Z4695 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5058 u84 84),Z88,Z88⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5678 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2535 121),(R (R Z7358 u28 28) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3829⟩,⟨⟨(R u71 Z362 71),(R Z5185 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z6677 u40 40),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7568 u28 28),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z779 u12 12),(R (R Z5336 u90 90) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1765,(R Z6825 u108 108),Z1765,Z1765⟩,⟨Z3341,(R Z7751 u28 28),Z3341,Z3341⟩,Z4426⟩,⟨⟨Z1032,(R Z5490 u117 117),Z1032,Z1032⟩,⟨(R Z2077 u120 120),(R Z7036 u52 52),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3575,(R (R Z4921 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5081 u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5736,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R Z2634 u52 52),(R Z7419 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3875⟩,⟨⟨(R Z515 u12 12),Z5217,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1600,Z6750,Z1600,Z1600⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7602,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,Z4227⟩,⟨⟨(R u65 Z843 65),(R Z5366 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u52 52),(R (R Z6846 u28 28) u52 52),(R (R (R Z1839 u34 34) u40 40) u52 52),(R (R (R Z1839 u34 34) u40 40) u52 52)⟩,⟨Z3386,Z7779,Z3386,Z3386⟩,Z4490⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5530,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2248,(R Z7210 u40 40),Z2248,Z2248⟩,Z3619,(R Z4952 u78 78)⟩⟩,⟨⟨⟨Z269,(R (R Z5106 u84 84) u107 107),Z269,Z269⟩,⟨Z1386,(R (R Z5812 u107 107) u117 117),Z1386,Z1386⟩,⟨(R Z2713 u120 120),Z7494,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨Z654,Z5251,Z654,Z654⟩,⟨Z1642,Z6773,Z1642,Z1642⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7639 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4291 u90 90)⟩,⟨⟨Z880,(R Z5406 u90 90),Z880,Z880⟩,⟨(R Z1920 u117 117),(R Z6878 u108 108),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3469,(R (R Z7838 u52 52) u108 108),Z3469,Z3469⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z1129,(R Z5582 u117 117),Z1129,Z1129⟩,⟨(R u62 Z2368 62),(R (R Z7252 u28 28) u40 40),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3718,(R Z4979 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5025 u78 78) u107 107) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1182,(R Z5643 u117 117),Z1182,Z1182⟩,⟨Z2489,(R Z7292 u52 52),Z2489,Z2489⟩,Z3787⟩,⟨⟨(R u71 Z330 71),(R (R Z5158 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1476,Z6337,Z1476,Z1476⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z7530 u28 28),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4115 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5315 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6804 u52 52),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7723 u40 40) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4362⟩,⟨⟨(R Z964 u84 84),(R Z5450 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2012 71),(R Z6978 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3534,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5064 u84 84) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1239 57),Z5691,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2548 121),Z7380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u71 Z366 71),(R Z5196 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1559,Z6714,Z1559,Z1559⟩,⟨(R u57 Z2941 57),(R Z7586 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u76 Z790 76),(R Z5345 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1773,Z6833,Z1773,Z1773⟩,⟨Z3355,(R (R (R Z7759 u28 28) u40 40) u108 108),Z3355,Z3355⟩,Z4442⟩,⟨⟨Z1054,(R Z5499 u117 117),Z1054,Z1054⟩,⟨(R Z2081 u120 120),Z7181,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3593,(R Z4931 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5086 u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1360,(R Z5743 u117 117),Z1360,Z1360⟩,⟨Z2646,(R Z7440 u108 108),Z2646,Z2646⟩,Z3879⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z5228,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,⟨(R Z1604 u127 127),Z6755,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7615,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4247⟩,⟨⟨(R u65 Z851 65),(R Z5371 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1850,(R Z6852 u108 108),Z1850,Z1850⟩,⟨Z3422,(R Z7788 u40 40),Z3422,Z3422⟩,Z4508⟩,⟨⟨Z1112,(R Z5538 u117 117),Z1112,Z1112⟩,⟨(R (R Z2264 u12 12) u42 42),Z7220,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3645,(R (R Z4957 u78 78) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R Z5115 u84 84),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1391,(R Z5843 u117 117),Z1391,Z1391⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7508 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4062 u78 78)⟩,⟨⟨(R Z676 u30 30),Z5262,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,Z6778,Z1649,Z1649⟩,⟨Z3106,(R (R Z7683 u52 52) u108 108),Z3106,Z3106⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨Z887,Z5419,Z887,Z887⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z6883 u52 52),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3473,(R (R Z7848 u40 40) u52 52),Z3473,Z3473⟩,Z4650⟩,⟨⟨(R u7 Z1139 7),Z5592,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u63 Z2418 63),Z7258,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3729,(R Z4986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5040 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1197 56),Z5656,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7322 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3805⟩,⟨⟨Z334,(R Z5172 u84 84),Z334,Z334⟩,⟨Z1490,Z6529,Z1490,Z1490⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7550 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5321 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z6808 u28 28),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7729 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,Z4394⟩,⟨⟨Z969,(R Z5460 u117 117),Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z6990 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3563,(R (R Z4909 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5069 u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1253 57),Z5700,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R Z7393 u52 52) u108 108),(R (R (R Z2586 u34 34) u52 52) u54 54),(R (R (R Z2586 u34 34) u52 52) u54 54)⟩,Z3861⟩,⟨⟨(R u71 Z370 71),(R Z5202 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1574,Z6719,Z1574,Z1574⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4183 u84 84)⟩,⟨⟨(R Z808 u78 78),(R Z5350 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1791,(R Z6837 u52 52),Z1791,Z1791⟩,⟨Z3373,(R (R Z7763 u28 28) u108 108),Z3373,Z3373⟩,(R Z4454 u117 117)⟩,⟨⟨(R Z1075 u117 117),(R Z5512 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2194,Z7193,Z2194,Z2194⟩,Z3610,(R (R Z4940 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5091 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),(R Z5797 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2662,(R Z7459 u52 52),Z2662,Z2662⟩,Z3883⟩,⟨⟨(R u76 (R u74 Z583 74) 76),(R Z5238 u107 107),(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6761,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3033 57),(R (R Z7625 u40 40) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4264 u90 90)⟩,⟨⟨Z859,(R (R (R Z5386 u90 90) u107 107) u117 117),Z859,Z859⟩,⟨(R u98 Z1860 98),(R Z6865 u108 108),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z3430,(R Z7796 u52 52),Z3430,Z3430⟩,Z4530⟩,⟨⟨Z1116,Z5566,Z1116,Z1116⟩,⟨(R u109 Z2336 109),(R Z7238 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3663,(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5122 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1427,Z5855,Z1427,Z1427⟩,⟨(R (R Z2741 u54 54) u61 61),Z7515,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4074 u78 78)⟩,⟨⟨(R u7 Z710 7),(R Z5280 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1653,Z6786,Z1653,Z1653⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7692 u28 28) u40 40),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,Z4315⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5426,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1962 98),(R Z6912 u40 40),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3501,Z4666⟩,⟨⟨(R u7 Z1146 7),(R Z5599 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7272,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3759,(R (R Z4993 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z5047 u78 78) u117 117),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1210,(R Z5673 u107 107),Z1210,Z1210⟩,⟨(R u57 Z2509 57),(R Z7349 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨(R u7 Z339 7),(R Z5178 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1498 u125 125),Z6641,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R Z7559 u40 40) u52 52),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩,(R Z4139 u84 84)⟩,⟨⟨Z762,(R Z5327 u90 90),Z762,Z762⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z6816 u52 52),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨Z3326,(R (R Z7737 u28 28) u108 108),Z3326,Z3326⟩,(R Z4408 u117 117)⟩,⟨⟨Z982,(R Z5476 u107 107),Z982,Z982⟩,⟨Z2061,(R Z7020 u52 52),Z2061,Z2061⟩,Z3569,(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5075 u84 84) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5721 u107 107) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u98 Z2605 98),(R Z7406 u40 40),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3866⟩,⟨⟨(R Z410 u10 10),Z5210,(R Z410 u10 10),(R Z410 u10 10)⟩,⟨Z1584,Z6725,Z1584,Z1584⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7595 u28 28) u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4202⟩,⟨⟨(R u1 Z823 1),(R Z5357 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R Z6842 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3380,(R Z7767 u28 28),Z3380,Z3380⟩,Z4470⟩,⟨⟨Z1082,Z5521,Z1082,Z1082⟩,⟨Z2207,Z7202,Z2207,Z2207⟩,Z3615,(R (R Z4946 u78 78) u90 90)⟩⟩,⟨⟨⟨Z262,(R Z5097 u84 84),Z262,Z262⟩,⟨Z1375,(R (R Z5803 u107 107) u117 117),Z1375,Z1375⟩,⟨Z2694,(R Z7483 u108 108),Z2694,Z2694⟩,(R Z3899 u78 78)⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5243 u117 117),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1634,Z6768,Z1634,Z1634⟩,⟨(R u121 Z3059 121),(R Z7629 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z876,(R (R Z5399 u90 90) u117 117),Z876,Z876⟩,⟨Z1894,(R Z6872 u52 52),Z1894,Z1894⟩,⟨Z3454,(R Z7827 u108 108),Z3454,Z3454⟩,Z4547⟩,⟨⟨Z1125,(R Z5573 u117 117),Z1125,Z1125⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z7246 u52 52),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3672,(R Z4972 u78 78)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5132 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1447,Z6017,Z1447,Z1447⟩,⟨(R u126 Z2816 126),(R Z7520 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4097 u78 78)⟩,⟨⟨(R u7 Z719 7),Z5296,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1657,Z6794,Z1657,Z1657⟩,⟨(R u126 Z3201 126),(R Z7696 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4326⟩,⟨⟨Z926,Z5437,Z926,Z926⟩,⟨(R u7 Z1990 7),Z6952,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3519,(R Z4679 u117 117)⟩,⟨⟨(R u71 Z1163 71),Z5606,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2461,Z7277,Z2461,Z2461⟩,Z3764,(R (R Z4998 u78 78) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5010 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1172 71),Z5638,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7288 u52 52) u108 108),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3783⟩,⟨⟨(R u71 Z327 71),(R Z5142 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6213 u40 40),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7527 u28 28) u108 108),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R (R Z4107 u78 78) u117 117)⟩,⟨⟨(R u71 Z733 71),(R Z5308 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R Z6801 u40 40),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7715,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4350⟩,⟨⟨Z954,Z5447,Z954,Z954⟩,⟨(R u7 Z1997 7),(R Z6961 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3528,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5687,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2541 121),Z7363,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3830⟩,⟨⟨(R u71 Z363 71),(R (R Z5188 u84 84) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R (R Z6681 u40 40) u52 52),Z1553,Z1553⟩,⟨(R u57 Z2935 57),(R Z7578 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z5340 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,(R Z6829 u28 28),Z1767,Z1767⟩,⟨Z3351,(R (R Z7752 u28 28) u52 52),Z3351,Z3351⟩,Z4427⟩,⟨⟨Z1044,Z5492,Z1044,Z1044⟩,⟨Z2078,Z7173,Z2078,Z2078⟩,Z3579,(R Z4925 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z5082 u84 84) u90 90),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨(R Z2635 u52 52),(R Z7421 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3876⟩,⟨⟨(R Z518 u12 12),(R Z5218 u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1601 u127 127),Z6751,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z3020 57),(R Z7603 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4231⟩,⟨⟨(R u65 Z845 65),(R Z5367 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1844 u34 34) u40 40) u52 52),(R Z6847 u28 28),(R (R (R Z1844 u34 34) u40 40) u52 52),(R (R (R Z1844 u34 34) u40 40) u52 52)⟩,⟨Z3388,(R Z7780 u52 52),Z3388,Z3388⟩,Z4494⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5535,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2250,(R Z7211 u108 108),Z2250,Z2250⟩,Z3620,(R Z4953 u78 78)⟩⟩,⟨⟨⟨Z270,(R Z5108 u84 84),Z270,Z270⟩,⟨Z1388,Z5838,Z1388,Z1388⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7496 u40 40),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4051 u78 78) u84 84)⟩,⟨⟨Z656,Z5253,Z656,Z656⟩,⟨Z1643,(R Z6775 u108 108),Z1643,Z1643⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7641 u52 52),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4292 u90 90)⟩,⟨⟨Z881,(R (R Z5408 u90 90) u117 117),Z881,Z881⟩,⟨Z1924,(R (R Z6879 u52 52) u108 108),Z1924,Z1924⟩,⟨Z3470,(R (R Z7843 u40 40) u108 108),Z3470,Z3470⟩,(R Z4613 u107 107)⟩,⟨⟨(R u7 Z1132 7),Z5587,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2401,(R (R Z7253 u28 28) u108 108),Z2401,Z2401⟩,Z3719,(R Z4980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5027 u78 78) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u56 Z1191 56),Z5645,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2490,Z7298,Z2490,Z2490⟩,Z3789⟩,⟨⟨(R u71 Z331 71),(R (R Z5159 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1481,Z6357,Z1481,Z1481⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7534 u40 40),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5316 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z6805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z3302 126),(R (R Z7725 u40 40) u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4371⟩,⟨⟨(R Z966 u84 84),Z5452,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6980 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3545,(R (R Z4904 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5694 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2560,(R Z7381 u52 52),Z2560,Z2560⟩,Z3858⟩,⟨⟨(R u71 Z367 71),(R Z5197 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1560 63),Z6716,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2946 57),Z7587,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u76 Z802 76),(R Z5346 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1787,(R Z6834 u40 40),Z1787,Z1787⟩,⟨Z3357,(R (R Z7760 u28 28) u40 40),Z3357,Z3357⟩,Z4443⟩,⟨⟨Z1060,Z5501,Z1060,Z1060⟩,⟨(R Z2082 u120 120),(R Z7183 u40 40),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3594,(R (R Z4933 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5088 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1361,Z5745,Z1361,Z1361⟩,⟨Z2649,(R Z7442 u52 52),Z2649,Z2649⟩,Z3880⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z5231 u117 117),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R Z1605 u127 127),Z6757,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7616 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4254 u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R Z5383 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,Z6853,Z1851,Z1851⟩,⟨Z3425,(R Z7791 u108 108),Z3425,Z3425⟩,(R Z4518 u107 107)⟩,⟨⟨Z1113,Z5540,Z1113,Z1113⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z7222 u40 40),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3649,(R Z4959 u78 78)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z5118 u84 84) u107 107),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7510 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4067 u78 78)⟩,⟨⟨(R (R Z677 u10 10) u30 30),Z5263,(R (R Z677 u10 10) u30 30),(R (R Z677 u10 10) u30 30)⟩,⟨Z1650,Z6779,Z1650,Z1650⟩,⟨Z3115,(R Z7688 u28 28),Z3115,Z3115⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z897,(R Z5422 u107 107),Z897,Z897⟩,⟨(R (R Z1949 u34 34) u54 54),Z6903,(R (R Z1949 u34 34) u54 54),(R (R Z1949 u34 34) u54 54)⟩,⟨Z3489,(R (R Z7849 u52 52) u108 108),Z3489,Z3489⟩,Z4654⟩,⟨⟨(R u7 Z1141 7),Z5593,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u63 Z2420 63),(R Z7261 u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3732,(R (R Z4987 u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5042 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1200 56),Z5658,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7325,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3806⟩,⟨⟨(R u7 Z335 7),(R Z5173 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1495 u125 125),(R (R Z6549 u28 28) u40 40),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7553 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5322 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 (R u98 Z1743 98) 106),Z6811,(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨Z3318,(R Z7732 u52 52),Z3318,Z3318⟩,Z4396⟩,⟨⟨Z971,Z5462,Z971,Z971⟩,⟨(R u71 Z2022 71),(R (R Z6996 u28 28) u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3564,(R (R Z4910 u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5071 u84 84),Z141,Z141⟩,⟨(R u57 Z1254 57),(R Z5703 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u98 Z2589 98),Z7398,(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3862⟩,⟨⟨Z386,(R Z5203 u90 90),Z386,Z386⟩,⟨Z1580,Z6720,Z1580,Z1580⟩,⟨(R u121 Z2957 121),(R (R Z7592 u28 28) u40 40),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4191 u90 90)⟩,⟨⟨Z811,(R Z5352 u90 90),Z811,Z811⟩,⟨(R Z1813 u107 107),Z6838,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3375,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3375,Z3375⟩,(R Z4455 u117 117)⟩,⟨⟨Z1076,Z5514,Z1076,Z1076⟩,⟨Z2196,Z7195,Z2196,Z2196⟩,Z3611,(R (R Z4941 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5093 u84 84) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1369,(R (R Z5798 u107 107) u117 117),Z1369,Z1369⟩,⟨Z2663,Z7471,Z2663,Z2663⟩,Z3884⟩,⟨⟨(R u76 (R u74 Z584 74) 76),Z5240,(R u76 (R u74 Z584 74) 76),(R u76 (R u74 Z584 74) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6762 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3034 57),(R Z7626 u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4266 u90 90)⟩,⟨⟨Z864,(R (R Z5388 u90 90) u107 107),Z864,Z864⟩,⟨Z1863,Z6866,Z1863,Z1863⟩,⟨Z3443,(R (R Z7823 u40 40) u108 108),Z3443,Z3443⟩,Z4535⟩,⟨⟨Z1118,Z5567,Z1118,Z1118⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z7241,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3665,(R Z4966 u78 78)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5125 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u76 Z1430 76),(R Z5858 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7517 u40 40),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4078 u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z5283 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1654,(R Z6788 u40 40),Z1654,Z1654⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7693 u28 28) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩,Z4318⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z5431,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u98 Z1963 98),(R Z6913 u108 108),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3505,Z4667⟩,⟨⟨(R u7 Z1148 7),Z5602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2454,(R Z7273 u40 40),Z2454,Z2454⟩,Z3760,(R Z4995 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5049 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1222,(R Z5674 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2512 57),(R Z7353 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3826⟩,⟨⟨(R u7 Z340 7),(R (R Z5179 u84 84) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1530 126),(R Z6653 u40 40),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7561 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R Z4142 u84 84)⟩,⟨⟨Z773,(R Z5328 u90 90),Z773,Z773⟩,⟨(R u106 (R u98 Z1752 98) 106),Z6818,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨Z3333,(R Z7740 u28 28),Z3333,Z3333⟩,Z4414⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5479 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2067,(R Z7023 u108 108),Z2067,Z2067⟩,Z3570,(R (R Z4916 u78 78) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5076 u84 84) u90 90),Z164,Z164⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z5723 u107 107),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R Z2608 u122 122),Z7412,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3868⟩,⟨⟨Z493,(R Z5213 u107 107),Z493,Z493⟩,⟨Z1585,(R Z6727 u108 108),Z1585,Z1585⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4203⟩,⟨⟨(R u1 Z828 1),(R Z5358 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1817 u107 107),(R (R Z6843 u28 28) u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3382,(R (R Z7768 u28 28) u52 52),Z3382,Z3382⟩,(R Z4478 u107 107)⟩,⟨⟨Z1088,(R Z5523 u107 107),Z1088,Z1088⟩,⟨Z2212,Z7203,Z2212,Z2212⟩,Z3616,(R (R Z4947 u78 78) u90 90)⟩⟩,⟨⟨⟨Z265,(R (R Z5098 u84 84) u117 117),Z265,Z265⟩,⟨Z1376,(R Z5805 u107 107),Z1376,Z1376⟩,⟨Z2695,(R (R Z7484 u52 52) u108 108),Z2695,Z2695⟩,Z3907⟩,⟨⟨Z599,Z5245,Z599,Z599⟩,⟨Z1635,(R Z6769 u28 28),Z1635,Z1635⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7632 u52 52),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4286 u90 90)⟩,⟨⟨Z877,(R Z5401 u90 90),Z877,Z877⟩,⟨(R Z1897 u45 45),(R (R Z6874 u40 40) u108 108),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3455,(R (R Z7828 u52 52) u108 108),Z3455,Z3455⟩,(R Z4594 u107 107)⟩,⟨⟨Z1126,Z5575,Z1126,Z1126⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z7247,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3675,(R Z4973 u78 78)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5133 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1458,Z6057,Z1458,Z1458⟩,⟨(R u126 Z2818 126),Z7521,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4098 u78 78)⟩,⟨⟨(R u7 Z720 7),Z5298,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1658,Z6795,Z1658,Z1658⟩,⟨(R u126 Z3203 126),Z7698,(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4327⟩,⟨⟨Z938,Z5438,Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z6954 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3521,Z4686⟩,⟨⟨(R u71 Z1165 71),(R Z5619 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2467,(R Z7278 u40 40),Z2467,Z2467⟩,Z3775,(R Z5000 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5023 u78 78) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1174 71),(R Z5639 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7289 u108 108),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3784⟩,⟨⟨(R u71 Z328 71),(R Z5143 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6273 u40 40),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7528 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4113 u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z5313 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6802 u108 108),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7716 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4354 u117 117)⟩,⟨⟨Z958,Z5448,Z958,Z958⟩,⟨(R u71 Z2007 71),(R Z6967 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3530,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5061 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5688,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2542 121),(R Z7366 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3832⟩,⟨⟨(R u71 Z364 71),(R Z5193 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R Z6685 u40 40),Z1554,Z1554⟩,⟨(R u57 Z2936 57),Z7581,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4166 u84 84)⟩,⟨⟨(R Z783 u12 12),(R Z5341 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1770,Z6830,Z1770,Z1770⟩,⟨Z3352,(R Z7753 u28 28),Z3352,Z3352⟩,(R Z4434 u107 107)⟩,⟨⟨Z1046,(R Z5495 u117 117),Z1046,Z1046⟩,⟨(R Z2079 u120 120),(R Z7178 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3589,(R Z4926 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5083 u84 84) u90 90),Z194,Z194⟩,⟨Z1355,(R Z5739 u117 117),Z1355,Z1355⟩,⟨(R Z2638 u52 52),(R Z7429 u40 40),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3877⟩,⟨⟨Z519,Z5220,Z519,Z519⟩,⟨(R Z1602 u127 127),Z6753,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z3021 57),(R Z7613 u40 40),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4234⟩,⟨⟨(R u65 Z847 65),(R Z5368 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1845 98),Z6849,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3390,(R Z7785 u52 52),Z3390,Z3390⟩,(R Z4498 u117 117)⟩,⟨⟨Z1105,Z5536,Z1105,Z1105⟩,⟨Z2259,Z7216,Z2259,Z2259⟩,Z3642,(R Z4954 u78 78)⟩⟩,⟨⟨⟨Z289,(R Z5109 u84 84),Z289,Z289⟩,⟨Z1389,(R Z5839 u117 117),Z1389,Z1389⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7497 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4055 u78 78)⟩,⟨⟨Z667,Z5256,Z667,Z667⟩,⟨Z1644,Z6776,Z1644,Z1644⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7647 u28 28) u40 40),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4294 u90 90)⟩,⟨⟨Z882,(R Z5410 u90 90),Z882,Z882⟩,⟨Z1933,(R Z6880 u108 108),Z1933,Z1933⟩,⟨Z3471,(R (R (R Z7844 u40 40) u52 52) u108 108),Z3471,Z3471⟩,(R Z4614 u107 107)⟩,⟨⟨(R u7 Z1135 7),(R Z5589 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2406,(R Z7254 u28 28),Z2406,Z2406⟩,Z3725,(R (R Z4982 u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5036 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R Z5648 u117 117),Z1193,Z1193⟩,⟨Z2500,Z7313,Z2500,Z2500⟩,Z3801⟩,⟨⟨(R u71 Z332 71),(R (R Z5160 u84 84) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1485,(R Z6513 u40 40),Z1485,Z1485⟩,⟨(R u63 Z2836 63),(R Z7547 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5318 u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z6806,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z3303 126),(R Z7727 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4374⟩,⟨⟨(R Z967 u84 84),Z5457,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z6985,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3547,(R (R (R Z4905 u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1245 57),Z5696,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2581 u34 34) u52 52) u54 54),(R Z7383 u40 40),(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R (R Z2581 u34 34) u52 52) u54 54)⟩,Z3859⟩,⟨⟨(R u71 Z368 71),(R (R Z5199 u90 90) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1566 63),Z6717,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2947 57),(R Z7588 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u76 Z803 76),(R Z5347 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1788,(R Z6835 u108 108),Z1788,Z1788⟩,⟨Z3359,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3359,Z3359⟩,Z4446⟩,⟨⟨Z1070,(R Z5504 u117 117),Z1070,Z1070⟩,⟨(R u57 Z2099 57),(R Z7184 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3596,(R Z4935 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5089 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5748 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2660,(R (R Z7449 u28 28) u108 108),Z2660,Z2660⟩,Z3881⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z5233,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1606,(R Z6759 u40 40),Z1606,Z1606⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7623 u40 40) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4262 u90 90)⟩,⟨⟨(R u65 Z854 65),(R (R Z5384 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1856 98),(R Z6854 u52 52),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z3427,(R (R Z7792 u52 52) u108 108),Z3427,Z3427⟩,Z4527⟩,⟨⟨Z1114,(R Z5552 u107 107),Z1114,Z1114⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z7223 u108 108),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3651,(R Z4960 u78 78)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R Z5120 u84 84),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1393,(R Z5848 u117 117),Z1393,Z1393⟩,⟨Z2735,(R Z7512 u28 28),Z2735,Z2735⟩,(R Z4070 u78 78)⟩,⟨⟨Z705,Z5266,Z705,Z705⟩,⟨Z1651,Z6780,Z1651,Z1651⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7690 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,(R Z4306 u90 90)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),Z5424,(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R (R (R Z1950 u34 34) u40 40) u54 54),Z6905,(R (R (R Z1950 u34 34) u40 40) u54 54),(R (R (R Z1950 u34 34) u40 40) u54 54)⟩,⟨Z3498,(R (R Z7851 u52 52) u108 108),Z3498,Z3498⟩,(R Z4658 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z5594 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u109 Z2429 109),Z7262,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3756,(R Z4989 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5043 u78 78) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u56 Z1202 56),(R Z5659 u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7328 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3808⟩,⟨⟨(R u7 Z336 7),(R (R Z5174 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1496 u125 125),(R Z6581 u40 40),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7557 u40 40) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4134 u84 84)⟩,⟨⟨Z758,(R (R Z5323 u90 90) u117 117),Z758,Z758⟩,⟨(R u98 Z1744 98),(R Z6813 u40 40),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z3319,(R Z7734 u28 28),Z3319,Z3319⟩,Z4398⟩,⟨⟨Z973,(R Z5474 u107 107),Z973,Z973⟩,⟨(R u71 Z2023 71),(R (R Z6997 u28 28) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3566,(R (R (R Z4912 u78 78) u84 84) u107 107)⟩⟩,⟨⟨⟨Z157,(R (R Z5073 u84 84) u90 90),Z157,Z157⟩,⟨(R u121 Z1274 121),(R Z5719 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u98 Z2598 98),Z7400,(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3863⟩,⟨⟨(R u1 Z398 1),(R (R Z5204 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,(R Z6721 u28 28),Z1581,Z1581⟩,⟨(R u121 Z2962 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4194⟩,⟨⟨(R u1 Z814 1),(R (R Z5354 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z6839 u28 28),Z1814,Z1814⟩,⟨Z3376,(R (R Z7765 u28 28) u108 108),Z3376,Z3376⟩,Z4462⟩,⟨⟨Z1077,Z5515,Z1077,Z1077⟩,⟨Z2198,(R Z7198 u108 108),Z2198,Z2198⟩,Z3613,(R (R (R Z4943 u78 78) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5095 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1372,(R Z5800 u107 107),Z1372,Z1372⟩,⟨Z2664,(R Z7472 u52 52),Z2664,Z2664⟩,Z3885⟩,⟨⟨(R u76 (R u74 Z586 74) 76),Z5241,(R u76 (R u74 Z586 74) 76),(R u76 (R u74 Z586 74) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6765,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z3046 121),(R Z7627 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4270 u90 90)⟩,⟨⟨Z866,(R Z5397 u90 90),Z866,Z866⟩,⟨(R Z1869 u108 108),(R Z6867 u52 52),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3451,(R Z7824 u40 40),Z3451,Z3451⟩,(R Z4539 u117 117)⟩,⟨⟨Z1123,(R Z5568 u117 117),Z1123,Z1123⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z7242,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3670,(R Z4967 u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5129 u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u76 Z1439 76),(R Z5864 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7518 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4079 u78 78)⟩,⟨⟨(R u7 Z714 7),Z5292,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,(R Z6789 u108 108),Z1655,Z1655⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7694 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩,Z4319⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R Z5434 u107 107),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1966,(R Z6942 u108 108),Z1966,Z1966⟩,Z3512,Z4675⟩,⟨⟨(R u71 Z1158 71),Z5603,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2455,Z7275,Z2455,Z2455⟩,Z3762,(R Z4996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5052 u78 78) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1229 u84 84),(R Z5675 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2515 57),(R Z7355 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3827⟩,⟨⟨(R u7 Z342 7),(R Z5181 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u126 Z1535 126),Z6661,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R (R Z7562 u52 52) u108 108),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56)⟩,(R Z4146 u84 84)⟩,⟨⟨Z774,(R (R Z5331 u90 90) u107 107),Z774,Z774⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z6819 u28 28),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z3335,(R (R Z7749 u28 28) u40 40),Z3335,Z3335⟩,Z4415⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5488,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2071,(R Z7031 u108 108),Z2071,Z2071⟩,Z3572,(R (R (R Z4917 u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5077 u84 84) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5732,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2613,(R Z7413 u28 28),Z2613,Z2613⟩,Z3873⟩,⟨⟨Z512,Z5215,Z512,Z512⟩,⟨Z1590,(R Z6729 u52 52),Z1590,Z1590⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7600 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4206⟩,⟨⟨(R u1 Z830 1),(R (R Z5359 u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R (R Z6844 u28 28) u108 108),Z1818,Z1818⟩,⟨Z3384,(R Z7777 u40 40),Z3384,Z3384⟩,(R Z4480 u107 107)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5525,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2215,Z7204,Z2215,Z2215⟩,Z3617,(R (R (R Z4948 u78 78) u90 90) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5100 u84 84),Z267,Z267⟩,⟨Z1379,(R (R Z5807 u107 107) u117 117),Z1379,Z1379⟩,⟨Z2700,Z7490,Z2700,Z2700⟩,Z3923⟩,⟨⟨Z620,Z5247,Z620,Z620⟩,⟨Z1637,Z6770,Z1637,Z1637⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩,(R Z4288 u90 90)⟩,⟨⟨Z878,(R Z5403 u90 90),Z878,Z878⟩,⟨(R u109 Z1899 109),(R Z6875 u40 40),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z3456,(R Z7829 u108 108),Z3456,Z3456⟩,(R Z4598 u107 107)⟩,⟨⟨Z1127,(R Z5577 u117 117),Z1127,Z1127⟩,⟨(R u62 Z2362 62),(R Z7248 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3677,(R (R Z4975 u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5134 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1461,(R Z6081 u40 40),Z1461,Z1461⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7522 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4102 u78 78)⟩,⟨⟨(R u7 Z722 7),(R Z5299 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z6796 u28 28),Z1659,Z1659⟩,⟨(R u126 Z3208 126),(R Z7703 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4334 u107 107)⟩,⟨⟨Z940,(R Z5439 u117 117),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z6955 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3522,Z4687⟩,⟨⟨(R u71 Z1167 71),(R Z5620 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7283 u40 40) u108 108),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3776,(R Z5006 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23873 ok23873)
