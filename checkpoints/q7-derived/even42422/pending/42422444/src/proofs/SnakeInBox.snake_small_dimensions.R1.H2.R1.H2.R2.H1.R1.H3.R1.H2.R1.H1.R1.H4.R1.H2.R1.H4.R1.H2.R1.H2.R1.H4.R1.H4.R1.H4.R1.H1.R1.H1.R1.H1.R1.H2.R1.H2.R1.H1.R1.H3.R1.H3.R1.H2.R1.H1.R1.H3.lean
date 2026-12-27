import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s24061 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214255656) (lf 286725) (lf 286725)) (node (lf 11585104749883086422042) (lf 9150620998433449492552) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961617) (lf 90162772344854) (lf 123709890961617) (lf 123709890961617)) (lf 3318163)) (node (node (lf 1187975) (lf 8486403088396713525292) (lf 1187975) (lf 1187975)) (node (lf 14295867525) (lf 137997836353544) (lf 14295867525) (lf 14295867525)) (node (lf 61030076604459) (lf 891803990382428198) (lf 61030076604459) (lf 61030076604459)) (lf 1138728)) (node (node (lf 990895282651873420) (lf 1035951066443415604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14832738445) (lf 7305577260705321746440) (lf 14832738445) (lf 14832738445)) (lf 1728691) (lf 1053962168901124186)) (node (node (lf 24741897609229) (lf 8043735281518988918842) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426865737) (lf 7010429357724455305228) (lf 66526426865737) (lf 66526426865737)) (lf 3178765) (lf 102265050841116))) (node (node (node (lf 1597587) (lf 1035937872303685672) (lf 1597587) (lf 1597587)) (node (lf 35738356244535) (lf 8634112166567665778764) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 747682203089240090) (lf 15504007363) (lf 15504007363)) (lf 3359091)) (node (node (lf 12013756563) (lf 8634103141776224976940) (lf 12013756563) (lf 12013756563)) (node (lf 8486430125394151096454) (lf 101165002874900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693645) (lf 972874282441244714) (lf 7315693645) (lf 7315693645)) (lf 1105972)) (node (node (lf 1335331) (lf 9150422830154240180278) (lf 1335331) (lf 1335331)) (node (lf 6510223433) (lf 7010456377123196321800) (lf 6510223433) (lf 6510223433)) (lf 2023655) (lf 1117019160754192486)) (node (node (lf 1062952877763625100) (lf 126456320278586) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564368585) (lf 101164465258508) (lf 14564368585) (lf 14564368585)) (lf 3309863) (lf 8412670146501176623132))) (node (node (node (lf 1351813) (lf 1008926169741606952) (lf 1351813) (lf 1351813)) (node (lf 141300197744825) (lf 125358553464916) (lf 141300197744825) (lf 141300197744825)) (node (lf 6912794663) (lf 7969786158045244817434) (lf 6912794663) (lf 6912794663)) (lf 3383707)) (node (node (lf 14564139145) (lf 954865381221548084) (lf 14564139145) (lf 14564139145)) (node (lf 972891882211819656) (lf 1130517866014703642) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040902862) (lf 8781587036667273412678) (lf 16040902862) (lf 16040902862)) (lf 1026922978950807610)) (node (node (lf 94569074278532) (lf 112162400469046) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916739) (lf 7305649318299359805448) (lf 14295916739) (lf 14295916739)) (lf 1007725) (lf 981870486713860124)) (node (node (lf 3959873587) (lf 8265096213702441074752) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029675162) (lf 936849886958714892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408183) (lf 9150638988642703196188))) (node (node (node (lf 42334217805837) (lf 1117021358502264872) (lf 42334217805837) (lf 42334217805837)) (node (lf 14161600707) (lf 9150621011627589025888) (lf 14161600707) (lf 14161600707)) (node (lf 991335) (lf 114361557975072) (lf 991335) (lf 991335)) (lf 1116978478823964700)) (node (node (lf 8043618171440365453450) (lf 1117002666804314164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8634058123378647646346) (lf 138002669437008) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 679987) (lf 13422911560)) (node (node (lf 2751782949) (lf 8043645209526441345082) (lf 2751782949) (lf 2751782949)) (node (lf 9003002018649834406036) (lf 7674638242969750470664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445858999802391134396) (lf 1116978477548339228)) (node (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195727) (lf 972858889278324756) (lf 123710025195727) (lf 123710025195727)) (lf 3293515) (lf 116553870114856)))) (node (node (node (node (lf 1138821) (lf 1053944574500093992) (lf 1138821) (lf 1138821)) (node (lf 9224227824150620029082) (lf 136352864600136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942040) (lf 855775192826560534) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3514795)) (node (node (lf 113259362467974) (lf 8265060173910305767468) (lf 113259362467974) (lf 113259362467974)) (node (lf 954875284611940484) (lf 1130500272620437512) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1126030764565946594) (lf 7010555472807673069606) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 1035922481624170540)) (node (node (lf 270359) (lf 15301640244) (lf 270359) (lf 270359)) (node (lf 14966989007) (lf 747672307484508168) (lf 14966989007) (lf 14966989007)) (lf 958549) (lf 1026943869671735392)) (node (node (lf 59926672416805) (lf 9150539925943575281722) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101272277) (lf 76968632696844) (lf 15101272277) (lf 15101272277)) (lf 3195157) (lf 8412580074508629049372))) (node (node (node (lf 1409359877) (lf 1008918473160097832) (lf 1409359877) (lf 1409359877)) (node (lf 105565935583414) (lf 136353133035596) (lf 105565935583414) (lf 105565935583414)) (node (lf 8634112179769926238370) (lf 909811792090497050) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3449251)) (node (node (lf 46732801187861) (lf 128654404042796) (lf 46732801187861) (lf 46732801187861)) (node (lf 44535120453641) (lf 137999715434518) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726093) (lf 1071965570347876394) (lf 15906726093) (lf 15906726093)) (lf 954863185889493046)) (node (node (lf 12013838499) (lf 7822284278442500816950) (lf 12013838499) (lf 12013838499)) (node (lf 123709085556881) (lf 747672307484590088) (lf 123709085556881) (lf 123709085556881)) (lf 1693419988264583256) (lf 15704580202)) (node (node (lf 3288703017) (lf 7527172407557188288576) (lf 3288703017) (lf 3288703017)) (node (lf 16711885001) (lf 972854491231813644) (lf 16711885001) (lf 16711885001)) (lf 3440941) (lf 9150566931048665137180))) (node (node (node (lf 1122313) (lf 1026943867054456872) (lf 1122313) (lf 1122313)) (node (lf 869299194305118384) (lf 136353669906516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 999900282681540634) (lf 127008828350631) (lf 127008828350631)) (lf 85771235524636)) (node (node (lf 118759605043336) (lf 12482723892) (lf 118759605043336) (lf 118759605043336)) (node (lf 1486246157188956235) (lf 12349038624) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 892977) (lf 900825487650652224)) (node (node (lf 1026915284114751620) (lf 8265123229802647207990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728659) (lf 828753600028393480) (lf 1728659) (lf 1728659)) (lf 2056413) (lf 1053928081825529884)) (node (node (lf 12550824099) (lf 8265123235300205346880) (lf 12550824099) (lf 12550824099)) (node (lf 14832853205) (lf 7969903243938975268876) (lf 14832853205) (lf 14832853205)) (lf 3506491) (lf 819749693805658152))) (node (node (node (lf 1207006484530167821) (lf 864785690750517292) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 13758963907) (lf 136354475212896) (lf 13758963907) (lf 13758963907)) (node (lf 8121016361) (lf 972886377069330464) (lf 8121016361) (lf 8121016361)) (lf 9328558120)) (node (node (lf 18143888236557) (lf 1053954470104891444) (lf 18143888236557) (lf 18143888236557)) (node (lf 59928551710733) (lf 972891876976427088) (lf 59928551710733) (lf 59928551710733)) (lf 2007267) (lf 1026932874555457612)) (node (node (lf 3288670245) (lf 9150449853951027707962) (lf 3288670245) (lf 3288670245)) (node (lf 16577667271) (lf 936849886690279432) (lf 16577667271) (lf 16577667271)) (lf 141303889002688) (lf 7379517370382741323804)) (node (node (lf 1107989974287311026) (lf 8634031099575349706824) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 8781559987581718446100) (lf 1843297) (lf 1843297)) (lf 3391829) (lf 126450682724392)))) (node (node (node (node (lf 1138823) (lf 918839882200645672) (lf 1138823) (lf 1138823)) (node (lf 12953559227) (lf 116561923440716) (lf 12953559227) (lf 12953559227)) (node (lf 6913040483) (lf 891809487940616214) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 11879456905) (lf 112161729380396) (lf 11879456905) (lf 11879456905)) (node (lf 1026937276964864132) (lf 1130517864806744072) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1941613) (lf 1071957877524906022) (lf 1941613) (lf 1941613)) (lf 11543863340)) (node (node (lf 516123) (lf 16643981364) (lf 516123) (lf 516123)) (node (lf 16040714443) (lf 855758700152012808) (lf 16040714443) (lf 16040714443)) (lf 2007253) (lf 15033491552)) (node (node (lf 11068532859376786292748) (lf 9150566947541339553850) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101272265) (lf 6493947545257412608012) (lf 15101272265) (lf 15101272265)) (lf 3490077) (lf 8265042150715703230492))) (node (node (node (lf 10000343173) (lf 13690830888) (lf 10000343173) (lf 10000343173)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 15906676963) (lf 6493992588950267789338) (lf 15906676963) (lf 15906676963)) (lf 3219847)) (node (node (lf 117108525670547) (lf 954863182198259764) (lf 117108525670547) (lf 117108525670547)) (node (lf 5973352521) (lf 138002265882646) (lf 5973352521) (lf 5973352521)) (node (lf 15906480301) (lf 936857586492899398) (lf 15906480301) (lf 15906480301)) (lf 1053942377691824182)) (node (node (lf 1017911383462019235) (lf 7822320307239519846454) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 941365585509941392) (lf 891787497707929608) (lf 941365585509941392) (lf 941365585509941392)) (lf 1121531563521802424) (lf 774704900767809564)) (node (node (lf 106114751766673) (lf 9150485886046581620800) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844703002650) (lf 6494001588452941152268) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309873) (lf 8634085118581622439964))) (node (node (node (lf 1188989886728839172) (lf 15033172008) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1153027620231119024) (lf 125358956118106) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720846502) (lf 101166210138144) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918820095219302428)) (node (node (lf 6107389979) (lf 1008911876090232884) (lf 6107389979) (lf 6107389979)) (node (lf 120410282221763) (lf 138002265882656) (lf 120410282221763) (lf 120410282221763)) (lf 1007735) (lf 1116998270033264704)) (node (node (lf 1324114369164140578) (lf 123157516910646) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48933972369429) (lf 7674593206973476683784) (lf 48933972369429) (lf 48933972369429)) (lf 2105565) (lf 8412490002516081475612)) (node (node (lf 1387172460461703204) (lf 9150593972437638709312) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101305037) (lf 6125012668180596998164) (lf 15101305037) (lf 15101305037)) (lf 3440961) (lf 1026915279751708712))) (node (node (node (lf 95118293049477) (lf 11543150636) (lf 95118293049477) (lf 95118293049477)) (node (lf 15369609411) (lf 128658162139236) (lf 15369609411) (lf 15369609411)) (node (lf 8121000009) (lf 7010510435711887654948) (lf 8121000009) (lf 8121000009)) (lf 119856096297000)) (node (node (lf 1279039888305635340) (lf 1117009263874179124) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1495254455284244492) (lf 6051162634893771505672) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 2023651) (lf 1008922874092453972)) (node (node (lf 1342104577746755618) (lf 8412616119798322495546) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 122060287918278) (lf 8781541966586139164680) (lf 122060287918278) (lf 122060287918278)) (lf 3449251) (lf 8412535038512355262492)) (node (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287299617) (lf 855768595756695574) (lf 53332287299617) (lf 53332287299617)) (lf 3539285) (lf 900819985864507432)))) (node (node (node (node (lf 1204363) (lf 1116998268757737512) (lf 1204363) (lf 1204363)) (node (lf 12953559197) (lf 123158993305676) (lf 12953559197) (lf 12953559197)) (node (lf 15772459235) (lf 891817184522125334) (lf 15772459235) (lf 15772459235)) (lf 3285391)) (node (node (lf 1543675923) (lf 8634058105779951190060) (lf 1543675923) (lf 1543675923)) (node (lf 13893181639) (lf 936825696159399948) (lf 13893181639) (lf 13893181639)) (node (lf 7315742765) (lf 8781559997477323096102) (lf 7315742765) (lf 7315742765)) (lf 123154631229492)) (node (node (lf 778303) (lf 8264979114614571089974) (lf 778303) (lf 778303)) (node (lf 1712209) (lf 6051225685288554807304) (lf 1712209) (lf 1712209)) (lf 7986798647) (lf 15301927012)) (node (node (lf 846773498580074636) (lf 123157785346106) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1777865) (lf 7674539165976971395084) (lf 1777865) (lf 1777865)) (lf 3277089) (lf 109961632350236))) (node (node (node (lf 11074117765) (lf 1035944469373550632) (lf 11074117765) (lf 11074117765)) (node (lf 175926222913568) (lf 123159530176596) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 7305658335394219212826) (lf 1892455) (lf 1892455)) (lf 3441021)) (node (node (lf 954848892909928580) (lf 1053942375476805684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13490512009) (lf 1130493676758532122) (lf 13490512009) (lf 13490512009)) (node (lf 131407411994831) (lf 1071971072872398928) (lf 131407411994831) (lf 131407411994831)) (lf 864793392096739386)) (node (node (lf 55528894308389) (lf 9150485880549023481910) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 738665108498317320) (lf 1728595) (lf 1728595)) (lf 1007675) (lf 864776894657396764)) (node (node (lf 12886352016) (lf 8486421113790339317824) (lf 12886352016) (lf 12886352016)) (node (lf 122610379350171) (lf 972854491231895564) (lf 122610379350171) (lf 122610379350171)) (lf 3473717) (lf 9150611967044938924060))) (node (node (node (lf 1155211) (lf 15301640232) (lf 1155211) (lf 1155211)) (node (lf 1663171) (lf 128657491050586) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 891809487940616224) (lf 843877) (lf 843877)) (lf 1008892087766876188)) (node (node (lf 120409073868947) (lf 954873077803057204) (lf 120409073868947) (lf 120409073868947)) (node (lf 129207314768067) (lf 792723702625468452) (lf 129207314768067) (lf 129207314768067)) (lf 1007699) (lf 1035937874786959432)) (node (node (lf 1035927981061849222) (lf 136351656640566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531287650886656020) (lf 891787497708011528) (lf 1531287650886656020) (lf 1531287650886656020)) (lf 2007229) (lf 837755296490618908)) (node (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 7969687075554907602964) (lf 14832738461) (lf 14832738461)) (lf 3162439) (lf 102258474123304))) (node (node (node (lf 7526974222789667537028) (lf 9150449846254446313516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15369674953) (lf 136355146301546) (lf 15369674953) (lf 15369674953)) (node (lf 598057) (lf 828759099465662500) (lf 598057) (lf 598057)) (lf 126453166161960)) (node (node (lf 103914386186389) (lf 1053962166686400564) (lf 103914386186389) (lf 103914386186389)) (node (lf 13758980237) (lf 7305541231908302716936) (lf 13758980237) (lf 13758980237)) (lf 2056403) (lf 14228185172)) (node (node (lf 1342130966965346338) (lf 8265060181606887161914) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 135254830104774) (lf 666609712141336588) (lf 135254830104774) (lf 135254830104774)) (lf 3178761) (lf 7822257242551085383708)) (node (node (lf 1531963) (lf 8486529204579442917448) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 104457765650454) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391835) (lf 1026920777309929512))))) (node (node (node (node (node (lf 548869) (lf 918836583665713192) (lf 548869) (lf 548869)) (node (lf 105016045559963) (lf 126457259802696) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345441489) (lf 792723697592205334) (lf 141302345441489) (lf 141302345441489)) (lf 3408225)) (node (node (lf 1695889) (lf 8633977040986658373676) (lf 1695889) (lf 1695889)) (node (lf 15369609349) (lf 1130493675550572552) (lf 15369609349) (lf 15369609349)) (node (lf 109412288176133265261609034) (lf 909818389160345638) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 94567328546860)) (node (node (lf 8117414155484147122316) (lf 1117015860944044084) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8707854109071898132620) (lf 7674512142180183867400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9224480056518695862450) (lf 1117012563684425818)) (node (node (lf 59926403964965) (lf 8265096210403906191418) (lf 59926403964965) (lf 59926403964965)) (node (lf 66526963769417) (lf 7969660049559096819724) (lf 66526963769417) (lf 66526963769417)) (lf 3195149) (lf 7527136358968959959068))) (node (node (node (lf 1597603) (lf 1053952271081603112) (lf 1597603) (lf 1597603)) (node (lf 4362592315) (lf 126457528238156) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 84665214173210) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 14161240211) (lf 9150611975841031946284) (lf 14161240211) (lf 14161240211)) (node (lf 1646665) (lf 936830094608564244) (lf 1646665) (lf 1646665)) (node (lf 7315693613) (lf 111063023042602) (lf 7315693613) (lf 7315693613)) (lf 1138740)) (node (node (lf 2885984291) (lf 102266795671606) (lf 2885984291) (lf 2885984291)) (node (lf 123709085573325) (lf 7305604282303086018568) (lf 123709085573325) (lf 123709085573325)) (lf 16577781943) (lf 15436144742)) (node (node (lf 8707709976289488437388) (lf 9150639005135377612858) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16711885013) (lf 855760899175350284) (lf 16711885013) (lf 16711885013)) (lf 3162411) (lf 8486457122796149047324))) (node (node (node (lf 1122439) (lf 1026940568519524392) (lf 1122439) (lf 1122439)) (node (lf 141300197744817) (lf 8634112170965712289876) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 855785094605422618) (lf 61029808136231) (lf 61029808136231)) (lf 85770966990876)) (node (node (lf 12349243528) (lf 1008908577555300404) (lf 12349243528) (lf 12349243528)) (node (lf 1663051) (lf 1130534358689366042) (lf 1663051) (lf 1663051)) (lf 131407344877774) (lf 1116994971498381370)) (node (node (lf 125355869642914) (lf 8265096208204882935862) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916691) (lf 8781388844198808289288) (lf 14295916691) (lf 14295916691)) (lf 208915397509228) (lf 1008892084880736284)) (node (node (lf 12550856883) (lf 8412670166292385923136) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 972878683977744396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522871) (lf 128653330300956))) (node (node (node (lf 1206988891270258692) (lf 15704342568) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15235342531) (lf 126458870415456) (lf 15235342531) (lf 15235342531)) (node (lf 843849) (lf 118759604551712) (lf 843849) (lf 843849)) (lf 10470088732)) (node (node (lf 981886983751221386) (lf 13422362676) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8634058124478159274122) (lf 891817187676307518) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 111830139851395718072385586) (lf 954875280517398604)) (node (node (lf 26940786663433) (lf 8412580091001303466042) (lf 26940786663433) (lf 26940786663433)) (node (lf 14967054547) (lf 7969786148149640167432) (lf 14967054547) (lf 14967054547)) (lf 17249018081) (lf 10469408796)) (node (node (lf 105015777091751) (lf 8486421118188385828936) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 972878684514615316) (lf 15101321423) (lf 15101321423)) (lf 3457357) (lf 119852807651368)))) (node (node (node (node (lf 1204357) (lf 1116994970222805032) (lf 1204357) (lf 1204357)) (node (lf 1126004373065261210) (lf 8412670172889455689804) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1153045214564909264) (lf 909818389160312854) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539297)) (node (node (lf 9731940489) (lf 8412634126500250615852) (lf 9731940489) (lf 9731940489)) (node (lf 1026932878649868420) (lf 138001058430984) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1126030764565946570) (lf 7305703377987562766374) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 1053936880133685292)) (node (node (lf 516129) (lf 15435874356) (lf 516129) (lf 516129)) (node (lf 16040730831) (lf 74769609441288) (lf 16040730831) (lf 16040730831)) (lf 958517) (lf 1035951068926492768)) (node (node (lf 59926672416781) (lf 116560715481146) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564368585) (lf 6051225687487578062860) (lf 14564368585) (lf 14564368585)) (lf 3391773) (lf 9150449837458353291292))) (node (node (node (lf 2483101701) (lf 1026932871938015272) (lf 2483101701) (lf 2483101701)) (node (lf 12886466746) (lf 8412697198885266473044) (lf 12886466746) (lf 12886466746)) (node (lf 1876069) (lf 936833390257373210) (lf 1876069) (lf 1876069)) (lf 3506553)) (node (node (lf 10182981046450943836164) (lf 136350985551916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 5973286983) (lf 137999849668630) (lf 5973286983) (lf 5973286983)) (node (lf 15906726061) (lf 891817192172601406) (lf 15906726061) (lf 15906726061)) (lf 981884783653765174)) (node (node (lf 15235063971) (lf 8412580088802280210486) (lf 15235063971) (lf 15235063971)) (node (lf 123709085524113) (lf 74769609523208) (lf 123709085524113) (lf 123709085524113)) (lf 1153058410315284696) (lf 15704612970)) (node (node (lf 4362477613) (lf 7822320312737077985344) (lf 4362477613) (lf 4362477613)) (node (lf 1794139) (lf 6493992581253686394892) (lf 1794139) (lf 1794139)) (lf 3457325) (lf 119857237147676))) (node (node (node (lf 145138219294724) (lf 1035951066443415592) (lf 145138219294724) (lf 145138219294724)) (node (lf 9445602264933595545776) (lf 8634085152666482901082) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 8191210137324945391642) (lf 135805726941383) (lf 135805726941383)) (lf 819740903416971292)) (node (node (lf 14497022088) (lf 900825483422728244) (lf 14497022088) (lf 14497022088)) (node (lf 1486246157188948034) (lf 104461859536928) (lf 1486246157188948034) (lf 1486246157188948034)) (lf 7315529777) (lf 918839886428602432)) (node (node (lf 125355869642884) (lf 9150566945342316298294) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569923) (lf 7010510420318724866056) (lf 14698569923) (lf 14698569923)) (lf 2056381) (lf 1116978477548240924)) (node (node (lf 12550824083) (lf 8412697187890150195264) (lf 12550824083) (lf 12550824083)) (node (lf 14832853197) (lf 693635708220522516) (lf 14832853197) (lf 14832853197)) (lf 3522875) (lf 864785690750451752))) (node (node (node (lf 95118293082253) (lf 918828887084269612) (lf 95118293082253) (lf 95118293082253)) (node (lf 14295834819) (lf 9150621013826612281444) (lf 14295834819) (lf 14295834819)) (node (lf 991333) (lf 747687700915863588) (lf 991333) (lf 991333)) (lf 102263909990440)) (node (node (lf 15944730714125) (lf 1117004865827602484) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495254455284244554) (lf 630578716099051528) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 2007251) (lf 1035940073810214988)) (node (node (lf 2751766537) (lf 105565599039546) (lf 2751766537) (lf 2751766537)) (node (lf 14967005383) (lf 7305766411889671651336) (lf 14967005383) (lf 14967005383)) (lf 3187075) (lf 7527091322972686172188)) (node (node (lf 1107986675685277862) (lf 9150539933640156676168) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690018385) (lf 84664543035414) (lf 53332690018385) (lf 53332690018385)) (lf 3424597) (lf 136347495333928)))) (node (node (node (node (lf 1204359) (lf 954868679756480552) (lf 1204359) (lf 1204359)) (node (lf 12685107373) (lf 119860458373196) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 108863999754262) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 14026940553) (lf 8634031084182186917932) (lf 14026940553) (lf 14026940553)) (node (lf 179225227747394) (lf 1130522262853320712) (lf 179225227747394) (lf 179225227747394)) (node (lf 893035) (lf 7453376409769309945894) (lf 893035) (lf 893035)) (lf 112159514787892)) (node (node (lf 778267) (lf 7084387493895012302902) (lf 778267) (lf 778267)) (node (lf 14966972615) (lf 891787497707847688) (lf 14966972615) (lf 14966972615)) (lf 2023543) (lf 15033524320)) (node (node (lf 11068532859376786243596) (lf 119859250413626) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16711950553) (lf 828747003226963980) (lf 16711950553) (lf 16711950553)) (lf 3522845) (lf 8486403079600620503068))) (node (node (node (lf 11074084997) (lf 981901273039798312) (lf 11074084997) (lf 11074084997)) (node (lf 175926223028272) (lf 8486511196778003169364) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789605) (lf 828752501724708890) (lf 15369789605) (lf 15369789605)) (lf 3375485)) (node (node (lf 10537312389) (lf 981884780365135924) (lf 10537312389) (lf 10537312389)) (node (lf 5436416009) (lf 138003608223766) (lf 5436416009) (lf 5436416009)) (node (lf 1067481769849749676) (lf 999907981276201030) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1116992772475125814)) (node (node (lf 1351717) (lf 8265042165009354391606) (lf 1351717) (lf 1351717)) (node (lf 1008921229322190992) (lf 936823494652723208) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056315) (lf 85765396955164)) (node (node (lf 105564995944592) (lf 109964048269376) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844702937114) (lf 7305658327697637818380) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3375413) (lf 9150593952646429409308))) (node (node (node (lf 13490004101) (lf 1035953265466703912) (lf 13490004101) (lf 13490004101)) (node (lf 1153027620096901296) (lf 9150621008329054142554) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1071983720075411622) (lf 891803990382395424) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 954848891969896476)) (node (node (lf 102814874558611) (lf 1026926274868150324) (lf 102814874558611) (lf 102814874558611)) (node (lf 129206375243971) (lf 138003608223776) (lf 129206375243971) (lf 129206375243971)) (lf 974931) (lf 12886007872)) (node (node (lf 127005875298467) (lf 125356540198966) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531287650886656082) (lf 8781397851398063046664) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 2105533) (lf 9150359765465805717532)) (node (node (lf 1387172460461703188) (lf 123158187999296) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101304989) (lf 693635709294297108) (lf 15101304989) (lf 15101304989)) (lf 3506497) (lf 1116987273641295912))) (node (node (node (lf 112710479093893) (lf 8412535047308448284716) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369674947) (lf 136354743648356) (lf 15369674947) (lf 15369674947)) (node (lf 8120999977) (lf 8781397866791225835556) (lf 8120999977) (lf 8120999977)) (lf 123154362794024)) (node (node (lf 1279038238836817932) (lf 14227767348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14027432139) (lf 6124949611188743929864) (lf 14027432139) (lf 14027432139)) (lf 2023635) (lf 1026937272601968724)) (node (node (lf 1342130966025822242) (lf 8486403096093294919738) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 135254830153938) (lf 7969903241739952013320) (lf 135254830153938) (lf 135254830153938)) (lf 3482023) (lf 9150404801462079504412)) (node (node (lf 16711622839) (lf 8634085142770878251080) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315920) (lf 909811792090447894) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227993) (lf 918834384642424872)))) (node (node (node (node (lf 1335435) (lf 12885426216) (lf 1335435) (lf 1335435)) (node (lf 12684992669) (lf 8634103159368411021388) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 999903577189629974) (lf 15369789635) (lf 15369789635)) (lf 3408241)) (node (node (lf 10403094675) (lf 119858310889516) (lf 10403094675) (lf 10403094675)) (node (lf 15503794375) (lf 936825696562053132) (lf 15503794375) (lf 15503794375)) (node (lf 893029) (lf 8781587019075087368230) (lf 893029) (lf 893029)) (lf 125353654517812)) (node (node (lf 6510092321) (lf 8412553067204515938358) (lf 6510092321) (lf 6510092321)) (node (lf 53331750395977) (lf 6125012661583527231496) (lf 53331750395977) (lf 53331750395977)) (lf 16712130791) (lf 15301959780)) (node (node (lf 1062952877965025444) (lf 8486529196882861523002) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 2040025) (lf 7969687071156861091852) (lf 2040025) (lf 2040025)) (lf 3162407) (lf 8412634117704157593628))) (node (node (node (lf 1155205) (lf 1053958868151468072) (lf 1155205) (lf 1155205)) (node (lf 106115691421881) (lf 8486529211176512684116) (lf 106115691421881) (lf 106115691421881)) (node (lf 7449927779) (lf 792718200034115610) (lf 7449927779) (lf 7449927779)) (lf 3473789)) (node (node (lf 12416360585) (lf 12214255668) (lf 12416360585) (lf 12416360585)) (node (lf 114912455614601) (lf 1130494776270176282) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040935654) (lf 8781650082664010203198) (lf 16040935654) (lf 16040935654)) (lf 864793392365174842)) (node (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107603027) (lf 6493992579054663139336) (lf 6107603027) (lf 6107603027)) (lf 2056427) (lf 900805692213231644)) (node (node (lf 1466419) (lf 8633995066380284166208) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 7010555458514021908492) (lf 122610245066907) (lf 122610245066907)) (lf 3506485) (lf 125354795368476))) (node (node (node (lf 1269899) (lf 1053968763756265512) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 136354072559706) (lf 1728707) (lf 1728707)) (node (lf 8121016421) (lf 104465953177632) (lf 8121016421) (lf 8121016421)) (lf 1026906486276390940)) (node (node (lf 837755303000948874) (lf 981894675969933364) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8043708269824413548682) (lf 138001058660388) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1007667) (lf 1053952273296474184)) (node (node (lf 126456052375686) (lf 7379562422871689527354) (lf 126456052375686) (lf 126456052375686)) (node (lf 14295916693) (lf 972852292208640008) (lf 14295916693) (lf 14295916693)) (lf 1941725) (lf 900805692213329948)) (node (node (lf 34638307581975) (lf 9150620994035402981440) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 81366679289876) (lf 1826911) (lf 1826911)) (lf 3227975) (lf 105557411659816))) (node (node (node (lf 7527046280383705464964) (lf 105564659515436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 14295834757) (lf 1130480481410842632) (lf 14295834757) (lf 14295834757)) (node (lf 8120770601) (lf 7010555471708161441828) (lf 8120770601) (lf 8120770601)) (lf 128652189450280)) (node (node (lf 846763051944411276) (lf 1117012562409111604) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14832771277) (lf 7453115184498247565320) (lf 14832771277) (lf 14832771277)) (lf 2056371) (lf 14228217940)) (node (node (lf 1417261) (lf 8412634134196832010298) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 666609712812425228) (lf 1777753) (lf 1777753)) (lf 3211529) (lf 8264979100320919928860)) (node (node (lf 34638576050203) (lf 8634103157169387765832) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025212113) (lf 108856349032470) (lf 123710025212113) (lf 123710025212113)) (lf 3440987) (lf 1035927976698888232))))) (node (node (node (node (node (lf 548899) (lf 954865381221548072) (lf 548899) (lf 548899)) (node (lf 105015911276699) (lf 9150639012831959007304) (lf 105015911276699) (lf 105015911276699)) (node (lf 9445746397716005191888) (lf 891802890870751254) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440993)) (node (node (lf 1695883) (lf 109962706092076) (lf 1695883) (lf 1695883)) (node (lf 15369674885) (lf 747672312786239496) (lf 15369674885) (lf 15369674885)) (node (lf 109412288176133265261412394) (lf 1071947978161602598) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 918828891312324652)) (node (node (lf 990895282651824268) (lf 15033172020) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 14027448523) (lf 693629111150755848) (lf 14027448523) (lf 14027448523)) (lf 991349) (lf 14630838362)) (node (node (lf 59926403964941) (lf 8412670162993851039802) (lf 59926403964941) (lf 59926403964941)) (node (lf 1549291054346960968) (lf 693631310174011404) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3244301) (lf 8043645193033766928412))) (node (node (node (lf 7158066364012550996100) (lf 13422362664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228341815) (lf 9150639015030982262860) (lf 4228341815) (lf 4228341815)) (node (lf 15772442819) (lf 855768595756744730) (lf 15772442819) (lf 15772442819)) (lf 3408249)) (node (node (lf 945853788618653843) (lf 125355869110316) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 48933703852103) (lf 137999044263958) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 118759604551722) (lf 7315497005) (lf 7315497005)) (lf 900819990360948790)) (node (node (lf 2886000675) (lf 7379562420672666271798) (lf 2886000675) (lf 2886000675)) (node (lf 123709085573321) (lf 7969687068957837836296) (lf 123709085573321) (lf 123709085573321)) (lf 2023607) (lf 15436177510)) (node (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (node (lf 15101272265) (lf 891789696731185164) (lf 15101272265) (lf 15101272265)) (lf 3244331) (lf 9150539909450900865052))) (node (node (node (lf 1368199) (lf 1117012562409111592) (lf 1368199) (lf 1368199)) (node (lf 106115557171377) (lf 126458065109076) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 936849887898239002) (lf 131407143526599) (lf 131407143526599)) (lf 85771235426332)) (node (node (lf 14496727176) (lf 1026922976333217844) (lf 14496727176) (lf 14496727176)) (node (lf 58829979623499) (lf 137999849668640) (lf 58829979623499) (lf 58829979623499)) (lf 909393) (lf 12483354682)) (node (node (lf 1026915284114751620) (lf 9150539923744552026166) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1794259) (lf 747672307753074696) (lf 1794259) (lf 1794259)) (lf 2105595) (lf 1026906483658653724)) (node (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 7453376395475658784780) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3359035) (lf 136349911810076))) (node (node (node (lf 1207006483456303108) (lf 16643981352) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 14161633475) (lf 9150639026026098540640) (lf 14161633475) (lf 14161633475)) (node (lf 843817) (lf 891817184522125344) (lf 843817) (lf 843817)) (lf 10470121500)) (node (node (lf 1286173) (lf 1008918473160097844) (lf 1286173) (lf 1286173)) (node (lf 1679437) (lf 936853183950094398) (lf 1679437) (lf 1679437)) (lf 2023669) (lf 981896878281670732)) (node (node (lf 3288670247) (lf 8486367067296275890234) (lf 3288670247) (lf 3288670247)) (node (lf 14564352199) (lf 855785093397463048) (lf 14564352199) (lf 14564352199)) (lf 17249018049) (lf 6863008536317934354460)) (node (node (lf 135802102669479) (lf 9150503904843137646664) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3490125) (lf 123151745187880)))) (node (node (node (node (lf 1335429) (lf 12482723880) (lf 1335429) (lf 1335429)) (node (lf 1126003273486450842) (lf 8634031101774372962380) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1153045214430691536) (lf 108856349114390) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424613)) (node (node (lf 11879456909) (lf 8633995055385167888428) (lf 11879456909) (lf 11879456909)) (node (lf 1026937276696379524) (lf 891787500862357512) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1126029664987136202) (lf 855785095410728998) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 1116987274916986924)) (node (node (lf 778273) (lf 1117021358502264884) (lf 778273) (lf 778273)) (node (lf 13893198023) (lf 792708304429301768) (lf 13893198023) (lf 13893198023)) (lf 2040053) (lf 1053965467436007520)) (node (node (lf 59926403915789) (lf 8265123232001670463546) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711885013) (lf 6125012663782550487052) (lf 16711885013) (lf 16711885013)) (lf 3440925) (lf 105563585773596))) (node (node (node (lf 2483134469) (lf 1053954470104891432) (lf 2483134469) (lf 2483134469)) (node (lf 12886466742) (lf 8634058127770183745620) (lf 12886466742) (lf 12886466742)) (node (lf 7315693605) (lf 972862187813208090) (lf 7315693605) (lf 7315693605)) (lf 3539321)) (node (node (lf 10537312403) (lf 900819985864507444) (lf 10537312403) (lf 10537312403)) (node (lf 48933166964745) (lf 16844668950) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 936853188446388286) (lf 15906676941) (lf 15906676941)) (lf 1008906381418037302)) (node (node (lf 12013854883) (lf 105565330604086) (lf 12013854883) (lf 12013854883)) (node (lf 1008921229322191048) (lf 792708304429383688) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1153058410315284664) (lf 16644104312)) (node (node (lf 4362477609) (lf 8265042170506912530496) (lf 4362477609) (lf 4362477609)) (node (lf 50033349713947) (lf 828752500785184780) (lf 50033349713947) (lf 50033349713947)) (lf 3522861) (lf 8412724189696705167388))) (node (node (node (lf 145140366778372) (lf 1053965465221333032) (lf 145140366778372) (lf 145140366778372)) (node (lf 1153027620231151800) (lf 9150593986731289870426) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 135805189808295) (lf 891802890870751264) (lf 135805189808295) (lf 135805189808295)) (lf 900805696441352220)) (node (node (lf 1269787) (lf 918839882200645684) (lf 1269787) (lf 1269787)) (node (lf 113813212455107) (lf 138001460477984) (lf 113813212455107) (lf 113813212455107)) (lf 663601) (lf 1026926277485690944)) (node (node (lf 56628540153895) (lf 119858981978166) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 7305658325498614562824) (lf 14698569875) (lf 14698569875)) (lf 2105589) (lf 10469310492)) (node (node (lf 837769598262853778) (lf 9150566950839874437184) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832853149) (lf 81366008119316) (lf 14832853149) (lf 14832853149)) (lf 3375425) (lf 954857684640038952))) (node (node (node (lf 112710479126669) (lf 1053936877918650412) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369576643) (lf 126459138850916) (lf 15369576643) (lf 15369576643)) (node (lf 827465) (lf 6494001601647080685604) (lf 827465) (lf 827465)) (lf 112159246352424)) (node (node (lf 18143888187405) (lf 13690830900) (lf 18143888187405) (lf 18143888187405)) (node (lf 12249124497688531386380) (lf 5682227753418909384712) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2007219) (lf 1053954472319729740)) (node (node (lf 3288670217) (lf 7822320309438543102010) (lf 3288670217) (lf 3288670217)) (node (lf 16577716423) (lf 7674737322161552801800) (lf 16577716423) (lf 16577716423)) (lf 3318163) (lf 7822239228152575868956)) (node (node (lf 1107989974220161190) (lf 116561655005256) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018337) (lf 84665214124054) (lf 53332690018337) (lf 53332690018337)) (lf 3473749) (lf 426024)))) (node (node (node (node (lf 1335431) (lf 1026926274868150312) (lf 1335431) (lf 1335431)) (node (lf 12685107357) (lf 8634085144969901506636) (lf 12685107357) (lf 12685107357)) (node (lf 7181492323) (lf 114361557975062) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 14027202705) (lf 9150539918246993887276) (lf 14027202705) (lf 14027202705)) (node (lf 1468229558448218178) (lf 792710508485935116) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 7315742821) (lf 7674737338654227218470) (lf 7315742821) (lf 7315742821)) (lf 116557561364532)) (node (node (lf 516119) (lf 7379535399074901999670) (lf 516119) (lf 516119)) (node (lf 16040714439) (lf 936823494652641288) (lf 16040714439) (lf 16040714439)) (lf 8121147495) (lf 1053967666459263076)) (node (node (lf 97318390243469) (lf 8412724206189379584058) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843417) (lf 7010456379322219577356) (lf 1843417) (lf 1843417)) (lf 3211553) (lf 8633977032190565351452))) (node (node (node (lf 1122437) (lf 1008922871206674472) (lf 1122437) (lf 1122437)) (node (lf 175926223028256) (lf 8634085149367948017748) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676901) (lf 7969732114849716273178) (lf 15906676901) (lf 15906676901)) (lf 3391869)) (node (node (lf 14295474325) (lf 1008906378532012084) (lf 14295474325) (lf 14295474325)) (node (lf 5973286921) (lf 138004682096662) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 1071965575314260038) (lf 1957999) (lf 1957999)) (lf 12214919222)) (node (node (lf 29140078370853) (lf 8486403093894271664182) (lf 29140078370853) (lf 29140078370853)) (node (lf 1008921229322158224) (lf 972852292208558088) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1007723) (lf 819740897712603164)) (node (node (lf 12886352044) (lf 7822338327135587500096) (lf 12886352044) (lf 12886352044)) (node (lf 12765696388194831515674) (lf 8781397853597086302220) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3391797) (lf 123155772080156))) (node (node (node (lf 13490069641) (lf 1053967664244621352) (lf 13490069641) (lf 13490069641)) (node (lf 5033746499) (lf 126458467762266) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 12348375072) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 954848892238331932)) (node (node (lf 120407060603027) (lf 1116998268757737524) (lf 120407060603027) (lf 120407060603027)) (node (lf 129207314784459) (lf 138004682096672) (lf 129207314784459) (lf 129207314784459)) (lf 974899) (lf 12886040640)) (node (node (lf 100066766635142) (lf 126456051843126) (lf 100066766635142) (lf 100066766635142)) (node (lf 12544308436063486623764) (lf 792708304429465608) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2007277) (lf 94568469331996)) (node (node (lf 11363716796102272647188) (lf 8634103152771341254720) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832804045) (lf 7010456383720266088468) (lf 14832804045) (lf 14832804045)) (lf 3522881) (lf 11543085096))) (node (node (node (lf 112711552966797) (lf 9150422824656682041388) (lf 112711552966797) (lf 112711552966797)) (node (lf 14295867593) (lf 128658296356966) (lf 14295867593) (lf 14295867593)) (node (lf 991305) (lf 855774093314965540) (lf 991305) (lf 991305)) (lf 123154631229480)) (node (node (lf 1279039888305586188) (lf 1008926169741606964) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14832738507) (lf 630578717441228808) (lf 14832738507) (lf 14832738507)) (lf 2023603) (lf 1053958870366240852)) (node (node (lf 1342130966965354539) (lf 9150485882748046737466) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 135254427451590) (lf 7969930263337716285448) (lf 135254427451590) (lf 135254427451590)) (lf 3547567) (lf 100066027552796)) (node (node (lf 16711688377) (lf 9150593976835685220424) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315872) (lf 972862187813158934) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277145) (lf 954863182198259752)))) (node (node (node (node (lf 1597579) (lf 954873077803057192) (lf 1597579) (lf 1597579)) (node (lf 864795044787617948) (lf 9150611993433217990732) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789603) (lf 936857579513495574) (lf 15369789603) (lf 15369789603)) (lf 3457393)) (node (node (lf 12013707411) (lf 8634085127377715462188) (lf 12013707411) (lf 12013707411)) (node (lf 15503777987) (lf 1130488178797658132) (lf 15503777987) (lf 15503777987)) (node (lf 893005) (lf 855780690384781354) (lf 893005) (lf 893005)) (lf 128652189450292)) (node (node (lf 53330676293661) (lf 8486340043499488362550) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436448841) (lf 6493947543058389352456) (lf 5436448841) (lf 5436448841)) (lf 2040055) (lf 1053968765970890854)) (node (node (lf 1062946280693858444) (lf 9150611983537613340730) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136904298930389) (lf 747674506507845644) (lf 136904298930389) (lf 136904298930389)) (lf 3227943) (lf 9150503880653881835548))) (node (node (node (lf 11074183301) (lf 1117009263874179112) (lf 11074183301) (lf 11074183301)) (node (lf 106115691421873) (lf 8634103163766457532500) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449927751) (lf 101165404864538) (lf 7449927751) (lf 7449927751)) (lf 3506557)) (node (node (lf 14563844233) (lf 864793387331960884) (lf 14563844233) (lf 14563844233)) (node (lf 14027399305) (lf 84670247419930) (lf 14027399305) (lf 14027399305)) (node (lf 131407344877774) (lf 8781560015069509140550) (lf 131407344877774) (lf 131407344877774)) (lf 954865384644313146)) (node (node (lf 125905692565667) (lf 8265060179407863906358) (lf 125905692565667) (lf 125905692565667)) (node (lf 1745107) (lf 828752500516749320) (lf 1745107) (lf 1745107)) (lf 2056411) (lf 918820090991149084)) (node (node (lf 3691421747) (lf 9150503900445091135552) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 7969786150348663422988) (lf 122610245001371) (lf 122610245001371)) (lf 3522869) (lf 9150620974244193681436))) (node (node (node (lf 1663115) (lf 1117019159478976552) (lf 1663115) (lf 1663115)) (node (lf 1859779) (lf 8634103170363527299168) (lf 1859779) (lf 1859779)) (node (lf 6913040457) (lf 108863999754272) (lf 6913040457) (lf 6913040457)) (lf 1053928084040663068)) (node (node (lf 981870491076804746) (lf 1008916274136809524) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8634004080183119200394) (lf 101166881923120) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 811091) (lf 1117002668079775816)) (node (node (lf 26940786663461) (lf 7527136375461634375738) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564368533) (lf 7010555456314998652936) (lf 14564368533) (lf 14564368533)) (lf 1941693) (lf 1026906483658752028)) (node (node (lf 11437512784544503578662) (lf 126456722931776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338139) (lf 855765297221861396) (lf 6510338139) (lf 6510338139)) (lf 3293511) (lf 109955995041832))) (node (node (node (lf 7527046286980775231620) (lf 7822320301741961707564) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15369576581) (lf 137997836271624) (lf 15369576581) (lf 15369576581)) (node (lf 1925227) (lf 7969786163542802956324) (lf 1925227) (lf 1925227)) (lf 136348770959400)) (node (node (lf 990878240020267148) (lf 14630469684) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906513101) (lf 666607513118081032) (lf 15906513101) (lf 15906513101)) (lf 1859795) (lf 1008926172627337306)) (node (node (lf 26941055131685) (lf 9150503897146556252218) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 666609713483513868) (lf 53332287332425) (lf 53332287332425)) (lf 3227913) (lf 8412553052910864777244)) (node (node (lf 11585104751532957909034) (lf 9150611991234194735176) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025179345) (lf 111055640723478) (lf 123710025179345) (lf 123710025179345)) (lf 3473755) (lf 1053942375476805672))))) (node (node (node (node (node (lf 1106053) (lf 1008908577555300392) (lf 1106053) (lf 1106053)) (node (lf 1126004373065261234) (lf 128656283091016) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1013431976714764496) (lf 101166210138134) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490145)) (node (node (lf 1695879) (lf 7822338316140471222316) (lf 1695879) (lf 1695879)) (node (lf 1026937276964864194) (lf 137997836435464) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 9224444023324234498250) (lf 828759099599880230) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 1026915282369413164)) (node (node (lf 270363) (lf 1117018059967332404) (lf 270363) (lf 270363)) (node (lf 14027448519) (lf 738665108095549448) (lf 14027448519) (lf 14027448519)) (lf 958565) (lf 14630871130)) (node (node (lf 26941055082509) (lf 8486457139288823463994) (lf 26941055082509) (lf 26941055082509)) (node (lf 12691900407449987481672) (lf 747674506507763724) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3293453) (lf 8265006121918684200988))) (node (node (node (lf 872488965) (lf 954875276826345512) (lf 872488965) (lf 872488965)) (node (lf 106115691405495) (lf 128656551526476) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772442787) (lf 891797393312579610) (lf 15772442787) (lf 15772442787)) (lf 3424633)) (node (node (lf 1220629) (lf 9150638997438796218412) (lf 1220629) (lf 1220629)) (node (lf 5436416071) (lf 16844587030) (lf 5436416071) (lf 5436416071)) (node (lf 15906726117) (lf 909831583300042794) (lf 15906726117) (lf 15906726117)) (lf 918834388870463542)) (node (node (lf 11208532131) (lf 7527136373262611120182) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556937) (lf 738665108095631368) (lf 123709085556937) (lf 123709085556937)) (lf 2039929) (lf 1117021359777448042)) (node (node (lf 35737416605737) (lf 136351925076026) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711950553) (lf 936825693675978764) (lf 16711950553) (lf 16711950553)) (lf 3309867) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 14630469672) (lf 1630343) (lf 1630343)) (node (lf 141300197695665) (lf 128657088397396) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 972878684917268506) (lf 131407143526567) (lf 131407143526567)) (lf 774704907143184412)) (node (node (lf 14497022100) (lf 1116994970222805044) (lf 14497022100) (lf 14497022100)) (node (lf 1486246156249423938) (lf 16844668960) (lf 1486246156249423938) (lf 1486246156249423938)) (lf 7449747505) (lf 12483387450)) (node (node (lf 125355399856260) (lf 116560447045686) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 6494001586253917896712) (lf 1728707) (lf 1728707)) (lf 2056429) (lf 1035913683047612444)) (node (node (lf 12282388627) (lf 116561118134336) (lf 12282388627) (lf 12282388627)) (node (lf 15101305051) (lf 8781541968785162420236) (lf 15101305051) (lf 15101305051)) (lf 3391803) (lf 94561490010152))) (node (node (node (lf 1207006484530044932) (lf 819749693805723692) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 15235375299) (lf 128657893703776) (lf 15235375299) (lf 15235375299)) (node (lf 8121016393) (lf 936857579513495584) (lf 8121016393) (lf 8121016393)) (lf 94567328481320)) (node (node (lf 18143888236565) (lf 1026932871938015284) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535388921869) (lf 972881980969123902) (lf 44535388921869) (lf 44535388921869)) (lf 2056437) (lf 1008918476045942860)) (node (node (lf 2751782921) (lf 8633941019886220738618) (lf 2751782921) (lf 2751782921)) (node (lf 14967054535) (lf 891813890416492552) (lf 14967054535) (lf 14967054535)) (lf 17248821441) (lf 7084369465202851627036)) (node (node (lf 105015642841255) (lf 112163608428616) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373646) (lf 8191246162823429537812) (lf 123160269373646) (lf 123160269373646)) (lf 3375445) (lf 125351036878888)))) (node (node (node (node (lf 1597573) (lf 900825483422728232) (lf 1597573) (lf 1597573)) (node (lf 1126004372998078618) (lf 9150539935839179931724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 111055640805398) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 14026940557) (lf 9150503889449974857772) (lf 14026940557) (lf 14026940557)) (node (lf 1026937276964814980) (lf 1130512367248523272) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1126030764498763978) (lf 891813892429758502) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 11543830572)) (node (node (lf 221207) (lf 15704342580) (lf 221207) (lf 221207)) (node (lf 14966972619) (lf 101164196741128) (lf 14966972619) (lf 14966972619)) (lf 2007269) (lf 1117015862219309152)) (node (node (lf 11068532859376786292772) (lf 8634058113476532584506) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777877) (lf 693631311247785996) (lf 1777877) (lf 1777877)) (lf 3473693) (lf 7822320292945868685340))) (node (node (node (lf 9463472261) (lf 1117004865827602472) (lf 9463472261) (lf 9463472261)) (node (lf 12819316918) (lf 119860995244116) (lf 12819316918) (lf 12819316918)) (node (lf 13134604257418382426148) (lf 738675004102967322) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3187075)) (node (node (lf 14295408787) (lf 918834384642424884) (lf 14295408787) (lf 14295408787)) (node (lf 4899528713) (lf 138001460477974) (lf 4899528713) (lf 4899528713)) (node (lf 15906676909) (lf 972881985465417790) (lf 15906676909) (lf 15906676909)) (lf 1026920779927552054)) (node (node (lf 15235080355) (lf 7527172402059630149686) (lf 15235080355) (lf 15235080355)) (node (lf 8265082710607389065360) (lf 101164196823048) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445854497302812229816) (lf 16644137080)) (node (node (lf 1369129474381414440) (lf 8412616123096857378880) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12765696389844703002698) (lf 7969732107153134878732) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3178801) (lf 8486511165991677591580))) (node (node (node (lf 1188989886728839172) (lf 1117015860944044072) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1153027620231151792) (lf 123159932829786) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365720846534) (lf 792724797103849504) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 900805696709787676)) (node (node (lf 50031738724379) (lf 981890277923356724) (lf 50031738724379) (lf 50031738724379)) (node (lf 129206509478091) (lf 134703462531104) (lf 129206509478091) (lf 129206509478091)) (lf 1657385143260282928) (lf 1035933476740448320)) (node (node (lf 1324114368224616482) (lf 9150593966940080570422) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1744981) (lf 7453232278088559411208) (lf 1744981) (lf 1744981)) (lf 2105581) (lf 774704901304713244)) (node (node (lf 29140480991253) (lf 119859653066816) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101305045) (lf 891794094777614356) (lf 15101305045) (lf 15101305045)) (lf 3408193) (lf 1008900880973791272))) (node (node (node (lf 112711552868493) (lf 1116987273641361452) (lf 112711552868493) (lf 112711552868493)) (node (lf 14295867587) (lf 9150639028225121796196) (lf 14295867587) (lf 14295867587)) (node (lf 827433) (lf 828753601907441700) (lf 827433) (lf 827433)) (lf 112159514787880)) (node (node (lf 1279039888305635348) (lf 1008922871206674484) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1495254455082893324) (lf 630578716770140168) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 2056439) (lf 981901276328181844)) (node (node (lf 58827831877675) (lf 8265042167208377647162) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568621060294) (lf 7969885227341442498568) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3416479) (lf 8264961085922410414108)) (node (node (lf 12953526455) (lf 8265123239698251857992) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 101165404733462) (lf 53332689952801) (lf 53332689952801)) (lf 3490133) (lf 837769590141796392)))) (node (node (node (node (lf 1597575) (lf 1035933474257109032) (lf 1597575) (lf 1597575)) (node (lf 12953559213) (lf 9150593979034708475980) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 122058139484182) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 936845489248239752) (lf 116559775957036) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 13490512067) (lf 101164466003980) (lf 13490512067) (lf 13490512067)) (node (lf 7315742797) (lf 8781541983078813581350) (lf 7315742797) (lf 7315742797)) (lf 119856096297012)) (node (node (lf 778263) (lf 7822257256844736544822) (lf 778263) (lf 778263)) (node (lf 16040845519) (lf 693629111553441800) (lf 16040845519) (lf 16040845519)) (lf 8121147447) (lf 1117018061242564708)) (node (node (lf 130304007577741) (lf 9150593969139103825978) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885001) (lf 7305604284502109274124) (lf 16711885001) (lf 16711885001)) (lf 3244321) (lf 9150485866255372320796))) (node (node (node (lf 10000375941) (lf 1026937269984591912) (lf 10000375941) (lf 10000375941)) (node (lf 1441187619047604256) (lf 9150593983432754987092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260004) (lf 828753601236353050) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3416479)) (node (node (lf 14295408773) (lf 1026920777309929524) (lf 14295408773) (lf 14295408773)) (node (lf 14027399367) (lf 137999044313114) (lf 14027399367) (lf 14027399367)) (node (lf 7449960551) (lf 999913478834339920) (lf 7449960551) (lf 7449960551)) (lf 12214951990)) (node (node (lf 55528357437477) (lf 8633977046484216512566) (lf 55528357437477) (lf 55528357437477)) (node (lf 1008921229187940496) (lf 6125057697579801018376) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1007707) (lf 837755296490520604)) (node (node (lf 11879678096) (lf 8412634137495366893632) (lf 11879678096) (lf 11879678096)) (node (lf 122610379350219) (lf 101164465340428) (lf 122610379350219) (lf 122610379350219)) (lf 3424565) (lf 8634103132980131954716))) (node (node (node (lf 900799099506311300) (lf 1117018059967332392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1630403) (lf 9150639022727563657306) (lf 1630403) (lf 1630403)) (node (lf 1108016365720617126) (lf 108856349114400) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 981870490002604060)) (node (node (lf 120409073885339) (lf 12885426228) (lf 120409073885339) (lf 120409073885339)) (node (lf 129207314800843) (lf 1130494776941264932) (lf 129207314800843) (lf 129207314800843)) (lf 1007715) (lf 1026930675532202056)) (node (node (lf 126455045701766) (lf 128655075131446) (lf 126455045701766) (lf 126455045701766)) (node (lf 1531287650685304852) (lf 855758700152176648) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2007261) (lf 819740897712701468)) (node (node (lf 1387172460461588500) (lf 9150611986836148224064) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832803997) (lf 7674539170375017906196) (lf 14832803997) (lf 14832803997)) (lf 3547567) (lf 100059182432296))) (node (node (node (lf 6346382602072256233604) (lf 8412580083304722071596) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15369609417) (lf 136354877866086) (lf 15369609417) (lf 15369609417)) (node (lf 991273) (lf 972867685371428900) (lf 991273) (lf 991273)) (lf 125353654517800)) (node (node (lf 86322065875085) (lf 1035947767908483124) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906480331) (lf 6493884492663606050824) (lf 15906480331) (lf 15906480331)) (lf 2056419) (lf 1117009264881107028)) (node (node (lf 10994736881380184383522) (lf 109963645616186) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 135254830153926) (lf 8781587002582412951560) (lf 135254830153926) (lf 135254830153926)) (lf 3383707) (lf 7084387479601361141788)) (node (node (lf 136352328261814) (lf 123158724870216) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457250336) (lf 999883785980035094) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067) (lf 1008906378532012072)))) (node (node (node (node (lf 1335443) (lf 1026930672914726952) (lf 1335443) (lf 1335443)) (node (lf 1564735) (lf 125358016593996) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 972886377069330454) (lf 15772475619) (lf 15772475619)) (lf 3482023)) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (node (lf 15503843527) (lf 792714906532446228) (lf 15503843527) (lf 15503843527)) (node (lf 892973) (lf 891809487940616234) (lf 892973) (lf 892973)) (lf 136348770959412)) (node (node (lf 1297089473536073756) (lf 8633913996089433210934) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 6510223437) (lf 828747002958528520) (lf 6510223437) (lf 6510223437)) (lf 16712130743) (lf 1117019160485757030)) (node (node (lf 1062952877965025420) (lf 125356808634426) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15101272277) (lf 76968632778764) (lf 15101272277) (lf 15101272277)) (lf 3260711) (lf 112160655638556))) (node (node (node (lf 1220741) (lf 14227767336) (lf 1220741) (lf 1220741)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 972862187813290010) (lf 7449927719) (lf 7449927719)) (lf 3539325)) (node (node (lf 14564139157) (lf 900822184887795764) (lf 14564139157) (lf 14564139157)) (node (lf 14564270217) (lf 1130500273828397082) (lf 14564270217) (lf 14564270217)) (node (lf 16040935630) (lf 7969930297422576746566) (lf 16040935630) (lf 16040935630)) (lf 954865384912748602)) (node (node (lf 125905692565637) (lf 9150503894947532996662) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698586323) (lf 7010501413119470108680) (lf 14698586323) (lf 14698586323)) (lf 2056379) (lf 954848888546983964)) (node (node (lf 3959857203) (lf 112163071557696) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 855785093665898508) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031) (lf 126454307012636))) (node (node (node (lf 1155085) (lf 15435874344) (lf 1155085) (lf 1155085)) (node (lf 13624729795) (lf 125359358771296) (lf 13624729795) (lf 13624729795)) (node (lf 6913040425) (lf 111063023042592) (lf 6913040425) (lf 6913040425)) (lf 1116978478555529244)) (node (node (lf 981886983818403978) (lf 1035937872303685684) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8634058124478226456714) (lf 138001461477438) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 811059) (lf 13422878792)) (node (node (lf 22542605918217) (lf 7822284280641524072506) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832803989) (lf 7305703361494888349704) (lf 14832803989) (lf 14832803989)) (lf 1810621) (lf 1035913683047710748)) (node (node (lf 11437512784544503578646) (lf 128655746220096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 936830091722489876) (lf 15101321435) (lf 15101321435)) (lf 3162443) (lf 112155286732840))) (node (node (node (lf 1187979) (lf 8265042159511796252716) (lf 1187979) (lf 1187979)) (node (lf 15369674957) (lf 1130488177992351752) (lf 15369674957) (lf 15369674957)) (node (lf 59930564976683) (lf 7969849213937586257956) (lf 59930564976683) (lf 59930564976683)) (lf 1105960)) (node (node (lf 990895282651873428) (lf 1026943867054456884) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14027432077) (lf 6124985639985762959368) (lf 14027432077) (lf 14027432077)) (lf 1859763) (lf 1026940571136852058)) (node (node (lf 26941055131661) (lf 112162668904506) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 828743704692031500) (lf 66526963769429) (lf 66526963769429)) (lf 3260681) (lf 9150422815860589019164)) (node (node (lf 11585104751532957909018) (lf 125357748158536) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345490641) (lf 118753161642006) (lf 141302345490641) (lf 141302345490641)) (lf 3490139) (lf 1116992771199516712))))))
set_option maxRecDepth 524288 in
private def p24061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aae09381468bbb0a6c1ba44c7872a1032071c09506120222024c04901c61774263830f1a9d038e0718049958e2ad46b28049155a120455844c7898e042408b8ad2898f2a9c0868ab285c72abc0848acc81c735bc29d853d1a2a0174277853f09f2038c5558d6515862afc18284c681c7038c01082e3061e0de26b7c311155535b61ca83749a9f152c2a4853d0a7e353a563c53b158e12fa6a7c05b1a9e038c009809b011202340824d678bb215e2563c317158d2aa602e8aa885bf017416f4d65819a17726acc3910819355602e82e299e701140444aab80ba2aaa56fc4b70f7d2b5e04181b8958f13bc27c831506f12aee18884be957306a40d5881a8057057c015804a955714f429d8aa984b20b8a300c17b0365169e30085a6954b353c2ee47298ade08e22e6c1271ab1171e01e8ad089cf018c026857d0b09037e1cc80c48093355406f85dd0092171c29d853f134a243c0f98a7909f613bc56381ed037e142c394853d14b2016c27384f70a8e2a940e885bd0bae17c423d846908e6281c53a8a7102a610dc020827904da291c012833b013617341a94aa59aaa037c2ee80490b8e14ec0f7890f0a96151c09981351aca2a760cd81a10bf302340dc45cd86f603122e3ccd90185168631b85c680ef0164046819500ed15be31385d081bf152c2a485f901be03fc29d87c3153a139c27c890f0152173452340df9aaa15bc29d8957154a15142a585a11ace087c1278ab91a82007c0aa8aab01be05845544aa58a8a152c2d08d67043e093c55c81db1a82007c0aa853b09ce13dc2a3890f01be2b5c09c843714e118762a186250c6e18d22fcccd90ade087c2d08d670bf229fc552861d157314ec394461d8a76255c2b78d5503b62aec30e816b157117e62a58545017609322b7c56f19e517361c783608adf14ec2b7895681bf016c29e853f01c6037c2a58549003e002c04d8141032a04122e2c6370bf115be0e08d550a6614ec2e28a790a0a145c2b7890e8b8b14ec2e289df0a7e07d41178ade8b8b355429985cd038217126b5c51703ba059411945cd8a76355429988b9037e17160ff85c50c8217346b4c1ad046534d669a85c48c4f18a431345e98c6e17a22d7c50b037e074a2d0c2310b4233ca2d1c5a30b5e06ba6b3c53b0a7e16844b34d658a7622a22d0c53b0b4208844ef4d37846634dc2e24d63837e07426b0c30b097d357e18b84be9abb0c5c1f34d4b8a7612fa66cc09b1a812b066a581a515812b460938140958f14fc5634ab78a162ada563c22f03de08aa558cad102122ac255bc1bf156d17762ee8aa5020e2a9a556cac702122ab2562c62f0b451676311859c8afb188c2be459b82c6166a560cd57155604245624ab783a234ac0ff46318c8217122eec109021e2ada2d0c53b12ad166e014804a8b0718c42c1456d89c6150c66c862080ef00e403b456b8b3616842b5856d0af217746ae804e8bb7188c2ed45b18ada16c2263c4c71581357600182949aaf152c2a2853f1aad356e09c88709ab301140f181549aaf08ac11781e304a5355629d88629aa706940cd4ad595aa166a6a8c54b0a8e067a2ecc62f0bb135162a585450a7e35126a7c53f0a7a353602d80de9a0308fc1154ad58c5e15e22c4c6310b11052e02e8d008287050c006814a956b2b540848ab49a9705943ea4d498a7e08ba6a3c0450c3b049c0aa45738ae618726a2c09104a608aa6a1c00f00460502673c03519cd18ce31985429a8314fc29e8ced80b6038a2e1cced07cd15de27c84ef06e915d62ba85c28adf07fc2e285c70aee15bc2d985c103a205840ee4d2b9a56171269fc511071a14ba69ec12d025e140a68ec21907b2347269dc0cf01dd16d631b85b49a73340c0124d378aee173269ac5770b9a08d2699c23503be34c62e685bf8c8216fa697c5e90c6e180a696c11d046916de288833d071e0f5c05a83608ae316dc11a85710ba134ae32085b29a53074c682c5431a0a16da294c5050a5117ae31485ea9a4f17fc30485c89a4b179c2fbc6410bed082e29f820a9a471634690c6290b6d347e00f80210851347603681009a3708642b0433787e6189c3148604865b0cb404183369a33002c01082889a2f04a46894cef84be33ba68ac05d061a097c17142b185622dd41538b6e85630ac41558b6c8b5f18bc2d7420d8a7e084c1064d138a7e0832688c08307cd343e28e85309a1b085c2b04d0b808e14841504d09810a021c0124d078a861834682c6290c71340e094812b0a050dc62908371008e0c341504d01861e0b8a67fc51d0a5533f618b808899f70f441814cf989e213f41b94cf78a3614c267ac879042625a2679c53b0a7e2692678c0430122015a677c05d061a0b6a1bbc37709e60dc2676c5450a9210321ffc3ff07f61582675c37306e214846744ce580ba09646724ce9860e011c15b82570541339e0218093057a015a15dc043060e0aec1504ce585e60c1416d4ce38a8608cc31a86370b9d33861ec821b0ac1337e1ec856099bb14dc1628497075e336e2a185f719b3190431944858a6e125c162848499af150c2d5861f0c7533561e8856099a714dc16283b499a30c941958088999f028c06e4ccd89fa13cc0aa84548687141428b852886830d041a180249997141429484d503a1332629c81c1044207f2663c49d05d533160d5849f031d330e18e8321142d) (q (ReplayFast.packedGroup 6 0x2e065c08bdd01d62e8a5cacb951849329610f8ca48aeb077c29485750c59393600c80090171392e31583429c83017424c84a31c821ac2724c3350605391e0df8d289c8b017402d8e43868a0f12720cacd0d5d18fe28b81c103a618fc0ef4e3f8382141429c837f1a521a5271ec6e706fe1b8a71dc6f506fe1c3271cc6a906fe1ab271bc05900b60f4c0804ca580b6311c65281fb195d38d619d85af1c6716ec2f783569c6314742974b9981da039c5cc4e2f82f638b603f81b69c570dfc19d8dcd9b9a1882714cde706a5389e28e8bd5873615942974b9597aa03b45ca4b8181ce03a45c04ba981d62ea25e1cbe3188e03ac5e14e25807601ea711c50b0b6a17cc0c681d683fb12640b786330c6207f2665c12702ad17462e785d10b6a189c6654e2186760ec270fc413085d387602d8d129c37141470cc61d0685385e0d58ce282f3011c1bb40d189020b9c0328581158a175c16382c9000a03440bc4e158c0e18ea709c4a9091138460bf812502e1383e02080249c1b108429185029c17020c25f4e098362085c258806f033d048e091817d02e50a4618682908b1f0184178858f01e5381e10f82069c0b34842e84e03844e38060e182069bff0f6403a81049bfb37f43f5846f120d37f623b846b0fcd37ee12980e3081937e61d38df787a610226fac5650ac137ce04d80da9be30e346f2429184be0a82143c287001e0a426f7c03b05f237b612c82889bd714ac27884369bd306f42de81d09bcf17bc31d4de587920cfc1b04de3867a0e241b04de1893a18826efc52506f1377627e84370082096c1444ddb867a0d826ecc427004907a629281e89baf10642434dd587960b541df4dd38b2218ea6e8c525071e0dca6e7c5ef0c5614a26e6c5eb06a9372e313835509a614a26e4c41d083600926e3c33f077d371606b8dc3868a0f026e0c2130ac115be2b782349b7f02d41b04dbd8c2e18e26ddc54309a214a26dcc5e30bf936de0df82009b6b18742944db3823a03c26d8c33b0769163e2f1858e9acf002c0a04d1d87b2347410c808900b20402625c3cb0789306e01d807897ef00f40a341198232043c60d411982322fc408b8c4a82330454088811917ed306e08981111835013e14a8d67009d36be28781469b5b107c2434dab87a604126d4c02f00f1369e1f28345077d36961dd8cce9b47020c2608da1883e12fa205c3a5080f102c2a8840695ab0d141e383df077d2b362538d7e888b109c5664429888a112c28142638852140a130c26304c2140a028c2af0882014456a814e9b3f2adc1444d9d860e0a826cdc33b075d366612285609b2f12a42464d959a6208ca6c9c22b045a08546c54d91812a0cc26c7c041028136361ea85609b17070c6894d89898212fc6c3c41f0919361602082889b072adc1464d81862e13026bfc419091935f620f84549af70f541b04d7982c6009c0254d778516008c0a34d7183a216d42e7823297fb340c0a34bf397fa35c40848bf29aeb18c43194d7384ae0a22614c02305152ff65fe8c28825712a40954d71820e2ff26b7cd170281359600a81409ac7340c0a44d4f84ae0a820cec4ab033506660ce855d033104ae0a0812b09192ff60878bfc9a9312a42b04d0f9a0e10ba67fc08f05fe01ea663c4ab033d168e0be81230b452b1e2a185d504692ade12e864184b6140a31fc5bf0b650fce31d860707e518f62f2863a8c6f0cec1a946358a4a07b21b8c37106e518be2868cfe8c53143468746238a722ada30fc03d0281120e29a8482876714dc1d943af8a6e0eba217c507085d186618f8cc683ab142c0ea41d38a16074a0ebc50b03ad0d66284835886af14241ab43558a120d520e8c50b03a107f629c81fc876b14dc1da43b18a6e0ec2100c539040107fe29c81fe86a714241a9460d8a1a2b1a304c6290c1917ce31b86348b1718dc2c545df8c4617ca2ebc62f0bbd17562eb85d48b97175c2e545bd8bae16f22d6c5d70b59164e2eb85928c0f182430345ff8c1217fa2f7c6090bdd179630485e48b2318242c846178c3e185a2f1c61f0bc5183e30f860e89c7190427146158c8218522fac6190be9166630c85988a8718fc2a1463b8c7a150a31ac6350a8518e631d85428c4318e42a144e38c42138a6a0c50b1ac533de2868cf685b7017416d407d80b201f203dc05900f510de287843682ab01140aa42dd80ba0b72170c05d05c1122629d848882b301140ac4157808a055a0adc04502b5082629f82088a57143429543618a220d821e0c53d0781123629d848c878714f41e143c58a7a0f121dfc53d077d0a8602382a080f3016403c448b8a76122a247c53b091d121e29d848680af010c02b452d8a1a14b2298c50d0a6114be286852e841f14fc10742078a7e081a667c05b199d037602d80dc81b7016c06d40e180b60382680c03319e12a4e0248a92952301245484a8f80922a3a544c04915112a0e0248a82950301245404a7d809229f253dc04914f529fe0248a7e8b47168c0b94ad3895a1582566c425004916ae2dc80fd8c3e16aa07dc0fd0abe03ea563c39719fd2b0e13f80b884a30f9c1a283c4849715442af824a849309442a9824895672acc55fcd4905c52ace27d84ef03d60b8c29f8d00954f061c0168062950f01240bf8a8685c70b8c08a810b154d2ac600f8d40955f00841474a8b80922a2a556c023051d) (ReplayFast.packedGroup 6 0x87c2d6819117551a967268183049e03ec12583d1078e156c0e085170a0a14e41d6805d031a195432b865d06761234207856c875b070429c805900b60eb437687010db50eb628b850500ba016402d8acd091a103c5f986a5094a01842b68b93075a11ac37f46a59c561b8c2b6833b0dc9092e2ad81c10a2e141429c805d0cb21bc412583cb0dfa0cec06786a50e1a2b342468709081e128c2b646a583821264737424b849e1964373806100ba016400e800900b62edc5c9816f171e2b3414740fb98761ab412580fa8d2705bc112c2c51945060e726805900b608940c18693043231aa349c2250cc9138e09d8d40831b017424c84a30cba2b3432d418389c6060c1f480fa8307093c27185170a0a14e402c865506fe192429486250b6a17cc6a0818d03062eda07dc1c10a0a14e4042801100b2016c10c810101f634741e680a70d26074c2de85430d07129471544e387d2141429c805900b639043258219049638e4354863b0bde040407d83cd014e329a125c21918e9089672685050a72093c34182251c821aa42a18c830b261aac067824b00b2016c1c78b9b187e01840bf81810d4e310461a82751a02032a125c37b07061a9413a86a700c203cc05380c6844b1a0c37d824f1c9a1a0c1128c8307d2021402e833d07ce0e3c1b98cf90a42130424742258a0a14e411284a30a86172c0e0851701ca0fa41258c8309c61c040ff838f194a0e0c35744e3894607040b787071579092e29c84a30a8616b4319805d00b61bd40b7841303fa2af4271821f019e0ce43778c4b078a1b8c0c8c24b00c206940c842258a2e0fa4282853900ba016402d849f0be618942948383044a1abc56686f30dae320c37f8275019e1ba436dc061172508960e0822503f91abe072805900b638ec36d8c830e0209d45c88b928d0739342828539049e0dfc34186af0a2e14a4312849f0be51abe1bf805900b639043578dcb014e2f0c23883990d491a0e1bf8e2f0bde0d3c072853900b200640048683015202e41aa84d30a522dfc71186248d070dfc35b805d159a141429c83430c4a1a0c2f94e2f8a0a14e4315863b06863902338c39906e5093e73681f50e5e093c71786711c99394618183270519393623b86668d1701743454e3f83a62e562de862d0a511a2e25084970d0e2b343454695814e372a338c6b70ce211dc23586768ceb051c0d046719cc6006c0aa823f048e085c02c805b0a1e12bc0d08561026619d407d86710c8919d629c8505014e19d472683d51ca211dc3108b8d0cd119d628b80850022016c61d8c751a3a0f3472886951c7e11dc33a46958a5218942da85e91a821a5473486968ce32df45ca81fb0ce1398e10b8e4f80b2067c0cc84af1ca938de30785b89c5f07d45ddcbbb0e5d378e0de81d2849f07d4397824f177531d602c805b18d70f5c05a81029877086471b4bdb8a4217725ddc4770cd52e8e1e78de2972301843764b8d9a423502127c17b00fe06dc127467180b2016c5c68b94849f19c42af8551049d2e3e29c85050d621c0428b83c9078e0f2c71d86ed094a36d234ec18102fa2eea34dcd051a8119c60fa872f18ea1a6c5c7869d0c8a2df40678e4d190611dc338469d82f601fc72f869d036e2e8a34ec16f0cf62e4409a869c9747391402e8acd010a2e8c5d584a917a736242454bab8ca2033c3724ba39c9e2eac37f4b918d621c0428b8c831c7614a434e86250b6a35025c7c17b0012006c5c78e2f172205047314b8f82f601fc02c805b171e397c6178187036e30ea5c8c05900b606040be8b908d3707d43978c750c8a05ec004801b17a60504122823b03ea1cbc63a805d174631ac5be8b9517b607ec566869b1cc531ae0bd800900360504122823b02aa393405d8c830d5619c46358696974705ec004801b028201740678e6317462b3434dc69b026a04ec33b469b8cd204dc34d4ba3974611dc3344ba382f62e8c0df81350cf639be0b78abc97b72df40b7872a97a7159c0bd807f036e093e117824e96fb2f4c5be80e901d62f6a5becbd300b22df40738b9e9cdb08bc1714bab80b2393c32b867100c206a409b8baa9c9f393c322c4770c89393e02c805b019e01847318b9102fa2e3a71ec38908191c06380865c9b9714141bf863b0c4217bc6e54e2b80ba12642518e4e98eb0864042801100b2016c71b80fb0202347405380b5079a1a4c2d785bb0b7a17bc63a8e3d0dc639a43724c758a72141473646938a72141434c86930d2a1a5c2528e2a98e30b142414c6b826a398c63581fb18e22cfc0b18c7a98d731d460081db18d539b625285429cd70b141d74e6986760d52653c35506761aaa641c05d00b60f247304bcd95aa1aaa5e5cbcb16f203a45e64c0f82de0b146538c0f03b6320a733c35503a639962de85f09cc7016402d8b8b185e05fc6184e61867e0f1272fc0091cbb006c0a04b8d971a076c5e58beb01da2e12718c46f0cf930861ed83b097a306e40cc4707819e1c1a5c6c05900b630845e880ed17192af629c805b04022af46ba4c2383ea38c25e9c05900b62e3c61180ed17a5396e0cf8e5980fe06e272bc4170a0539560048e538036051a2b9c6390ae6133a728c05d0926127424d8e4f8dda2b343744701819e1c025eec5390be51a0e34184990d392e8e249849f0d1507f629c81fc972b016402d8b8197022e522bac5170ae9))) (q (ReplayFast.packedGroup 6 0x57607c804700860ac407c804301960a8c043808102ba0cc20d7c3df19c905762218b5101f205e42bb82a305fa361c1ff815d0026001c00a861f17ee086c561415d96a2110c07c817905ca0bfc17e82a31b0e06bc040815d0372011c021858682bb2d4422180f902f20bfc17e82a31b0e15dc1ff8013000e0fec10a80b902ba0ff61ef80dc87f706945a8844301f205e417282ff05fa0a8c6c381af0aee0ffc386868f02bb010c05a815d05562cd40838b2482bb011c0228043169a2cc457c8b41164605740748642835f15dc1fe83fb035d15de023857687f70fec00a86ef0c3d0ff6023804307fa0ffc122858796be0aac5b143fd80860ff454441af84622e540218aeb035e2c1c0848b26835f0114021802d00ce161c2d881af02ba2ca40848b0895d7010c577810915d52e5602186d315e205f457a4b7789263412369c17f030e2ce2347c0430026001c05c821b0d1e1b4c57b8b3b161f06045aa46d383561b4a201c2fd066103e65a880f9008602fc597804302122c3a0dbc081036d0ff60228ab281f3110c5a8804701f20ff405f82b3055e32c2200cb950b5d03e602380f9017e32ca07cc2a305522ddc20084030712012400b8007051a0a2428784ad0ac202fc07c8c49021e305a5bbc0bf196d110e221871096eb18942da8de296db0acc15a8cbe96a32d44023804316022db41598be496db011c5a88be716da35c25a8c2af16a12db602183fd01892d4602182a3010e020422b8d1d16070cd4581445780860e54062444380860fa41908457088635c4581444387d2115c19082a3010e0204023804308860cd45b6444388ae0a8c0438081066a110a38fc417086d1bde27e84f106e9110e1908c41010e01140218b511bda2dd41c186f70e3e110c2608b769bdb010c19080bf16d136861de83e68def0e0c1be86f7184f1484635445788ae309c19082a3010e020402382af056a02fc19a8cbe88af0abc19082a3010e02040238da088a7115c27884529b430cd45f24d87802e001c288850f0519309e19082a3055e309a6b8c2a31785309e0438081008e0cd465840f98026001c07c80b8972f2e5c61380eb17492e5e07680e7172d34fe10a822a9a6718942da81d0962f04e46a04aed95da2bbc0758b1695db03b40738aec9a3b011c02182a71601013e0028001009d30f610a8c3c852715e42ec829283e3147c0f88bd49a1b12bc2b04cdf837a35c2653c5b50b9e32960d68238994738dc0e84c55810e011c62a4c758a3a31ae023833d06e931561ba834507cd313e22a8da108ad31061cd8179010e011c1f3851d068a0dd261fc21b1bfd30f61e680d701fd30de2da81d2965b2ca40b28b2c986b02040dc4c3382ce05b46274bf39cca16ba5f6c047008a2f3620b84549787021c040833485770aec29282608ad715ac0a74bbb821e04446994bb78386084c1044bab9a120a825c9c31505412e4617c8b8f84b20b6a1ddc3bb19d92e1669e815496ff085466f4267868e099c2814abd877a33ba557c08b00ad1c3607c8df28e130e44202817919a11c1e30b85fc8e03084470146ff8a7e08442b046fb894a0baa37ac33d0de7149428146ef8ace3432376c5250ce21b9a374c4d309aa399a373c345077e0a441bc46e58a7612ec55a46e3820203fc01b807a8db7179430846d9886e01046f646d788321222358c4a500c21abe31c85e305e118f631e86188d5b12dc20a84828d57086c2588075033d1aa6136827d00491a9e0058aae8d4b00ec03e469b80ba361a349c1330cd3142c34d4183849e060c3348bd50d261a5e39084650cf919a60c186690d2711dc23086788cd3060c334851d0cf919a623c84650e421b6432ec5650c19060e0c1851b0c971cbc322c4770d01138e20b83ad853611520c1c1830a7203ec10b805d00b20eb4282846b08ee19dc56684af0cf60684334849302661a6a1d6c24f17aa060c29c80fb042e017402c86b30cfa07042378717159a12bc39381a10d3e124c125c133044b142c3108d2103a107f62b28d3e81f703ec0c1c1831775076e28e852c81f703ec0c1872e8323146420a856c831b0174245808500ba36220c2c01b02a9060e1278e26825738541fa40fb849e0174726818301f6061432586ad02562f343548e410a0a14e402c805b019e0cec2a186330b2617dc1d8818d0d4e01845c2810901e10636067805b07a207f4358816f022e2fb2095cc830d56033c02e80590012016c61e8b9302de01840c086b10d4e04ac6194185849e39340c180fb0a2e06440c68185093e320c34b85050a72150c2f985bd0c4a16bc29480a706f6031a0c2c50500b2006c02d80cf038214e461e8b9317de06142a185cb03fe076c0aa8c36831b320c32c8657031a093c02e82250ca211ac32d8acd0d261972112c4ad08d6196a0c6c3cf0c9206340e085170a0a14e42a185f30b7a18946a081d309c614a409980a70cb60dec1b084fd086d06467268183049e03ec322819102de12640e08059157a2edc0748c54832339340c185050a7201740c8870d159a1c2425185430b7a138c34c41918e5639340c1824f01f6064432281fd044a15742b3824f045e0932112c05d00b6123427e83c5075907f602e8acd00b2007400484a91ca106461278e4d030603ec02e824b078e0f44352816f0322195c112865083230704282816f093214e40fe8543157a) (q (ReplayFast.packedGroup 6 0x4ec74a44238a46108c2814ead827604e43e94bc38a0a2f0a755c5051b69203e238880e9d53087c1054ea789fe081a752c4730e993a8e6f28ea184b23a7e01f828a9d3b029c6f14bc39c4e188426a8bc29d37389c28a87be9d3314545114e978a42115a74ac50b1ce13a4e286853f0386147c2814e9189ea1152747c1c3041d36f62908db506f636f41b747cb827604e43e54dcb8152372a5bfc53f16fd3a3624c863a9d170df4744c33b1c513a1e07582ee89d31394274844e9d0b04e43ea4e83826610da740c39b0c5d395e2928e569c5314247144d339a660d0a73fc52506e539f6290829b06dd1b6e17786db085d39ee01c807c9cf30dfc7134e77827639d60de81d08887110c2a14e739cda297a737c4951cdd21ae24c849710d539c66f48542943708440e182270411228645084a309422232450c8a1094a286a737c499092e222a547c061151d39b61bf8e6781521ba2731c03900f139460de8e389c9b047456346138c22184c2de85ef1c8e07525a8c37f0dd31ba45a84e4789c20d5a720c497092a287271dc08f00f138e609981d09c6f0d3406c83c09c5f017c0d14e2b8b7616f42f7854309b20d5a59acb3506ad389e2858db49bcf379c1ac4e1f84be0c3416e4e15819a0eca708c0dd041934ce0de8d329c07105c6ffc5210a05370629f8dc0923716bc0e981bd1235247e0de891e9beb141428389069bdb00a436f46c980521b226ebc09300ad371628685630ac136f627e844e8e531ca42944da9819a04026d0c47310c5366628e836e9b0f14e46b8c50b1c8d35962f786109a4b336c6d84d1d869200924f9c37f070227ca5a8c5290c4a16d42f48b5099cb13841aa4cbf84ce355263ac41718e932de08e80f4996734941ab4b6d96da0d52658cde706ad31d628d844e98d334840eb4c4981523122633c025039631961a4850298b30dec1bb4c5796da0d5a629c4fd06f131361a48dde9893047461acde3183f381411c4c1d801e051a60bc1b103452fee2868df497cf06f40c84be59b6e34ac6a04bcf8642281a5bacb75068515be2b78342978734840e94ba98a0a14244784ba59a42378a5cdc37d06fe1e5a502c37d06fe28125cbc51d0a052e5606382bf01851936014864c96db39940eb4b69823a03ba5b3c09b01712d8e2d78cf496a30d5459ac4e103a52cce24d8a6e96630d0c45d4b2986fa0dfc4704b278a6a243a028c16700a11bb61a286ec8b1f12942c74b2589fe083a37ac5110de9139e01384e693fb0f244fe4b15892a387a0fec1f503f91ab624986ac96270f346e24b03894e375a57ec38d18e91a2e252868a955f00bc5574aef83ea389a575c25905b92b3e1e08ac38a02344a547c6390bc60bba500c395081127f606b84f293f3142c6de48218b5234842d6850b03a2136c2a1481f99d610123aec39906ed1d4600f800b028d1d3e09381588ad713fc22a41518832129c21b404f809e15aa092c12502a11c3601e80b88d1f124c24e849b143505c60b88ba9185919ce1e783608cdb0254203460188da118c23a8a6a8b63148c20b844e8b37118423b882085630ac41578b6c8b1316244fe8477103d162623c847510ad161622c846d08d628022bdc9fd08c227e21ddc0a3077515de0458da889e70cfc1e044578a062adc201c42300490fbe117822d0422344a197c30f1b410c06180832f0e9e04e43a8432f826a04dc3ae43018e621d1409d873281f314842274099837a15b2014c0f900520abc0218099072a00a46b882a71629065e0538ba2813300a407c8099054e065a154ce1507f1065e0cb804302122cca0dbc3bd01b9065e151840282e303b40738b9a81f303e405385b082bf08e41fc86070ba502ae279850103d902661578028810f3794144402b835608e2014c3ef01f2011c022845718ba314c0558c59005206dc0cb802b032a31340af8081000e01e40238acf00862a3c1518087055219b41e9832f0ce60c6c633402b836e065c0238acf00862a3c18082a88053011c5fd8099008a314c01482a3002e001c5d281710b361614031806502f60b942bb8c4d005615ec2c4868e8b37011c0228c530052166a0b8c04717f600a40728b9702e2045463241718026036c0fc8081008e08fc62b8601008a011c629812502e216942cdc57d0567059c02540ab81f2011c22b804518a60fbc009859b0af22b1405580e505662e945cb80db18ae07e470842b381f20fbc22b804701560394040800700f20acc17f8c668c87126c2a140ab808e2fec04c804518a6166c2bd85890b0600a415180ab069e0acc6338047002e001c14482e505fe01945d244578c86115a347c0ab069e0a2222bc457008e042460e464385660fba30fc3cb0605115e15180870102115c19a45b18086031222bc0f9014e115a2bbc0071ac90fbe023804316260424598415d814e031208bc047008a148422a40f987de057405f815d072a03e42bb82a3055e045a154cc35048f091c6cc41178086021c0408b0281f303e42bb82a90086045c57e4587808e13f427883788aef0fbc0ae80f9017e011c08b8bce888716f40eb43ef87de0a8c0ae8403872a2f0a1f7c04308060fbc1578b6887df03e4201804302ba0aa459783ef072a1c42201c0471962010c02382b316cd057607c83db02f103e60ae82af01f2011c2018c1f021231a2201c2b502b90fee04380810805) (ReplayFast.packedGroup 6 0x2226446837f140a38a2435c5b7145d044e133886b02262234598436f853603e2177c29b0a422b0c1b7411394ce227429b88b105de142c29b863b0bfe0cec08942ef8a1622743108d2111120bbc49e48b1838614dc285889d0c7617fc533833b042a22c450c48af842a344a443c3ed047121ae2db88870a6e142c4358897128e06f43108d2103a204d441f486b90d616dc44385370a1608540e18a47058a18ec2ff88af06f622cc19c8e7f1a260f6c70a48b3842a22c666980cd1a2522be28585370c7617fc6c580cd141a334a435c5b7142118762db8a38822733740898cd288cf099c474886b0b6e236423388f70c3a23ac47088f111f6243419d82c519b5187647482670b6e119c47b886b11b223e45d4861d115e386445948af90d623e45d488af1162386445648b18676336c31b82c50bde392c45c48af90d63864457461d91d2099c2db846710d6236447c8ba90c3a0d0c45848f791b222d448188ef11ee23d2474c46704ce23a266dc31b06a60bac2f185ec941b134c71348f78a2e2832474c5b711d223dc66d8bcf14b63b2c5044cdb911a0dfc5028ec7129a2cc61bf8e8891ef16dc474889d11ed28366e7863691ef2cc453448e99472221c4744337866e14a2474ca491dde2814449cec7128d221e44384a5092e224a443ca0d0932221a37dccdb1c41119e2db86fb11b2099c77c886b11f2070c29f886d08ce23ea436c86b1d11119e46d84671c523b9c47b486b90d623a44364efb9b6223b4162890e9df316dc47946fb84ce1bec2db8a49042a2f3c2858ed10c7617fc0e18d13019a296c779cdb114520b1453c4ef18676334a525c5370a6a292a773c3391a2d395e23a89ec8df7099c37d8a050a162234598837f1b6a35be2698e289a2f143c72b46fb8b6e281428582671422223451789ed1472225c523863b06360b1437d4a058a6a2812598c9f7149e0e047444a159b7616f40e884db09aa36d244ec89d092e1264444489d942a129444e4a2d883a106c76b4899842a3b94256843704e2345c76b45878a6e14d45164267895a099c10a8ee5050635bc21b42679dce035c38082770b6e099c48888d9166223ca133c4ad1dce035c14185870e0210dc6a38ef704ee16dc13387951da229247798a5b06763bc47144267895a3b9c06b82830b0e1c0421b8d471dee22641334ef78a4211542288d151ded22662858edf1dea0dfc29486250bd218dc1a9889909b236d277ac47708c2212a133c5b704ce3bd4290845508a23bde14f8d889deb20fc2348a4496632cc431285e90c6e23f2779ced10a16253c53088dd17ce2992778c37d14113ba67748a391ddf0e0c4f64eed828207241034eeb929e0df449c4ee986fe0e044fb4267865e099a2c3c0d301ae016c20e841b1a12161c76b4ee78ad23ae2772c4ff1a2526ae4d589c09653069c11948dd949a0cec51b48d991b22384481837d11e1236646e8b290706236246ec8dd070223ba4d5c38313553b8e4a183811265392602c805d00fe02147244ee19daa081a76fc5170a2a255247cc5370a6a23e22c3c3e70b0d3b7623a87dd88ee1f7276dc47511b923a625288e89db3016c10546fb8bca1bea76bc2151daa00940698d129dab07240e580249da710740984d298a1634a2768c5370a6a295a6ddc62d1b753b3e31985f719a53b3618f83f29d6f143c29f81c9083a140a26bc49309ad36f60538bc29133124c24f88988f2b124c3ca4bcf979e125c24c888e979f229c2528a24911b124c4464abb897632e2177c1bd10520b8609a81d084cf3adc589889705de126475b85350a160b0c68a82670c72185c3568bcf1489099e1778eb71a2a126429a850b058628bc52486390c66185c2fb86ad148a105c2908267128e145c55d8dbc84cf143c29f82c30386140c133833905c20ed475c80cd143615a275cc50f095a2dfa75bc9fd1d6d379e6818140979f2aec63a42ef85de29c4551c46f10c5281629b8a58860b029c07f42ef940a096428582c305de223435282dd060a299c3e188a9144e0c7c75c42ef940a0bbc17a827705e60a0c53384d7148e142c7668e3701721f0c5038bcf01520df45518de69d9b281c52c8ecb86fa3a22764c1351ce93b1e28b8e26940b096417782e11626299c26b850f095a2dfc13b8a471d8e15945028a591d1314dc7444ec784b235541888d150a1e12b45bf82770ad231d4762ca0708c629d2761c5f31d83173c11c42e196260b8275ec11d1d6603d26ccc1ab099d27ee73687c28f2b127c45344d7893e22a222bce9d01fd0bde29f80250392115a177cd9913fa0f2419f83c1019a0b0c4fd8ebd0db6299c17786db0792144417b82750f2a29e476084d68f2b1edc23687949d83159437f4ebf830e075a4fdcd9913fa0b0c75e86db13f60bbe51382ef0f8527ee13a89fa9d7b36644fe850b058609fc533888d04f21a941968a2711521f0c5e78eb98c7a018454d4d999d72345419e8d98911b127424f888c9d733adc75c49fb88d611d44fd4ebb8a2e255a75cc46b14e13ade13f825905c12f0e5e184d109b638fa6cccd9914f13ad608e83f48db722a42518a7089af142c4ef88a914e204ec26b8eb516d1135e0538df085df142c4548a7100c204ec17786db0bc6135c31c4eb58b1a164c690854309b60752759c50b0b1a164c690854309b6074a6ccc38d1b313ac60de89589d5f)))) (q (q (ReplayFast.packedGroup 6 0x183c1b04a1b86fe23ca509c5351d9d100e210840293a7179c1aa48f999462c52304c6210c1234840e884df085d23a61c58dda915301046b148a788d601ca44cc215114d01ce0398099113229ca453c0d71a25226603988991155226e4888e7712b122660398a7900e61a8643888b1122204ec3504891868e3832438c4a3092a229a30ec46f0fa501ce4e980730132297a307c0a71a510bb609d82ec88af033407f43dd871a376a176ce8510e101ce04c821500e628141ee845714a2226450f8a711212142c31c85e30c6617dc162851d063e0bb41cd85b700be29042958ef10aa236a222bc09907ba01cc30e850711322814307889108ae22a2307caa30a0e281444c86390c1e226c09d8b149137141c502845711d9187604c807307ba141c44c8a0511f2226a154c31f05510f764e9809907b21b6c0398a0514a216dc10a8a71114a2424520850b0c3a17fc1ee8e21019a362c4748952941b188469485eb19c9274e04c807313a611bc3ea49d38736141c28e86db140a150c2de89d3027639d4350826712ad1a8628386a093a711bc3f6490d88de20fa47cc8fd0276150c6f488f8920717cc2e7802a8db7124c36d48f9929a147c0f9846d0a620ea44f848d9816a0e8c1b0407381ae0f34039851d068a0f1470f839b06e901ce1e680d7042a39141a28c4b18820b4468980731da9040e0f9852e80e702cc0398102917308d470281d291431c1c241489d87ae035c73042eb858a0baa1f5c3eb05d5226673788a08d5b14d428486a19a0e2c5218ec37306ea0c4c1f34113863a0baa04cc09901ae044c3508c4111311a8604c821501ae0f344868b128c3b14d4746443b88ee1fc21d6c0cd184102661d6809911f90eb621d8277013216dc479843b111a281404c82150a121a8c35086330bee3bec06683ac8877026448280990b6e23cc04c843b11f9135e0d58572887710ec1be84d71d1110ee04c88e2860b13d408d4099860a2bbc04c41918a36046e0fa8bd4813322e4502861d0a16044c2db8099023610ec46c888d0a8616f40c8894d113639d409a88468323105c2858a05111a150c2de819108ae250473a813311f210da0c8c50b0322115e162863c8323284474589e682370264502861d0a16044c2db811b111a17cc319861b0c2a115c44e89d30a16223431d85ff0a8616f410a833b0322288c4aa8ef1019a3b9448141918a1618cc30a8191037a1ab20c8c6330c2a0644356c6ad1281115e2db82151b16033449e845693a7284c52a889b139e0c7c25b8d98927b147c34a445793a62814446863b0bfe24f47788a2308c6279a08dc0990c3a046c13b85b70926281422b89d393e2118c52a44578a1624f419d8e8906fa24ec5f38a0282370264089849304ee08540e18e1d050628142db8457145e1c14516811a88af24f4744851f08ad24f6522846313d9046e28f8e930672115c7144099940a187428580990876236444685f30b9e277c45481ab023608e246cc417042a12b41418437045a3bb221dc1130a362fb420b85b7042a070c7498e1d0876362c06988d9082e3a4c0e1851b0b6e08546ee854f0a5a14ac1b28455110f078c103443b842a070c70e8bed082e12b4141843704e23b5c0938ef6813316dc502850b110e24f444685f30c36291c4ef88a9144e29d452c895703560c7c28c833b099e10ec04c48878b6e28142858215127a22346c585f30c7603342e785ff148e277c4548a590356221c744493d84ee3b12486cd130a020f1447dc30f15d522765088a2f148a1ab616286ac8c3b085430e8ee50a1623ec44e8a670a6a150c2de89031b162542481c1bd1cea074c09980a7086e156c07f48fb8c3a1c4444c489f896e298a44cc3d9095a09dc1418e49113118760898aef01ae292c066850b0b6e187444e863b0bfe299c44f8a3891b3236447cc54f0c1923de0f9852c91b3105c21b8ddd0d520a6c0938454913f28647788a4e8d2b0e5c133461d81ae292c285861d14ce124c2f985430c76186c2d685ff01ae0a0c1ec84ad019a016c4e98711113e293c0d58a2d1b620b0c34a84811d06331234ac49f095a133c18c8303086e017c099819288af0dec133c1f30a61044e182891108ae16dc10a811301ae099c18283cd164e223434a88f2915f0dfc0954713842a364c1054457920a0c161338113060a29a4458850b111a085406b83cd0c761794514831f02020d1402f83c505860bb2182c11311b2099c1828712866f0c7c19b4305842a035c50d888d079a16dc22b83050a6a1a5634a80fe860b0dfc10a80d714360f3475d8957037a0c1471f44578a16291c29a86211a42115c4a347138226035c133888d11b2286c30e8a670a6a254438887131d8e22bc1c081c903961aa44fb48e9837a0c1469448d9822622e610a88b381ae21b4116820a916314d453c486d842a035c6c54467861e0b72089c11311fa044c233891086df105c1b74467822616dc48288f306fe16dc133811310da23ca1d6cd130392072c35442ef8a420eb2089c26708ce044c1778a5a91130a6c160486b837a34a2177ced110d6222453c837b0676142c5e7863b0bfe085477980cd116228a466e8eb107b60bbc4ac48b19da22f3c31d85ff1de603346c54887910e3882444c86b179e3a22177c19105de29da435c5b71491044e1338113149e21ac1bf888d0a16281444484d31b69) (q (ReplayFast.packedGroup 6 0x17640028295059611046054005800a09540288c0a809f0fa47678ba306ba042471e8a7f05fa0f3c2b38409061203a404a8331056e2c7c026857f02162f8c2fa805b19e6032c11f8c0902ce110402745f5821617d411f8bf08beb17d46234be38216032c11f8c18963f2c7c11f80ca963f042c58845f5869e0e162fa838494ff159c1e78ecf01d22e8c1ae80e50a221bfc6f98a7f0ac20fa41a78b1f009a15fc2fa810b02123ba41c280e517c53ba611d8bf0963f159c1e78ecf01d22e8c07285110dfe37cc53f856102162c7a773c25505292c7e590823b163d0136013804c9c7b159c1e78e3c9dc7221403089e69da3002c7684edf838207fa768c02105152956011802114a93b3e2b383cf073e3b2e673840c9d8b2b5c2604ec1878a23ec1e046d7894e1b5a75fc2d518952f8e07680e917c637cc6234eb1905a2b0c4e84d2786f634ca512c153028120b6210829d08a9178618782da8b4f140427a8372859314ec2548bfa858f0b641df417586920dd20b9c0411779034669383b080cf124c24e882c800729bc2508a2480031204173806702fe000c00082c702e6169c2f0406785ce05fc24080d100ce160456285d702ea033c1644eaf9a7a0562333c0590332199a279c3c909e53a3620f8df88c7b127431e4e8b84421b7a6dfc3d71b7d3a160548de28dbf06fc0ff40299d1614843918e8500521b7c13c845b0e313a1674287111d16144c02180c5014e1be41bf85290c4a17a41ac4e8b8a3a1cb2742c02907321b7a737c3c9077d39860e0822103b9392e10982069c8b3a9c6fcc4ab091123661eb88d8833b084c0ce4df58ac637e2672c3c719c935662578d589777142c6fa452f8a3e158c0f9852e8b3f041c5dd414f8b3e15fc0258001029d388e0c58e44983f307c2d7418b8a82062c7118ec09c8b17cc31085cf1a423afc11c4e2785360e6416041b183620222691c0a90b5d14be1d3852e946b00fc14449f39a4616ba339c39f0ce527a64f989e9070628d2710c493093a289270cc23f0415305e0358c169c2b016c02e83c49b9f0dd415083729b6b2b0c43f4da99cfe14040f4408b842a016c6c98ed880f7022c03d4d998a4a0dd26c7c3950ded24661e689189acf08646d54d6386760d5a4a2c52308a924c6498894497cf148c1a08be69ab3107409e84369233391448c8024926724cc4f04d07804a034c1054cff83862742320c5250c8112160b78484831f05bc0c74ce587be370a662c33d1d2d29ee5448a8714f5328629c8535134931f629b8539132531962908c6498ef154c0824bbd80ba33125dcc53d19c92ebe5d78ca1177a060463e4baf975e05f40c38bb8975f2ebc0bf8c7699cb2b0c379c3450de52b0612883c2950f2a1c56041298252363a66dc01f1acd331612c802492db25b44b78381130525b61bf896c997f099416d49319dc60e0c49845718ae207425d4c50b175124e60ab89d085430c4c1504933934e08844ac4919879a0d3406a891908ce0f1248cc3cd12320f0416e80d51a1124c6498893306fe24e2659c4a51061328e2918be79586140a5e7c4a503252cc6400880d0442206a4b6c38312d92c9e09a8d4090ff1494632487d90fe0dfc43e4aeb8a0a3b7c6da4ac3838a2b0a567c03b19fd2b0e0e380249553134c1a94aa38d52298e2928349038e140a058c3d706820094058836094b33ba452c49d18a4a07aa4a2ceeb128926ae4d589b1138a0df44e849ab93560e041bf89ac94b32824524837d14d129560e68ab6945b027404f850292330f341df48b3837e06f448c489b80d60402350c22119bd0eb618884c08103086c1d688b3083212ac244848d06222e3c1d684190956123402e821b00ea0f6414186ab05a6068409e81b9010200940698100875b10642558489091a0c4402e82cd075a13d4350889b083212ac246848906222e3a44dc419095612342448311059a0eb427a805d05060b4c76a8bed09811a86166821b01ae0f345678cfd17da360230ec4ab0a760f4c37743ad80ba086c106820701ae022400b82db1d72090c35542cd843601ac0d8819e81ef11ac03983d30d420dec07b8567081a0c9c5778102841332cc1d8410388da282207bc6a106f6226c081886d042a070c70e807307a614fc5d185251a2631ac07b410388d6226c350807304121874292837b0ac6040a104c2cd0d42226c36d852506f6070c03983ad14aa27844368a050a0e150c2ea863b0bfe0cec0e18073042a06ac2368a6304110eb61bd85630a550b365168a48841308cc10f8209075a101a0a5ccfb15520b340a5489b88d61b6c52c88ab1162141c44d4a5980e6158c350837b0c5d293e290845081ef03dc1918a4e8d4316dc3504a5788da2382350c46b0d412266291845090e314d452346a18d42295c039889910e2070c52c8e8914b5298e1938a089137150c2de889a94b33b44438889511e23abc4a24a5780e60e4c2b184f50a5522661ef8b128d4328b4438889914921a847448a5694ab226452d4a4f880e10341f1854f0a9a32fc67d4a4587a6158c1c9840c945b01cc453c5630a3a0e4c29546a18d4222aa194c3271ab10c8e194832301111c1e19e8a2281331c1c6694073914e026452f8099114e29c42db8073114e02645228a2d0a0a24244528a15026a2162522c499114928b61bf8a40944706f45118ec6944f381c1194a2386f6) (ReplayFast.packedGroup 6 0x3ec3a9428f8aae021425f8c748477016c5ac87eb164503ee220828e8093351c38f4011802203ec024823b00fe002430680568477155c02c854f0aa6067c35b86910e5608840d5852c80931b1c02d820b0cf615742a9804881f7009c36a404980fe002400d8057075205046f54011804e0044368402780b219ac07d84af042e067a008c67d0d66143c11880110d86088433b40118022021403f8027157e016c107867b03ee140427a8049047519de1188011010a01fc01386670e4207dc155466780fe004404280270aae12fc229452d82de32720a2c1450a5a219a2b5c4f50ad5165e02d820f164a3a42296c085002201fc013852d0d461202296c51b090105160a28867091f147c03f80090d2a015a0a2c145090319dc392428f810a130400d815900ba2d3c02d8b1b051e2d4c21e871d091e13fc1f7811116950a3e5a2848116a5051602d8145051e13d429183ee851f0a3c333852d18a6113a296c6a3028a006c2cb852c8d470214627452d8eaa021402e8d890a9e14b4433428f9906017400e800900b60d141474667810a007400483e7030a1484343866707220a32333c7170cce214a343c33d07120dd2333c46d0dba0c9c160428f98960a3a0fdc35d051905160a28866830b021445383e6828b051428d8085030a313a0a2c51b00fe0164004801b00b607c474781f30a5a153c2a9869b0372067c0a2866716ae002400d814700b61c6c36386810d4604e458c81fb167119ae02d866a8cf7016c109820a8cd70844105466780b20664333846f0e2a1a1c0b786c08ccf19ec333816f0cd5219e718871690bb2bd459c818716a9214e00e8009051d1fae0fd8b6a8eab016c0f183ee8cef116423286768ea72dc421f8b4c8e7714d424b85f28e1300841a580db18951b4e1098ee08d5f106401081cb1bf22b34106831101b20b6a2abc05d15990236109819d00f3068404680788a9b14d42498eaa898f155c2a684c68caf0a641ba46498f7604e43a645f5806a015a2efc1390e95176e17f8c1a8bb30f8c38445d789421aba2e3c50f0a1a00b2100c1bf02de08022d1cdf3189516660068c288b2f079c0aa4595807e376a2c1c5370c4115fe25784368afb36d40124001992a325c645800117650056011801b002a003410a8ee087fb0cf46cc407b8ab6157c0cf402f805e01ea1fdc33d1ba10ace01f8ba2855f12ac105820709fe02840db848c855732ac2208c8c849314640a68e60848f33241108d36847708ec0b48161190d08ee63c816518dd06be2b1839d0a55058e0b18c93087a32620b1c441087e32f20a7c4bf1afa130208fcb8317b203a45f0402d809e00b442b845910b902d642b87eb02761f4a031c135026e241a027c47708d61184429404b809622dc09a8872809704e409b8866809300cc6f3402d88de11945354027830a0222002cba31d9e017c0288049009e00141718a891aa22a1a002c3cf009214442b385610dde3b3c0028ba304620fa408f85970b2a160c0d780b5004e01441ae840d08120c242be86ff1be600b4027835b0b3208ec12482b300c6171c15781f5048e012c1558163029d018e12481f507fa091c031423b8476032a159c439049201940fa82af048e012c6bc82ab96b60aac5ac404b80962d12157c2b319160abc5a3424782fe079639884770ea501960ad815703ca34f2031cc2f021e3002027c3cf06ba14445528247019500b6016806505ca36440168063154e0fec0c0813300be2ebc1568c9e8093014401380b5035e00142b383cf17460d74206840906123b3c28885470aba0bf4027857f06ba01222bfc03f086a35da024c05f033201243aa4387803a0a2a024c05f00922eba028cba306ba0d6c6df404985560ad43698b5e804f06bc2b383cf17460d74206840906120d6c02f8511008e095c6858ce907be009c61d83870709009e288857f009206bc12b8567079e2e8c1ae840d08120c24685835b19d200fc002823107d2047c2ca8583004e0194172828b082e140c0dd8a2d00c60f7c02380b5014e3b3c02f80cb00a20ad42eb85a30049175e6818bae8b47129432b86490a6e34a22bfc0050afe30ec332457f879e159c5d1835d081210340d7823107d2001408f85950b060d6c7678511015e042412b8047007e00941848d0b14fa340c58380cb00a20fea1c3c03f01360bdc67640b5800a06bc5d1835d1d9e0e1c06580b503ea1e5a1c3c0b508ee1cea0d7c1af04620fa4002811f0b2e177c2be85db0ace0f3c5d1835d081a3b3c1a782a304f20adc02680b50cba0e1c3a284770f710e1e2358459070e2dbc7738b72835f0f3c2b38ba306ba10240d7840c8af3340c5fb42b38af2009c159457996ba044458e404b804e05b402543fd98f6044461843fb805a2a9c5878062870b086408042cb861e2e3a002c00517450a561d580dc800b3b3c07280e9000a159c1e7835d08120a5404d83fc852b04245fa82b51609091620b8ce88247042c5f84051848a013e2b082fd1b2100165d1835d01d23b3c1f4834f021200145828bf5009a0e142bf40058ace29fc0278ba3079e0d7420482311d9e00fc0848e3d05fa039402f805b013603740db83ab000a334477184af1aee0662002c2fd00be0054022804707f609e45fb8199096611f4028804d0af22b140028c11181a048c602405196122c345858b0702ca168a002c0270bae))) (q (q (ReplayFast.packedGroup 6 0xcbe66d870c86571b3c0f54099858a026424141fd8a3a07f2154c49d05510b962848dcc85470cf46ed803f0516082612b837483bb34c40ee41e78aca308a0edc4a916fd05de0d687d4829f0d146ea412584ea257208bc9c5012f07cc0ed406980d2155404b8aa71552016c18b8117024a0c8c263411780d215545538aa9062e045c092c32f1b11045e272855509d60c5c55a8d8880d3025c5528aa7155201a410c810519b2029c06683db022e08bc06b82051aba159c6c08a870a42368c281828f06720d8c206832b1abe129c0928a4104122942092caef024311b42358a08822f2a9c55480690432041404d822719da025c5528cd900b614946c08da30de6079c41680b31771025e6c08317008e0114290814e80d32a9c1158aa901ae35740348d81008e363c08b40699b022a9c554805b045a08ac29f80d3042a041403481c30aaa22442aa80b3004a100c651815306d62512034c439154a2a9c554822b01ae35741168317042a0414069853f03f2070c0ec805b01ca357c23e841f0dea123455e82e505a60c8c01f8bbd0242054c67f80bb012e06d40bd8081051a0a8c03484e702ee16942ce8125173a04245c344e7973e04245c4406989ce01a42c08ac502ee2cac0848b0a957b149465f8ab5957a35b2554c101070a34fa553c3cd07a63572552ccfd00b6364c1c28c3b079a3572547c50f05062ee2546caa90a512a1e2b386fe849b07bc1264a85844226ca53fc101006e03fa535c3e3080e0c1c1bb4a138d5e020470849dd9be6390a4d0cdd31a75263e04d80dc920f00dc71d45dd87321772300c48d03420c445c8457b8c0215ea47bc5391d5522de2558213034114b62858ce282d714b45a9816b18e5228621b82b90ded21fe10d80fe90e711bc423442188420a74227486783c2054c2e682e310fe1aca42ec477108d214e1c883768fd714ec6af8ab48da301143684787871e376a3aac0a917e60d623a9c4a5151d1cae25a86d68e430544760471d9a0a3b2238dc4ab09191c5e1378025084e1c5616a8d968e1712a425880728df714dc375c5090df516162a88c768af716142bd46dd89761304188848c859f0b3c2548dac8dab0be471246d1824e1aca367cd3d02ad1b065bc810916f51136224844d0a051ace55b8e0e85c32ca470282e08cf314d433c46a3826a242234dc9dd134208844aa436992a62764110899e86cb0da41b285028d2f0dac1b68d3c8d2b0dfc468837f01521e1a348c9c50f1602a446a46898a7234a233dcac303d119e629b8539131d19de2878aaa8ccf39b4424465d807e02e20b0c65d02ce058459e465d98de05ac5a446478c8e2bdc0b28af28c8f059c0b68bb087730ee46a6453198662cb2296c16102ce2d0a0c1c3e703060222050c0a101b5009e29880270a5a14c40138b3a8c8b251c4c58221138d165e3ed87cb102915ae28e838d0a5514c60b4816b02c22d1a296c165166d12f629c8976891f080c1154091812217d21dbc2f5076e0b2a240c0a91c8e34a21d7c49714250c1608e8d3a851f0cf46ff40018c8a0002127c21700b607bc70c824e848f124c0d9c0a91a5105c60d58246823f05c408f411b8a0a3b0a000c00102350616162849711420eba0c1c53d010a017402d8ac08003000400e80190012006c0c18bab072e18342a88553030a06cc15c80c4830b09e42404183810a146c0c1805d0036016c1cd852b0a6206142a2855103e609440aa8cf908a108ee02c854f0aa606820d9c0590032002402d81010171061628d808500ba14ac2a78d888307229c08d417f89561a6a0a2c4b119c1046e34b800105361b7423c867c81f7126c24987170aae1c9a03dc49f1c2d012603082f08003000403f872f009201ec07d81198372393a07dc681009201fc0d9816b02da002400d805b028230c40878c0280f701ec28f855311ed01ee03d81850a3a017402d80fb078a15441cd852a81f70d140c2407b8092016c1168118809307c40c181f100b619ac18283ee804f059c0b6816b18d9004629c811d1d850006024811b0022051434b852f091e07c40428557097a006c0ab805900320024000817f00f60f641ea81410172009c07d868882ff12b411d40018036055c042807f0666000433c86cf0e161bac0d6831f16c10006000817f16a508ee13b8e488303070c70e4001830201740b1805900b610fc21e8001187106060c0843f087a32020c0cca9088232120bfc44116e1046e024811b002105f60e1820c823701fc0dc81f10d2d012600881450b62155c04284be802305143338011009238b207dc05900b6046c0be844116b22d0407d8b0082fb016402d8b45166e2bfc07dc18115da191a024c0110092016c0be81830cf6083411f80fb09ea2f54390417d9cb20042024c07f0012015c0dc865d0d2d0046008804900fe002402b822d0cba1cba08dcaf908822bca024c0490022016c11683ef01f613d408d87208093004400d815500b615ac1f7402780b221740138af102fa2bda013c17f03022cea008c14500b6009c008828f0d661b4411d80490d860884590810f1621012602d820b0b2e1574024423b828a155c39385350da21acc00d805b0e420564296823b0d86083c105867b0d3e13fc2ae868d086e12640998e70847708ec1108441169514b6546844115090a3e0a28011051e1c9407dc1450aae0214261801b02b2) (ReplayFast.packedGroup 6 0x33f424543f184ee1c241fa42618f86299c7368a46801f188c1f283df0426086c11b852505f20d142af8e150aa6003c4c2809706ea0984721825f07e213fc3b282370a4a0d140078375042e084c10d82f90c4609841ed83df0aa6025c24e8ebf14b223b437686068ecb0b7454783f487e30a442a98097068a15642a586f31a2e107c1fa42618a4a15642a580a101b61bcc130800b0542105c6c142d18a4a387c1ba400f87e2003c31183df05f20d141cd821b05a20fd2384c345083e3afc05086f287e30fc4311821b06f60f7c1ed82f9093a085c1cd8607942e1e7450789bd11d6297475a43f185f2188c1ef800f093a0d1410d860507e20b4610d855f04260b4416a870900160a32302c6ed11d90fc600b849507e1005e51e8908801f188c2af821304360dec1ef83db046e0be424e83451c2a085c2ac854b0aba0e6c00780170c0e181420b8ded151d1816302862b8e9a11ec3cc46058c0a189e4e38e6711ad18163158eb50c0a189c2948515140611ec42f462b920a399c51c4607842e084c10d82f90c460f7c1ed89110f8a181c4d385af01522922303c5bb0c0e29a475a89e0802f28a43158764801f0d1410d82130abe008c00b8021001e2ef4384462b87be0f6c3c184171d3214a4315860714323ad43cf4783868a298c36c87088ddb28643cf8e6d1421188e31186ed046d1d964da88cd1cce1e0a376c3450abe0efc6ef825f008e38542a5855d0dda345c38f813f15851bb62af86ec8c4708dc10d855f05f21274311444d8ab2152c22681ec8c470d141df8e7f07360dec31182d5093628743cd8a0b1cce239a311c39507eb126c24987b6868711ac42c4237846e0dec17c821b0426085c31187650f620d0c11087750c8a02a4374839b12b10d0e11b839507ea1d9410d82f9068622e651c811d0f4d0d0e1fa87b10eca084c10d82f9046e188c1bd839b068602a408e86e914d10d0e0df87c50eea15d41a1810f15510fd6109821b05f208dc31187b1037e1d941bd83450abe08d42e785d30b6a168430381d30dbe033467283c107b60fd451c881f81521ed23d8c8bb0eca084c10d82f9046e188c1bd82210f6215bc3b1811d072a24123d8c237073624423b2c2170eca235a3d6c9f30b391d9610b82370736278410b82370426086c17c862306f610043b38e671251100628b84830801188e464837b0736262c31180a90f01188e37489a686e31e044c58e6d134d08de17c849d0436084c10b87ad046e188c3d885530abe0dc43b2849311711d962ae89508c4715744ae849312a2259a11bc7ad042e127411b855d137e124c4a889de846f084c10d849d05f2157c3b282370aba1eb411086230f620f7c24989511171188e6e180cd0c46172667c8e82846f12744768213043612743b2881f068a08dc1ed8dd50b9108de1108345046e3b7c0668ebf0b93124c48742378b92168430385cf0ec6047411b83f6903f157c2a9881f06e2241240fc3450abe154c47283df103d1d9645d82170426086c24e82f9123e154c4bf8913122e1d9408e8e6d1242183448a837d06422af43f7497f842e084c10d849d05f2247c4a3892d0eea02a408e8c1f035a20024a8c41905aa123248fc9410abe154c4a8837185a22b541ef8405064e0dc23d6c2f9093a086c10982170f5922e64878a670f8626944ab8a47037a0474054822111711ec6508879f11da25fc4a080a9037a08840e985b30b6a18c42e78e8b046a033408e8ce514311eb624d8493143e27641a28a410f76267c484895314e202a475f891b019a16cc3188e8a85f3157c10d8213161a2c4417c83dd13ba0b5424d849314e10be62a9854b0ab2157c109821b162209d416882f90b470d143c38b0b07fa2774211829087e311c450342f9842e07dc588855f042e084c10d8b0d0aa6168c16a822904ea0e3c3c388c505e6029c17c8df307e20da424a890f140e299c53c8ebb070638fc200891e87e332bc6568bbf1886316c1f880e90f5a12543d845a3868a168c3c34b11961a2c3e24e849b143d2c362af855304e63564585c3451c2a0e3c3c388c50bba2c260148c6a86e30d141b84a6f89ea0dd252ecd2f06b128f65208e730f7526160148c548f6f1edc4878a5d14de39b451e48c587be10223bec8c5130a26543be8e6d13392ad60878ede8e13036c1e245dd815e02dc01241db83b62ad224cc5210bb90a3e288828e85a30b4438442af84260aba0c7c499031d2c1e10c8c1681ef10ac07b4b058ace37da210c521084129ee6a88a7a87fb0e3c1fe482d8a4220b2580c3c91b8d2bfe29d84ef09ee12ec22a8315097d176e04785da95f314446624af7842a341a57ac217034128562858a148d5b12843564af38a0a36ea26bc49f09ad2bc62848e2a8de714f4379432987a20ca2211c1c508452bb619e85b71cde0372562c03d1a71090e01d825905f20a2a11ec23d04861582560c38d05452ad655a8072957b06b40af4ab589622dfa554c6250b423b7a553c41d086d093610c824c889f105c6af844e954b159c1e982191bf522461e9840c88af029c22b470d8962370211bc4cb046d1b3e24f86208b4b143c686435981520d622cec0a901dd16062068ce70189155652d80cf0f89139e53b84b714f113961858334898f14841ba4483938e02a43c6443980c2335c0c941fb807e07ea1b1c33f07120f7c56a825906e1)) (q (ReplayFast.packedGroup 6 0x238c19488ec8d9316cc2fb83b10d8f0cec321ca4908ee20fa31ac5390f8a1d8c2c081bf1a520ca424e879e8b031e9c1c08798848b154c085837b0abe1022055c553012e084c363810b06f6003c10d8213042e157c2ac854b0aa631f420680ab0c6a202c463850b0b02029c122899d0272075c2de86428b03042c1bd855f0aa6160231ac10b06f6157c2a985810abe084c085854b0ab2086c1bd8553081a085c05582450c69162623585888c6b2034239899e848b18d4292865d0692298c12283748c6b0acc05785a39b921a1a055c37b015513c624d849d12f511ee06380cb006202e2238c1bb037a06fc238412589e2189c2d18213042e152c23d8125037606f4238c6f51225049610b8213001e168c453817b08f633d45d180a70c4e31f4694863512c611c4250812512b511ee10b88a708f62782343c6f50c462b0a23dc5a31746029c10b8213001e189c0df8c7d1a5218d423d82750d0e11cc25088108d0f12744db447b8d0e11cc23d89ae8d0f203c40a46358002085c2d18ba304f2356413986c90bb913c631a85a302160dec27885530abe1a1c348cce908191a2615086f68c6b168c31382170426003c4538ba302f6107c20b8c7d014e18d44b189d5037e124c69446358a16029c24d85430b7a11ac5b14627842e235a311c25707f9168e08585a306f6157c2a984088c3f033c05487ac8c1f356435446038aa6157c202c405056e0dda2d1c3db0216003c10d8213042e154c2d18603012e1e344b589cf138e2784067838113660c9c4df849d0df5180e007821307b6086c10b86028c0f033c19d80d08c0724b43c6896b11ae273c4e384830676033c1d88ba50bf5168e085837b0abe154c20640d181a23b7a289c9131d0a22f208bc4770e7100a608b88d5139a1a4401440ab8a4a01140238375045602aa226c4770e990dc646487810152262a168c8bb0eea02a44a3412b939e235c4e384830051042e109800f043635341ca810b020e04aa15dc6070f1904ae1ca810f17fd042e616810917e9036e19e8cea80532fcc734400f801e0e542a9855f118a003e10b82130436003c17c80db0a4a042c09585130052241416889988053036c29282170426086c290855f068a003c17c810b02560aec34d80290f0e277405780b7177a116c6ac836885a314e40df82d111ed0aee282822906e21d8c15d88d686e311344b5837112591136282822905761e043ba83718a72288a15dc11d15963932095c7c514d224444f089a712b20474285844c8237029c3c3410b842e084c10d800f05f2036c28985210a4a042c48287b5133228e445985390365042e30f8ba9021614e41b888c88217042c3c688d71b96271a085c10b0ec639e43d3410b823a2bac563837f0c89036e17c82170426086c00783450abe036c1e083db0216187c5d4811b120a1d8c46b88c911e6047429c88ae8237046c3da8999057628e208dc3710a72046c6e589c7131600443348169107d046e3c087a70a720dfc6b78e788217085c109821b001e0be42af80db1c860d141e0812b0ab2152c1c78787015e02dc4c280a7177a042c681811b11ae361c4b5411b8436084c08d87631b0e1e0208dc5050426046c48288c911760474226c53904422b1a08dc2130236266445986888237085c08e8eb301ea017c0cc81a5023607dc564412b87b61f14534891113c2269c08e850b037e14e409582d186f6183c6f2410b9bca0d142af803f04b238542ac8bb90a96154c58585a3084e09d416840f19a7a18d206dc21b042637cc17c80db11922664311837081b71b9c2828213043637cc0668217001e14e4319863101b61e3446b86df01e20dec1c7862681e31e34282863b0b2237944e3810b0b39036e00786e70a0a084c10d85390be6180c06d8df307b603c448287631d6a0dec1bf8de511e503c637380cd001e11341bd838f0a7219a40998505037e18842f585f30c4a086c0788a8d0f4d113629c800f0426086c3738669026614143198631019a1b7c10f81bf014237cc1a283751bca03c43da86070f4e0dfc2268e9a81e3141431d8591043606cc45c80f102361c2602f81a503311b9e10d821301b637cc1ed80cd05f2085c00787c514d224444f089a7023a142c29c812b0c760dec2c88de50b3a2922311c38f1bc9036e1a283730732036a30fc7c51222269c52482bb8a720aea081c10314e5036e2af82130dce036c1a28379042e187c115844c8c3f086c10980a08803088476f40db868a157c1df821b04260de41b982f90ab2152c05080db0a06188c6ea84010c3e1b9c20b890908d6295a311ce1f083e0e64148461f853609dc68f4401868a084c6ea8ca108020dcc17c800f071e0dec4498a488803142c2ac854b068a084c10d80a10a06157c1b9837b019a0be410b800f08020e643738417133e2834054846b0efd10061a7850b037e06cc20086071aea1b7a303c2210ee910063c584010ecd181628e834507be0e4c1b943f587ea02a426d8af103a50fd628583f18c7617bc24042f98aa63a0215dc0a91ae108de284850b0fc1003e2a98237012e188c1ef821b05f2127400786051451003e2ac821304360be411b862307be003c1f8855f068a152c1fa82bb05e6390a15dc5251be602841cc80c505760dd21fac21304360be431183df001e0d142af8e150aba09dc1fa8ebf05aa036c30f801300de) (ReplayFast.packedGroup 6 0x11c070c0e104721ca42e784d5186d03862648bc2808f00042af837b1bb6084c1c180af000e2c2401f811d00260044282854b008e069461a82390b9e16d40e981d709b606ec2f98af9085a038413a827904d625ec48d899b024a1cec234880881c300fc070404786f60e0c0038b09023a004c00880471a5a173c2c585b501ea075c02f81330331038648a85a312e1011e10f833d0abe376c00782130026004410b85590a96037c02380f500be03bc2908c7d12ee09e407083691446116c48e40ef815e084c2ac854b14aa2b140cc40e1842605e2023c58d1d6634846f181d7122a09e4216891a8027084c4648013000e003c10d80110426157c2ae804701e223d4477833b019e14e428283570bce17c42f785f70b2618ec6d883b101de03cc16182e907b6017c472830304c20dc4070810917950dc61a48ceb07323b6a130c0cf0cba0d2404d8ceb017e04245f740f18026001c007804711ea033c34c821711a21c442af85590a960cf43c380af071e02dc07882610b82173c1b88687116a07046b587e486e31a643888dc9080623fc22d890084c316842e28edf03fe22d42708c211cfd03c634c8711043e088406f88b4808f003c47e82170022004c023811d0c4d037e05b833d0a4a0ff4343825709fe03c42ee40478a72141469d89a10b1a164c2c885eb0c16174c06f88d7046a08e4110804711e60fec45d40df86fe39a2009c21b0ec5004600080111dba029c009804301bd076650d8904802700443f68013002211cc234890905a2242a009c011002622ea092cac3004a109c37a411b8abe046a068c009070d0046053855f0f0e004410d82170905004606880a70a0a001c007855f024a23a40ec80a900220dc4130810b019e28ac239883284c3076405381250abe23a4054801104c2126c41b4261801e029c06881250abe23a40ec80a90022098424d8a2a84c3001c10d855d04c204e400b42618732098419c849908e611a451d42619a8216cc2fb80cf17ca0ec41da83db058611fc67c848d04c10dc65188473106900460ec80a9000e157c053812511d2004c00884cb1285004609280d10a72003c2af80a711d20dc433481d90a0a02a4008810b019e05a4419437183b202a4003855f014e049447480d100260dc40998d410b6a173c20284cb044634b2265c0070e221bc441a82d108d228ca202c0a912861fd41fbc11d19490dc62ae871f03b202a405381250abe23a40a88493107611a452141d9814e001c10d855f03b20dec6ed87b506fe1e9a0ecc21b024a004c33186650eea076429485150f7e0b4475287ba85a315642a58d59082e2a8a0ecc0d1024a029c31285b51a8204cc10d855d073203144508648824b086c09280a90c5504962af80a70f0e086c3d380d1024a0474007821b0abe029c3c384750c3d0496003821b103e001c2af80a70f0e28e2085c539002219a42a181a50266164c0cc805f1b650346053855f0f0e084c46482130436034405484770e6d034610984771009004e2af80a70f0e004c109821b06e1011e1ed84cb07ed01160538777117a02a43c3895e8027085c10d80070026011434a800f0a2e14a431285e9008e02a431b88ce808f086c10b86370f09011600782170436004c053855f008a1e1c09540458abe085c1bd8ddb08ee204a009c1c10442004c2b781090ae9004e10b852706f6076405381f7018d001e007821b021604944538007008a011c2a9855f06f6029c5d182d10a2e08840e080130f5616043d3833b0b3e03441ed84048027029c5d185550442070400980a90b82173c6b5883e8aab08841bd855f0aa61d8c47e88f30c0e0f6c20444f186220b6a168c0a71746244452480a90f89011e0038125008a08840e088a7001e086c023891103a616cc31885551dbd011e0038125008a003c1098c7d0436141405582210ec623f40678edf0b9616842a185cf008d0aae55a81de815708840e0863f03a616cc3188ab4808b001c007821318fa229c02289a7015623240de8d2902f211d44bb417984f209d427840ab800e084c022800f015502e61f184088157264c464898b1bc60cec71940458426086c0538ba306e1001e0558213042e086c007810b000e01144914047899208ca022c5530abe0dec2ae8539129a1dd445d86b7008a033c0df85af1a5216cc2dd85f70c6216440ff8db701e610241ed83b107660cec161847f05d219144ab894105662e8c057848d04de3762022c0a717460b42009c1c10b6a16840e98edf014e033c5d18634800f02ac092810b06f6003c10d821302f20f6c0038afd0d8a1ad437c86630e0a08843034007800e085c10980ab0452011c022812500261b1435a872304420aaa009c217015607da003c10b06f6010c00980070156086c10b8553184e02e40648ded0c1a07da30fc9ed0f32238c30f89f08d2301640cc40ab82160dec2af855301560ff434880ab07fa042c1bd8257174602bc2928c6b05660cf42ac854b0846000401246c999ce032a301c1ad0e9511361158da88157154c04b821b0156091622687c4815702ac00782450c6a033c2a980970a72042c1bd86c9122223cc1c088e30c060f6c375849d093623b413b89088d9309142a980970152190a31aca2f015223f2122c00f0436154c04b80ab021609141ed86350d92217452d46c98a72033c36485af122223cc1c086eb093a))))) (q (q (q (ReplayFast.packedGroup 6 0x3843d4827717363a22070c00f05f2086c00880450f520cec00387b301c217bc24d849d0f721e7413b8b9b06a503862dd80df05f2084c10d8011008a1dfc0df849b09261ee43e081d102660542022c0070022003c17c802901be011c1098045132e157c2a580e1146e03d4053817881eb293406781bf0a721c3c130810b129d038652680cf0152348c2dd859103310116008800f05f200a406f8213023a011407a80e1194e211207ac11b019e00a408e801105f2084c4058ca701be00a402280a9023a075c0998d630be217542c982390e1203d208dc0df008a02a4014811d0022003c17c82130b3a163469085eb1ac603866918990808b046c022821305f200444d340458a96157c003804705f200a408e8011001e037c29c81bf01c2294c38188450216252c28c814d04420112085c0130f0e09e405382e91a51038606f8029019e0474003801105f2142c023855f0a96038408589590e5e004c3c3827905d1046e00882f9149101160ee8234805300a40078217139d00a610b8011008a011c4ed802908b2275a014c2170022011c0148045138a276c13c84631361011601482170aa615ac4e340298aa600a41bd862f0022085c4f04029842e086c007817b042600441a7855f0aa6011404b802919e90116022834f025501163bb80450a26399473440df842e235c2a982130436046c2b58007001e085c0ff855301be025c3eb87e50fc61f6408e80cf01c1037e2a98097035a092406f85cf047208cc08e82211169037e2d080df11ea22d4067840081bf0474306815f01be0df4479415f91b6033c0af42499186230408e860d117e0df406f41ff8426086c3ac80470ebe046c2a98733035a025c3ab82211b2a09220afc75b023a22fc46580e11159046e0088910808f004417c8911042e004417c89e100220be410989a70022003c17c8a5b008e003c003801105f2046c0ff815f13e60c120afc7110e1e2934067826102be253a130cde31a5610020ffc11b000e004400782f9008e084c0ff89971322262408e82610b9e08e40d6880a84c30cec2f4835683ff16bc2dd85910332033c52d419996d229a208dc01105f2011c054811b149105e63c38a3681c3088469a8400808f003c10d804700220be43d440478aa6084c10d8011008e038429b81790c1a1dfc330865f05a21ee424d85df0cd105e610d801102f21e5c23c874a82f3154c04b804682bf157c2ac854b02f1038604b876081bf06b4190815e808f154c10d8011008e3a043b040478aa6085c109821b0022011c2ae82f90efe1dcc110850b0a6e180c6718cdf093604cc38f87b8808f3a043c5401387fa03bc1fd401188ea004c02381bf0a720044003800f0436157c2ac854b01c2037c055819903fe098413c88e904ea34a41b882e90cb6128432843718ed612843b842e987162c2413a826b04f602bc092868e84c30cf4326864f04c21da20ffc5af0b7616440df8539060a34a44f88279093629420ccc0130022011c06f85af0b761644070800f03fe0c140cc41ff8022004c07080df04362d4402381bf0a7234a405586550ca61e3c3b6849b0f420b443d184690e7d06665a88a2e81bf03840098047037e14e40088217033234a45a881ff01be126c4e141ff893626ba06fc0130022011c2d785b30c62001c0078217043606fc29c8d290abe15642a5838b04f623a413a8b0905d20dc41c1878913961b3406781ff043e037a1c1c4a1092a116c36589bb1372107c34342e98b5e16ec2c885b30bee06fc29c8d290436085c28b8e3f09361e244e589b7019e34ec07983ed05d20eca1b8c92b0942249a130c3fd07f603c412b8423054102761cc80c708f6007c1a4809d093224e20ccc21701c2004c02381bf0a720044694819904f209fc24e89a883332d444e340e18026011c0088007001e085c0708199135a272413c8e351381066607080070e22004c0238011001e06641b880cf13de1bf4055826086e3004c008804701c2001c388821b0f221964055876f05a21ebc23487428333001c10d837103321ed21b8c0130022011c2d785b30c62100407080070e22003c4f786fd04c325241688ef48333004c00880470b5e16cc0df85bb0b2217dc0708539000e34a407989f704f206641748db1147106660098007043609e413b86ec81c3001c52f849b0026011c0088d86808f03841098007008e066423a896e833309e4235899481c3004c1098007008e003c4c6853704361dec00889830dd225b4070849b093a265413b897881c314141f84047801e084c10d80130022011c0cc80e106fe26043bc8537023a098448b81bd186a132469442618332084c0238011002603841bf8261130e11a440242618426011c00880130436001c0cc80e106fe1af435f896d0a4e0b4440284730ef9038610d82130dd21de408e80e08333011c10980130022085c5a8895e81df095c1504047801e084c0098011042e157c2ac854b008e258429b80ef03322dd44894199801e084c00880130a9615642af8217008e258429b80ef17861aec35c819912ca145471f84710f0e02bc05b80f11b92109c4b1849512cd06662a585590abe085c10980470d761ae40bcc33d084603c63c383fd04ae1772077c6bb0d720cf41bd83831bb6256c13a827904d625744b185dd0942116c51189650846244a023c21304361e040098011023a) (q (ReplayFast.packedGroup 6 0x83a03ec9e7033a14dc4f8833f0792036429a8a07050a028437084bd1c6e0efc4fe824905b21e640e482030256221403e89b300c206ac0da8a948407010c14286d281b314dc4f8819d067e14d450386e1097a080c75f80d900860a0438b42038a6e27c40ce84bd13ce080c4fb832d063e0b1c157889d02420e3475142af93ce028429a8a07055e12f2090c12113fd0b1e4ff853713e206741e4833f077e3a8c1c68120840714dc4f883df0a6e27c40ce83c9067e0efc1cf8ea2833b14d4503853713e2067420c871504050abe1578799110a01843528a9a8407067429a8a070832129c36c8acc833b27fc1438535140e14dc4f88715083e116450140a1808614d4503853713e21b8425e8533014214341018337067e09040ce8419071a379401f82731daa2e5a0cec53713e20cdc1e4833f033a27dc0508535140e1b8425e89e7063e0e347518de5113a0f14053803f0f32033406c83b10b1e0b1a19bc535140e0d4c20c80a10a6e27c425e834515de0cda1a9c2030a6a281c29b89f1050e090625482d50e2a122c20f8d808407028429a8a070a6e27c425e8533029e090419f83c909e62c04101838d1d46129c20c8bfb066f3a4c1164241833a14dc4f88535140e053c4fb80a1050e09041bd83450a3a0dca120c535140e10644f689e7063e14dc4f884d90a8209041e6879906a617b42f1861905e20b0c03082c78e362212120c535140e1064253853713e21b646ee83be833b14dc4f883df0a6e27c41e380a10ac606741ce8408833b14dc4f880a1097a06741018ce4833b14dc4f885630a6a281c1e3850d0a6637141c384a7050d02860218535140e14dc4f886e1097a28240ce837b0142296419f8de5007e057c090846113fe280c1398521054d0286050853707be27c2050c043033a0dec29a8a070a6e27c437084bd0a66090452c8511067e0f244fe84f3160237946ea8e3701420b5c751803f1d2e130436b42418a6e27c41e3819d06f60d1473f84090ace08b20ceca09043e14d4503853713e212f42998541077227dc47183eb058e27b428883c9066e1e6409089ff094e0fb44d982270dfe08f449d82411a662b240998bc301da09fc0ce86a5152d0fb62a08d2d0baa2bca19bc53713e227dc1ed82c713da0cfc29a8a07097a134406b8ebf066e279a1f5c3b913ee14d4503853713e20fac4f6833f1baa279c196831f071e2ba21f5c8e3141214dc4f884bd0dd202a458987988773282429b89f10a82238c16389ed067e36f433942c78a6e27c425e86e9014e02a461e87988493010c12482c700490ece28183b1808611121c3c3cb1a910e0e2558560860b054c44c404380862bbc182867e86e312842c1435b8a0229ba1a6c49718e10c1623b872c85b70eac16d404380860c140f9872d069a1c8c234867e869b0c142918bed0e3211bc33f43059bda0c1462085630c190c160fb80439bda0e6402180ca85f3083410581c304590aee27f84f509f614045c2845483a72bc40e984db09c232c2153c50f0a7e3adc63341278a2228b41ad8ac481d71074093843681cf039c07580e917bd039e36080e7174d040e2c48102846b0a3414484ad0e3d028e0218033024e19dc11a805702aa01fc66585230146112412b8ac310ce0ba46a2867a8147332c0938155014607cc1cd8cf68147010c01981270cee08d40aa805700fe332c15d84470106352c0a383050a460be409980a3054e367c0e1834d06e21f74470437186e225d44f28539093a19a21b8c1bb03a216ec2de85ef0c5a2a321a6c9eb08ee2072153c0430066049c33b823502aa015c03f8ccb0576111c0418d4b028e09c42be40a3854e010c01981270cee08d40aa805700fe332c15d84470106352c0a383050a46050417c8aaf0176078406086b30a06367c0518c3f023e11e423a874a860b09cc5f342a7846a00cc02b8093054e31840848c14854f0c141538c5c860b0a9c0848c1285f308d40198057024e055403f867700860dec17642bb8066332c09382bb02a90bb629283750dee13e428082e98c8215f20dbc021036d09261a6824885a312641a38d1c84930d2c0124235824e055c019812700860afc000824905720aec11a86a9088e19dc53184f9098d0aee09385b1028d092615c82bf024e010c12442618fa606ac40c4249999a131a04fc09f1a2e051a11ac0331555061620a84b7030907fe38d83111bf1048e01c8146822b14e44d3410f8956109c2444107820e043c08481151849041e091810702222fe2091c12317d5077e1098cc683bb142c054844283330d3405240a1840a02820bcc2bb0f01057e21284270bb905362888d8c82570844103411b8d1233e207ac85101ea297a085c2ed0fda03d609b8d5a81c30d141b940df8fee1ffc1bf87f4808f156c2a7840c808b0eec6f983b906c100a60148a1d094a228a014c4a30942223a008c49d0c65003e2138130800f086c109855f0a96001c008804701be00a417c80450efe19843de8539037e003c3d28787014e16bc2d985bf0c62042c3b985190442100408781de801f0be410d8011008a011c3de800f0f72117c3a5400f81c20be4109821b002201143bf853901be1a4c17c821304360044022877f0a72001c00780df0a161ecc070863b0bca1ea419d80f50f3a3a2408d81510f81046e66e82c507d503d617c80110436001c02287b3001e) (ReplayFast.packedGroup 6 0x150c31085bd0b9617ac59a80a701fe03341b2820110f90d964488acf1acd080629389e900e608041244355868e0c1400b8edd070214141aa813306ca0de6249849f11050d9603e81dd0a8637a43b44355870201f4282871f092218842f584810b010d1e1a3847511c604cc00b8d3308750d1e182871f092211d403e82aa868302a436043359a661fb218ac2c50ea50c1e53d82e2860b149c08142fb84e602c217ac07b0f8d00f610d85a4807300e401e810482e711dc0b942e988ee1cca0a0c4770281078623081e0819311dc064428986921892029c0ad00a508ce1e985671a3507a625786ee83c3124c24e8a20832b14d453a401788ee005a071c4611071030e20480e30819005e0618017068211d4412417388c21fa20a9c47708c21744425414188c2205a08fc43305d1045e29a8862802f005c23b80c28193118430f884a8187118442f40c188ea166a04fccb30fa9005e00b809f0a46000414d8bcd02a60e1c31a844f1899027e0618017082e15fc09f8d590a1e0004060837b05da0a7414f8025077211c431a80c9013d03060618017082e15fc09f8d590a46143c00080c105da0a7414f8025077211c431a86270193078c25f8a4e8183030c00b80c90182045c53e81091501045e20b857f027e3564287800114c6180c01281e1105903260618017082e15fc09f84af05f6148c287800108be032427c853b09f614f42a481e9022e377c14f8d151aae065414e8303023d045e1b3844e8193005c20b80c30afe000409f84af1ab2143c5318603004a05cc28082570842377c18b8d888187005c08b8435002e045c25680c9010638942fa8edd094e15742ad84910a460a7c2d88bcd07fa113c1888c591bbe0de46d38339068e281451a80c303c6081c71481410c5a04d444b40c9802e045c25385230192096c12b844f1bbd032600b81170a8e105c287800114c6032411a83b907d9032600b8117094e12fc0644141818a04141bd863e8193005c01f8035050a105c28781170a8e148c2d8845101920d9406240c983860784064858906f611dc31f4117802e1c7c02081170282105c29180eb060a0c545e64117802e1c7c20b850f022e00046a1811f80820a241f583e707f5045e00b871f19b6000400b850f082e1c7c0208271077211c429383070ad209fc0998523004a3b740758305179a2bfc25f8365085235fc19c82f51bde158419a80a7043e149c115848f042a296408f81170e9a06b411943358a4e075c2dd85ef14b20d5472b430780021c7c02083b903de181c0a042fb802e149c000830709ca0bec13b847f056e0ccc2d886351c150bee20b857f027e0c1c2878001065a0cd417d8271077238242b4870d045611c2272c017060e139413b8641094e0ccc705829b0b610c1e183830b0b61190627285230e3e0adc13e8a251799139619684ad0e3e105c02082f3028235fc1828e0b09c918fe3f6883f0e9a1d544064637890619ca31ac50f0a761064531462f8732195a316ca1511e518ae15c80a31799027e29181eb01460324545809e8c4f07ac0518a93145a0322312c5251b9d187e3f487471cda20e230cce63033d183e1dc86f48c17149419e85a0825313fc09484368837106c08d460781d62742301c4170a46143c0008a6306ca1b445e644718a4607a423881ec8bd302a417245e7874215d46f245df9bca16fc12c84828bbb0f1c2b045d186fe20e2279c4f3061e16fa2e2c0c7019600c46eb45bf879227722d1c03b0209168628885030a920d822cfcab314f50de628083788b3b001c0d0458f87aa163c1b0826f0905163e14083368b1717d406241238336048c0cf45898166030a2bec2b30515005e2358016824b14ec09240178a4e00b4293801702060d06000829b0eba0f8c044834100aa389a21cc4a5087115d613584828a5312742c140d583de0e9423d4017802e14a2029c0d50331005e00b85270206013c6fe847700020a6c2db8399106e1bdc5a88945014e054c1688053018908ce2e882328adf14d453840178a4e040c00b8527005a156614d83fc8aab11dc24988548a5311dc424451988ee1d1228ac477106d144e1098e4489b70d1c23444d5863e1ac2269c39d051d13461e8840c8997086c264c07507b20402239c9ff08e62092129c56704a511ee61d847b160912f625c8088896f12dc49284b7150a256a25bc977044224ea101cced0709049e10d82028087010c09342ed80860bb2174c04305d10b4602182d082bf010c0af42a780860a9a078c04301e1049602181248907010c2ee447f8086183a23dc043154911c602188668807010c201446980863a5a22fc0431d61116e02186b282e7010c0b944558086328a224c0431b91060e0218182888f010c633444580863b820d8c043036110b602189188847010c57b440580863b5a1f6c04315f10fae0218bb88163010c058432380860c8a1dcc04315850e760218ed485ef010c17b438780861aa21a9c04319f9038e02180e28113010c044434180863342012c04300490cde021834085f318846908de3014e30fa163c3b11bf10abe11981a50d550aae71484d31d5509264b68974840712c403a81a0838307041108517055506761bd8e888257001c2b040d984260be2050cea70e3501f60ce80d904fe010c25e853713e214d450380a1033a036414286e100fa2b3416c83bd1daa))) (q (q (ReplayFast.packedGroup 6 0x141c68744ed920e1032274c5390a6a268a272c53714b5138e116820689bb127c24d88a2891f109c24742d3884a0b4a12fc25f091901e603c819a89b71a0c345868482df1a340b786c2888f330c22344d5893a126c50e44d38a7a177225fc5370a722642247c4250836342426042d385a6365a242c49f093a126c4454031806233c2240c2570af911ce1698acc88e30a7415d446980c22f3a230c2571a15117e63284db0049114e1488b93160511265c7848c851f14ec20f828e851b0084146444793ca0c7c4fa4445879e1bba21ec43d087e110465a443d991e10f4648443b8dba1222210c41b09821b742128d0888371224245805d0761001629880050c8d103e13f832c880732d42208c9087e714f41e685a487e3112430743919c1a100c22a437b80b2396a1a8c4dd06ad0ca602c81a0864f09d41b1431580b21012182c417051d04de3e58597026e21a2178c41708350ba610b889a81b70e2406d42dd8ace2242124cc830bcd028610980a0848f142c5ee41e18a16388a0e0c6010911065629f844682e714745604099892e0262046c4ab0119054e29c866881bf3b6422240b18b7e0b746f984f2809f0f4c6b3809b0709011e00b846108ee013c3fd80470162091c0a94047808e02c423b815302e6013c00b85270fea1ff406f819482a7013c23b846b002e1fe2023c5b7008d013e02780e388ee0d0a027c1c102a602c423b817301c6078402780b1002e10ec228807283c302c40a9827708ee05cc071850f002e000428286330c2a013c0f0838105360dbc22882bb096a01cc0aa800d003e03ac2a38469068a09241bf883b104e0764419424990521f3c4268807090a21020f0c477016205cc70d41538162118423b817301c6216c29a827902a505ce13b806681c702c4123804708ee1184058885b0a6a05cc13c80e282e705cc0de85170a0a0e94763854310d616f405383511cea15b4099840f0afe092421b41538a2e02c40a9827703c1054e0a98eaa848f0de4290829b089e102a100c5e51ace017c1784047808e05cc02382e90162011c2938dfd04ee243c29a80170a0a11dc3ef845108421f1c18a87e283670e941554047809e11dc0588047022e11ac1e780170a0a09e43fc855510aa1d144358a2304ea18cc31d8339067e20ac2fb85e510860b147438cd2808f011c23b80e308ee118400b874710b61fec0de8535048d03060548aa10365011e10080b104ee013c0608505074a11dc0338305022e150c2de8e750266011c38f43058162080413b847700ce005c28287350fea1ff429a83f08557159c2064201802e11dc235883710aa1d143fc8555015214d443540c98ace0ca2027c0c9016209e402780b1060a03220ecc2c50c790326064820101920762100c90f08ee005c19387d68193032405882770555032606482ab0a1e11dc06080b1002e00040338391037a08041bd84510a420a6c1c0888904fa0aec31581550e3e007c2a38469068a0fcc41a8743149606ca1f9c50506fe1cfc3e688270b0e13521c8c0670a4e14143fb87f30ffa1cd406f87f5063e14d41f985e907b60ce422f420184023b1a155c47708d611c20cac5350555030606080b104ee03040ca81c184f202c20cac0c1016206541bc8172832b11dc23081c1111a0304058850506f20e440ca85430b7a1efc7428838872302c4060837908c2005c4aa43799ac20dba193c5170a99080629a887113f6299a060c0b1018209d40e083190a0a11dc23582008183149c6fe81c108d61b6c0608477002e0de44a941c181620e442298279064e005c230847700ce045c239845110721d1c0e087fa88e711dc3f6439188a602c41c8846108d611cc19e82b7098e29b2239c46b08ee03040588453064e1a3c00b85271bfa146441b81c10ff1114e058801708a6114413c80c888a702c400b85271ac2114c01644718a2a199c28c44538536148407c84e908a613f427b8b8488bf0e6473e44519ab20e860aa838086c30e842ba8360857713b415d443b8a7214d44044429867639aa210c34509310e0629084e286f306f46948745015220da182c33d0931030629a8da10add02c605880c0843318640cd41c1837a06ca058c37908ea0704000830508e6105c6ac82850afe09cc09980b11dba349c10c430586f20c140e08d5900020a1419b82730c6e0c140e0800104e60e0420b82850a7e134a1c0c379060a105c2bf8133038209fc23a801707020de418284170afe04cc76e8d3306f607041428d5900020cdc29080010bbe0c721c0c07d126e22b44978915092e19a21bcc1c10b6e10841c0847503820f3c47181c108ea01f41bc8706884311d403e81c108e609fc28289f70f32221426a89e6870311d410c40f3819a03ca1b2c5bf1bc90536258814c854f105c290833d056609cc1534355871e163a1a3c4830f0d08063e888550e8a20ac29a86b083830c1420b81c11dba11d403e857f0266005c28284770fe2208c5bb8e748383395c23a88e3068e0dec182820108ea0de41aa801700fa14142f986210a86170469085cb038224ec0de8e751a5204cc053871f049315740238acf1b5507062938931135601cc0e0824886ab238c03e85050c7617bc240879884030d1c1c08379060a0d5410c83651dba39441004365870201f42828d048433005c21d42018e3e12442a7855b04320e0403e837b0a0a) (ReplayFast.packedGroup 6 0x29615c8019014601543ae80a5017602b41978109000e123418781b10431029615c82bf02ea13d43ae834900aa0af401080190146029405a848d03da07740bc41ed87c602220eec0470976139c0ae812f063e059664d84411981042625d810902ca05e60238a7682cb10fc201415d8aea213a097c465105d0386232883c813f0e5c28e809f02ea027c306854f0a3a0e5c453815d025e028c070412f8e3e04bc21b415d813e147413c83970c5218342a9854f0aca0e040ae80bb06ee1bdc1ba84e30a020d1413b802f059616140f9848d1b4a181c4468a051a26150c11485d502ca05e43158d690f1905961148b81166208a42168b8082bb027c28e8397114e03861bb827705820c242098332813f0e5c28e831701c20c5c14c860d0aa6153c28e82790aca0e5c1c38165013e087c1b985a719f20ce41a4843709c609dc15c827d111a057456881ec82bb19142848a050c7617bc0ae835682cb18342a78299070e0c5c30685530a9e159428e88a7072e0dcc2d3834909c6344c03980dc813f0c5c14d860d0aa6153c2b2851d072e027c1b5893d05720dcc67c8349086e138c3a781b502c9027e0ee84490266147413c82370c1a15941cb8c7d0a9e0c5c2a9855104ee0dcc19c834909c6145404f80a70c4234842f581d706ae23ca271c37b08fd112618b860d0a9e0e5c27141dd8c1a15941cb854f05320a6c1c38317114e09e422485c903b9138e67c843686d718342b2836a83bb31f44318493046e07740868ac683bb1ce43ed81dd1025112611b8c7d09760dac65d886309262b7c44f8e4d10350e1e20c827708910dae49e8228862f0a6445383e7057218342a8836b1c2a143c28e8545072e0c5c31b8433070e28b4062442d88ca1a6a18bc36b05320e5c30685510a9e09e44538aa702a209dc15c827d062e229c1f3872116ce031218bc297053210b41f34293862e130a12cc3ab1aa9021e12c808719dd095624c802c809b0ab412a8293009913361d58b8e821331440848c0681d703ac0aa44c98a1e183a0c7c18f171a16a206cc0d701b1088611082ae8123146c295407789ee026c257857f04ee024403b82ff155e2a242668a908123152c2648091033d1326171859f0b9a2a2a04dcc3f0436132404d805b024e09c40b342538102094a239cd230b6617dc2988db088e304742ea8593047213e465b44578a1614e424e80110a8618c422b42af987e029c2d785b50b9e0aba0e9c50903a5115e2de845686a3075430985bb085e17bc1a843bd8a1e18621dac5310769080630880a7040102d61de85e080c702d423880631d5a21ba238c85700c6228a141c01d08e2117a129c4190506143c109814f1bf21c6c239839d075a08342e284e3199e094a2c4c39b018d023625784190102162438a808c898b06a426245979c0e01ea262c135031e16ac593416d8c4e20540d4887682cf04fc09e802482cb05940b68167191105965ae8165169504de09b859711a604d443b441386ea0ddc1a28d1087e301041f840998826124c66980990bfa178c26282ea85a7084c14182d3073a138a320c22905c518b62b3862c8c7f04cc0a9462d8a1e18b2221c50b088518de1b6836b1a0518d61cd8628851b002c146462d895a3352315c7490e6e1d04398873d181e1cd2185c30b098105be0b787268c4f06b40d587d0834f069c21c43f9823a0fe20c2ca61149a23740c28a6481cf039c61580e717322f5a195c52507720caa19fc27504920cfc00686259a0601e22ecc5d9011100c61ca847b0061187e1e780f08c3314ec25382328877106421d44e58a1e045427288b10386106437946158a161f9a307c3d915a5181e284850b11e502761388283077100c6018809d1c791136237874a84a314bc042805d00b60e6c04b85450aa2154c12881810899180e20884f28237109408d4137885604da129c53b04a50e0e02c819e86c314ec1c14337866e0d82300c0d3015a03fa050c0a103bd17d60118c1c859b0b3404444578b5e115c36f45c583fe38240444455896a384a1cfc537108d003e0e4800e843b001c10e4037806e0682129c41f08a902761cf86c880630e5404e85c500620aac2af825286cf024c198428980420a22061c53d06260f9c2a2854906ce000406145d7893a3b32120c5090bad053e120814e8bd306f40df87ee8bcf06a421c45df8766038a289c4ab116e2c1c02c8071011207fc27f83b101a60832050c0a10a260c440d845dd88d611dc3e845d18faa216473b87ec8b83159c50045a3882e15fa1f9c21b07e50fc601d81a0816702cc2d14037806e01e204ec1ef01390d96142827307e102c61b28de504b202c218ec4af15e9096e516865c8063096c1ca80310195080e19e838f0a4a0c72027c3d3009e080a12dc395018d082612d82088b7f14ec20c82850aae09cc307442384fa09b421142fb850a0bea2d8c0a91c663a122cdc5391019162610981c0811b023401d88b68a9b14840ca44d38ace134a1d9c151008d098629d83b282af1534130412f825e055a2c3c05900fe2f42268c32309a115360d6854c8b0311bc45142639a06098a2bac46514c115be237882e8adb11bc4304555907a11bc51f40039c82000a2a6c1a910f114c61618acc8a47202c237899c8a33127c24d87d08a2f127c24e888e8a2b33b407f44fd864633ea27dc493166513e60d28e2e89e7)) (q (ReplayFast.packedGroup 6 0x9e40108511067a0154131401b80360ae414d8279067a09ec13580210a22394c00f8d0300ab1474016401f8716120c062401b85720a6c00585df003e006c348823b02b208b42b5823f02c219f200fc00b04ea16dc14c822f0536130c13d8007003e0cdc01ac55b00f1007e14d827504f6001c135839d0b6e177c15c8e1f0042144400f8079041a153c576856b0d2e139c0b588648043002c55f401394e61174504400b801602f402a800707fa0e3c1fd83130042004c14e80350a8e151429e80c307ce0e0c268857c806b149419e85111a0639543a8845a80430fec1fe8313071e16dc00580bd00aa0084292833d0a2209d424c829704c6151427b853d0a92030c2d083e709da3542005c0bd013a0cf412a800b07fa0e3c05e85991da2034412b8483004a00d4062400b871e0cf413a84b11af60a04003832900aa149419e835d06ea39fc12b82a10016030c0cd400b867a14440058390817b015405e86f504f20e3c17840bd871e152413c84f7050a01dc29e8545095e0154003833d0c160b8c00980571b32078c14f8e7f01860f9c1c18d5109da0bec09e8ed280af2a2c6a28056813b0e340f380550a4a0cf4288809d012e07d40f981eb0a8a34f4078409d8aa2025a02ac1c5000e015430f807f0062046202ac055038a071c04e8c83040501561c780070b2a156c1f84021804207140e38055016e02f4142811b079237c4474810282370ff401081c3017a13fc1428281174612ac0038cef090e12d4020827b0076177c0d18193097e135422381a5177615ca05fc48909e2123205ec021038e071402ac4ab000e0154194809d8c46009202ac02109fe02742ab8054813b00840e281c70a760d940a3406f8ad20d82010c53b0dea106421384ab0a4a001c19e8511071e046c091827b028e0ca4130401980de0222005c0210032007c24180bd02463464146800b013a02fc08f409d8692071c00f8adb03f5002e0058019003e027403b8cda82470d240e3800b0032007c2928671073218bc0ba82b702461d446d7843304121bcc2e14123927a006400f800b05a200bc01640bd803e00640108483026602f40f981ef017e047c01786a70056001c25881230bf21672091c4b10245047e010800b046a0a2205ec133017a047a0fdc1051271047e0e380210016007c00c84830a4a05d449c829b046902f60e3801900420d24005839903f602f42878a8b020a0caa04ec50f013a047a175c5431a5216f40df81d7101604d443a42cf89f6388404d8794839b28b41ce81cc81df0cf41ba80ef06e50b2e09c84a106a101262f2804885270a4c76841a9835211a2160c5070c290afe3a284590e8d0af623788248527007c00c858f051908262878a630a4a0824012427d84360d82136c5050a52097e1d98d211ca102c613a80b084a304d40a9424f893e00ca01ec3d3007908de24f8add0c4108662a781a0811b155c04640538436014a103c1f30b11046e20f811a83eb07cc12841ed842a18020f4c5110889077625c82ce838312ac0e04113893a044a024c4a5009106de24b82ea8363109412f4199883e123a0c4c1f5074e11ea0c3c18703123af2097c53f082e143c2578d59025e153422f81c30505064e1ee85510ad50616161863c82f3075c099847082db127c44241658a161b3c09a8c6882c710541a6415d8a160be2076c15d094604ec0d581930a1634140eb80ed1205057609d84a31041028e09d81bf11f10236051808c82af085c1b04149879e05ca097c041086d04ae6578cab055a2d92084c0cf08e504162878e028097012c3eb87c902761fe207cc10b10b21a8c45240e793c229a408e87c4816b12f474640ad836e02d2052c50f03d1028e20c871b027a04fc35782d9004900c60f7803080ab006c004805d0e360522029c071033d00ce285871c805700ac5dd801703ee17740da846b02da2b74235801708ee1fe424f85430b7a1742015c02b0b021f4a015c1b502ae050c0318c7903ee2b6426e8dfd1776150c0a980330baa16b42de852300f600ac0c981d70386087c0768207042a11343dc4033903211bc4eb402f813e0ecc4328151006600bc1bc8e2680670ecc04f846514ed00be000803304ee0ecc0a8809f00a60af415c827d04f209b415f80bb0eba1bdc21b857f0a9e156c2ae802f1d96041401783db0dee02ec28780a3097628a402a80e7077236641f58887077602b2051c521089d015601784bb02b6039a029c0330732228402a8399057210c402980f906a60dda029c03305720af40a882770ab6153c02a83b3013e29dc3ae83530bb2139c0ae8cb9063e04ba019c0a3070200cc15c843500a6021472e84c1000e393c1bd824f087a1c92029c435086609b413c827700a6028c1c0809f02ce0294244839900aa0af415c80470912389405180e79162139c53b8ba90212058c47d840701cd0426097816505ce2f1c2208bb481cf29a431e8a28815b29dc0c2831f01ce0422052c0a305720e0405283ad15990296149875c80a7143c04f80a3070209dc13c8433086a029402982bf057200cc056875d02ea13bc095848d097607dc21e412b861e2e3c1db83df0ad215840038cda80a70ae415f802114ee011c29d875d02ea123405a83b709ea0c3c5c78ce50332014c2b4812b065d0296219843504f209dc0518381013e0292084c4650e9502b600c801f05d9) (ReplayFast.packedGroup 6 0x34429a8a490a12026c3e284931222150c2de87011d0a2562104c4b107a20662101c74d0b620cec30280be83fb205422c881683f73504099812683eb084c0f441598a6a0562061c0c31151055e061815683e3030c13e41eb81860a0a0f4c0c306c1078e061861c83b7030c26941cd818608ca0e3c0c303b50716061870c8383030c11e41a981862a1a0cac0c303290696061857880cb030c0324145818605120d1c0c31d5d067e0618d9e8337030c17b419981861bba0c8c0c31709063e0618ab682ef030c1ff4175818615820b9c0c30a05012e221886b009505b648881bf134d01360e1804c82d7342c225830d1605053e38a80be80df0f2c05f403f8186159c10b84b100de051403a84cb007e2ac433a408d829e0232075c381094e03aa0b4c273050a0ee20b0c46300f9056e285859682b3124c089411b88ea046a0a6c4af157e07a208dc27900f9044623a807c81fb1c0401540d190ca11bc53940c38b8e13ac24c850d0a1e040a058c3d3018501f603e88a702b502761d1809c80fb056c03e81f30c6a056a03ec15b15de26cc47180d113ee03f43cc8111029a24ec0de80d1016201f4125871e8223126c24e816d13fe026c4f340fd927606f428586e1046202c403e811d017a221407e849b092612744ff8a0713ce1c7c1298133096e15c207ec50b00fa17cc2e783f71049034650184651049030e29f811a8163238c05889b30ab615742a382bd13fe153c2d2888502b2030c2ad855d0a8e0af44ff854f0b4a22140d584ad13ce129c503850b00fa063c21c8e7512ee1e6469080d10a52035e06b80be8187156c2ae8547057a27fc2a785a5110a12b44f384a7140e142c03e893b104a04d40b485e703861e64061886d09c202fc1d7811100f5030e2ae8e0705c102c605884af029902c641280b102c2124403e80c308de27fc25389370066220a061c0b102b615742ad890f0592129c14381fd02b502c6412846f104a02c40fc847d0aba156c2a7854713fe16940b440b1904a05cc232897301fa030c25780b081fb12b405840c39102058449a88df1d9216e407e847d02b6079c4f180c302d61e4a0b9c19102b505ae1c9807282d3281c4718977098a22120b0c1f102b5057e03580710386022410681ff01a60ec20adc82508ee28220acc1351049053615e89fe8297127431f8150807b159c171803c8033006420f81fe828f0724689413184a60132096c0a913a504ae3b08d870efd0026004801d030208b406f41218aae0b4a08fc4af08321abc566847f0db1046e10a8dc48233127c12841139a521384172404384e6120c20e8043086d01de1e880770149043e287825a81e32ae40bb887a81cf04e425082cb09be13842178d6506ad024e24e831f012503762fb80cf0769036618f872b09ad03460d58ea919bd03160ac812d07dd030e09a81a8817f217452d80bf13e221cc04f8a50817f11e442340bd893e047448140b188de27fa04ec51f04cd024e0a982470c3605a4267406f80ea359a02ac8eb0ec20184437404d811a284a020c1990e35006e035807100ea036406980b50036108201ac39303cd006625582cc8027001c2db8ba30566004c13f8273003202bc2ab84af02ce01e200cc3890032101c06d80198026001c005838904fe000c1b1803b04e612bc1598ba30b6e0cf428883ff131e0064150836d082e1894516837b0049006602388b11c42001c116820b1266282400c86390bc628a452d8a79058a044a00ccae715ca0a94571401380260c9c25883890006006412182f3006a052c68a8376806b006402e801304de0c9c1598ba30016001c19e85110a760104290841f051e00d40e64041802600641798003048601741c4832709622e8c003829102420ac40af819f1a02070200cc0130082013402c83e3003101361c48003067a0dcc290857a8083002c01d80130962001c1e7851106060ffc06d403b8a7e1902009c00b03ee004c2db800300160cf401d835d1da23a7c0498ea104ba010402a806f009a0482037cad5000e03745378d12809b08a4499804c80ab1c6c023404d995604ac65782a500aa32b2020c01306be16dc003851101ce01bc023403b802600ec0018ea0807700ec5d080130006317c0268c6105ce01040498c5d054a0e3c631409384ae3a7a026c003009a3174240832c809b317c001832d00762e84001838918c601540268b2e80ab024c5358330808327fc23589e480270e3c001833d00aa0ddc04e8257053e0a2c02085df002629da04ec37708c20dca02acde51746000c688858a807716dc2bb805900060e3c14985990bb600ec01282570562048201acd03084e0702010c007029a000c2d281728037008c01040038016006c001855106be2e542b581f6804312ac21380be803709e41c581e7067a0952001c003095609ac13d827511d202bc0cc801b049202fa00dc003095609ac2db802104ea001c288810f091a02fc16b833f0a421302001c38b067a2f6c2db8275000609e413d800700f2153c2b5802c8007006c135827b000e037c0108279067a09ec2888bfd0a3a09d42db838b016219e40998279008e000c290851d14ee09e43018a72803f0e74106401b801608bc00d801f006a0004057838b04d609ec010800b09060e741f686f702b604c201ac27b0b6e09d4003803511d1007e19e849900360e2c19e8a6f04d6)))) (q (q (ReplayFast.packedGroup 6 0x2840f181db0112099c283806b00320a0c059856903e2092413d8185052d02ce00c828300d604f200cc0a103b614dc00c80d503c60b1404482670a6e078c283863c803301ac04482670142078c25080b3042a12ac106820b0376087c00c811d00e207ec0998d530a5901ae05080b30112035c068841f095602d40ff848d00d60b6c2fa88b681a3035c06680a10112099c06a85b70133078c04c86428143071c05085690b6e034406a40a1895614fc03a83d9038e1aac2b481c1014102ce01680898102026c06a80710a6a142c04480b303b607640f140b38102035429a8089013602ac059808b0226078c038850b0c7617fc0ab80cd1de20a9c3214157810202ac04480d5016614d4038850b0a8617540fd82091ad2087c2c18d2107a62edc43f8e9d0149044e04480710102035404d80ab04c209440f1853513f2058a044c0b30116085429f80d70506044c2d28569051a04040358088827b044c174828b0305047e6cd8db9036d02ce2db80b3027a047a09fc2cb04c1047e29082ce81671c0404d813d0596098408f82150a7e02cc0cf8d73057504f61658261095e1c7c09e8451042a089c0c08422823f0b2c29f8261023e055c228813f027a026c20b81eb1b09055e2d18260823f1544113824c82270a0c06b821500ee02fc02e826501c329fc00f407781ae0a0c14c4037822613645b64035805a085c25782cf05a205fc01b80350a7605dc0d84035805a00dc03b82cf063212bc0bf8261006a035413c80e106760d5c2f685e3036e078a01bc02d095e06cc0bf82d1007a01dc130803502ae130c01b8465023d055e2b3802d02ae12bc0bf82d1059e10640d883b7091900de10b80d505360944162803717d1055e10b85a502ae0944372417f82fe09f40cc41b3805a01c409982cf00ee12bc01a81b304fa075c21d825101aa09842dc861702c6078a168c3e3059e0c9420542cf82c209820d8c02d00ee12bc1678b0305b606c442942cf895e10ec25d42cd822a07ec125807a8597119410442bd857a078a164c49f0119065e0cb818a83130624694419780c206a2047c0710152091201ac08f006a091401a8197015201c20cbc1970c8502e614485c0811f029c1ca8d6705ba023c2b383d3017230ec04442bd80c2023215cc5070c110ade133813900e10ab613c840e81330cec04c407d855a01f215ac32100f90ace15a807c85630df403e42a588f201f2150c3ab07cd0a6e1d582de817f0f0405f4299878602fa14bc3c5017d0a4616a80be851f0b6405f428d87c202fa145c3e5017d0a261ef80be850f0d2c05f4283879a02fa140c3c9017d09f61e380be84f70d1405f417f8a7a02fa0b5c4a7087500660bf801882bf141c1b8413182d6114a02cc5570261008e02c815e803b007401140b582fe02d2137ce4307cd028633580a084a7155c129426d8a16015454c420388da01f209bc83f1002080c3f640f581ea04dc7268300844b018c27941bf920a266407a8152831306fc0de8188830f0c6c03e411d844a01c2011c02306a900fe08e8186802f005c01f4267802e29ca068c01701a105b600b816c8257005c0954055802e0152131c01705d5038600b80e084c3005c53b4063802e018a0b7c01702dd097e00b84e484bb005c223425b802e13a212ac0170a2d045600b81148053005c0144251802e139a125c017126503ee00b80fa8493005c4584247802e1a7a11fc0170cc108f600b89688477005c5074239802e24fa11bc01711d508d600b89bc8467005c50b4231802e1e72108c0170f65082600b88648403005c44a41fb802e27820f1c0171451078600b89a683b7005c53441a9802e25f20c5c01710e9062600b8920829b005c4c44141802e1dfa090c0171015047e00b882e8237005c4374111802e1f4a07bc0170ec103ae00b8e2081cf188469081fa81c7005c07b8eb914e5035600b8a788193033443f40ab802e0b3a052c01712b1023600b88aa80e3005c48840678a7e070c0b94047843607440998218802f11dc088801710020d0c1d98133008e09e441f837f0669011e00b8071014a011c03888510fda038c08880c901aa177a023c04700e202344288343042e166c257807703b6177c05f8133029a1fb428285e903a216f469085430a52019c39e88030212209a046c0e50119011e055807110a2084429f82090fda0d0c257814d03b602fc400826d0cde047c02340ab80e202ac42880e3042214fc31685df0fda03564188e7b0faa1d34030811b065e0d0441f40ab80e2029642880e3077a011a046c0710e9a00f442840718686029403880470686023410d809b010221441e98b310fda20c422b880c811b1d340388343008e02ac1cf808d0b3502ae02385050fda200412f811b1bc220fc41880a9024202ac40640a58222011c075814080e30d0c29381f710021fb40da850504be1f54078823680af12ac54e40519caa161a027c3bf017d00fe4c48d8711e100f601e80d500a200fc143403d81aa159c1e984af014a0fcc0d4804f007a01c411781ef00ad03560c481e307a60e9406a8b05008e039c0528d590fd60e8427340e783120f4c0d980c900a2078c02382cf063237f42aa8a730ada15bc432813901ce080458a4187830e078475e4187831632dc2c685911a42174c0eb81870471014e61e80be8083034c020871b0916014c20f8ec481a3) (q (ReplayFast.packedGroup 6 0xc19e800b01760084002832d04ba2a44013c105059d00160048003071e008400580bb06be16dc19e8567055629ac2768331012a0c1c104810500ca0012010c35f04e602bc05b838f001216dc00085a706b60c4c01082ab05120cc414a807f073a08bc083402180060e3c2d3835b062600241af8273016e16dc053832d04ba0076014839d022a0074352825504da098c31d812b046e012408d400b86be000c13980b7071e00242db80a7004e00842d3835b062600b42bb8029073a011418e800a805b0e3c065402186be00241c78003004e09741968003067a2b8408281510041009e1558a6b06ce032a010c2511575007e162806117922bec03e8bc4803b12bc003807880170954156825d00d604ac62280e918c100261c5833d17b6000c13c802c8007064c001800b071a079c0008009003a158c1e78149038a1904010401d867a0e3400e84c7071a079c0058009003a014405780b7067a236428e829d06e6007c0cd8044803f0cf428e838d06e6079c0058009003a014414e829f016e001c0018001003e08a417181a500ae009c70f84b104860682013c2a1050209ba00ec33d000614741c68027003a373a013c003001614741c6852b0aa20a8a004c00b00120b040a180af016e0cf446c80030a3a0e340f38001004e18a429580bb0a9e154428c837306ea0a8c18982571c92353c0cd82290b362cc407a8b3f056631fa014c05b00ba09ba013c51d035d0026005802701f20022013c38d03ce06d2004c38d001202ec31440098016050c28e8001067a2a0c0c88026800715ac001800b0a3a050c1c681e7036a0cf405b8275090a029c00085450aa2154c1358029006202ec5ed800903460d1c013800f0582037c08b81fd0096087c17a4031871a18a2014c38d0c52158c2a28003001614740a1838d03ce06d419e88d904ea121400080bb17b6068c01382c10b362cc40fe81bf1c9a0afa005c51d071a079c0058091082e153c2a285530326010c21b837b1cbd002e13c851d071a03ba000c09d00160e3c000803107f60ff418985b70e0201140f7827f04e6031c014846706be09ba014c5bf0001002e0008285001602bc02a400b8a4a0cf41c7802900020bc403383fd04fe16dc00587870c16021c2ad8169091a08fc0b78b7c80ab149419e838f00520004178806700aa08ac1714055871e00a400082f1067a14940b981bb04be029c13f800b06ca136c6948246805309e4000c0010aa2025c000800b0a92149419e80c300020f5c1408029052a0e3c0918292805300041ea800b07ae1a9400083d5001600a41eb826700aa03dc03681e480ab002c031805480db04ec050828080ab00041ea800b00520f5c13382810a6e157c02a82b9023501565dd80551b1614dc0cb81a9175a07bc09081a70479015601480cf1716054c02a4001813a01b43c380af07fa095c05b8001024a096c133820304ce15641308411001609d4014822480db002c07e406b84ba0cb45e04069801a129c0194039828202a40a6402f8506156c01983d903c2078c038802f04ce057c6908b17041100be1ec81e3093a0f4c1eb82830ab600cc0b68537023a04cc017864314b23a22019c209010600e40528019059201a429b803300e100e60e182151a26033401c864300d20064035800d042a14fc03684c90e0215a403a80ab0df60f6c191819d080d01d600680cd00d200e432185090a6e020c24f85311a4901b606680690072190c284853700da01dc6928531001901b606680190a7e01cc0e680d500d200e4321833b0a12020c10a83af046a01d411b403980e200e40418135041100e6041849f001a09fc00680190a7e00e40e683d700da01a429f81cd00e61064069828504e6022a01cc0690a6e020c10a807103f6142c74a8543014a070c0d585d5144d003601c8019011201cc10a800d01ae0a0c0208147070a29fc18a400d8e0200b42db8099016605540068aac8167022400c853700e6107c04182670946141c1ec870b1b2e01b432182c3019a349204cc019011201cc016841f05de040a044c07104ce020c09d8099010a128c00c84b30112028629b82b8813314fc0e680388117106c246831105b5022610a80d71a26085406b814707a6010428081cb052e017453f8024810b153c00c84a901c5020e00c808c80ef006412a4075838614dc0ad406981ae01a2036c01900e608540a3806b00da020c53f86e303ba101413482710af501b600c821500d2040403a86d500da133203ac01917a601ca035c53f011607340c6807280d314fc141806900ba01fc042808b00ee07340c1406980d214fc0e6871280d30a0c00c8073008208540a38a7f03da0092020c287051e0a5a01cc0190055008e1588e888033085400c803d07a6022c03580d3008201d406a80a1045a008c0ef81b900720b1c03483950cd901d600c803d008208b423e806b0082081400c803d01ae14fc0458525011200f425880750d56063c27e8ad704b1022600c803d00260224133806b01ae033404c4041803200f40098e4b00d6035c3638019011201ac06b80cd007a099c05985fb016a03542558041058636c432140b58a0e12542c140b3811201c403581bb01ae033413385071a4202cc06a81d1075e04cc09381e28167348400c8071037601ac01e8e39014312ac045801b116d01ae10a820b003200f40be822c8033) (ReplayFast.packedGroup 6 0x7c4318023013e216401387d500e6028c40640278006007c431800b10a21fb400c874d0042124c011809f10b2142c3108d21004e20c418f86ad0482074c0e7805f008e3a02013c0030fda057449e88008047000c004881b0016214400c874d00421fb4285801f10c6124c2a185cb0562056405380ff040e03344008401101a008c06b401f80321d3401087ed003e009c040809b101a052c41840278fda216424d802702660ae2013c01903d2002c428812710620c7c120805f0431007e3f687d5093e009c00f8858804f0024001881b0fda142c0058851013e106406c82b51062115426b40218006147434085370b36045c10a80d71dca01040a38a7f03290076004814301f203c40da8ad88033007400c874c803b000c2a8860d00121fb4054855f0ab6002c428881b0562006c418806f0a6e39a401f85f10faa16f40bc401b8562061c1ac8d2f07f10066005885107b20a0c4188019093a008a00cc0030aa21832006c39b0005002e00e8859003620c4006853704fa166c3f6800b00310036001800d003620c400e88590942158c3f6801907a607c400fc0f90571003600e8859003620c43f68019001a16dc41f400d8006007442c801b10621fb400c8863148a37d418c83db001a0a2200ec003013e000c2b1801d0122058442f401d8726000a00dc003001214bc40087ed0ac6206c0008137148a0bf417f80b1007620341148b31028a1f5407881b502e21a7435040198e9a004c25083f4802f002440d842b02861f5408580f1036a2b640764013800220fa008c90d148220fc007c003013e0a92004caef0005001610a8ed9095622dc289801b0415000e0008071003e000c00c8039002d000e285800f003a150c2de80130e0200140018019001207540998010803b008404686430a6a035426c801900120824255846f04ce00740b5402182f6007c00c850b001e008401c811504c500860bd8002803f07e400c8009002d0066010801903c208240108013007a142c0078153056e026c32181db03c6024c25a813f06de007a00bc00f03a6005a010c003011a082408c81e0803b1c7c0998c568027190c0098071001e023c0e94013803a00840fd864303c61424009808d004e092403d821f0052078410a8e008053004c01440278042078c009808d00d2078403881190411004e00981e100e207ec10d802f0446115a010c071005a009c20c80210952003c7418152804f00ac5d48021001e009a016cba90042003c0168027804e01c2016c0210053082404680d5098a01c2010c02103c1009e29c80e680430214019401d803a0064001401d80e2007428582cd011900760fd824b03c201c4017801d00420abc11c4021843600bc22b401d8436088422b81e2801f126c133800f004e00741f4827714b1007624e81e30936099c24980d508321244010849b04ce124c06a82c904a60784321849b04ce124c06a82c900e2026c19d824501ba04b2007c00f0592126c133849d0136078a007c071001e00b410b849301aa14ec24d826709220074129862d005228e200ec00f005a126c133849301aa03ec24e849104760074118817f021200d409781a8805b124c06a849b04ce127c016400f8926035424d8267093e003c016c255040201c40f284190006062c084814e801f01c40078026805308440128998804f12740f1400f8c86091424d826709260354007849103c2009620c810900430a44246401f8a720ac4154810d0bad007624e8232802304fc00885a304cd004e0078267002311bc104400f80e2000400c82450c860fd4007849301a9003e129804d001e0004321400f803214fc1a78011048a003c0dd84f509fe043c03881f701810046249849d01aa094c0f1400f80b2092400c8071048a02a4010400d858a047a001c00300e1002e13d828901ae02fa001c00300d201cc28580d5001a00cc256855b0a9e14d400083950c86078c204801107b60a242fb84288007002c046800300e20004015825f041200240b2400b8e02000e04680710006000424f82450016076c00480a51d6621ac29b824904f609f4144804f052202fc15e80f28017091405281fb0c8606ac6244003800601c4285800f093e1884690800b1bc60292007c1110006002c03881650119000e09f853501aa14dc001827b0a82002c038853f0a42107c0b9808d039200043218209026a11bc01b826707422962005c0010013023c3214005837a0292001c27d0171000600180010012040a000c0010f0e0a041c78ba30012000c19e816104c21484263829f05420dca000c005000602bc13980010c96059a000c33d000600240028435000204a455f8026800b09fc00580030b6e0d7c0538009000a0cb412e838f016e169c1ad827306260072002c00b0376000c00280a70712004c2d38255051214dc69480708017000c00285b7014e00240078389002609cc00586a504aa009406d830906163674144836705b62c0c06a8029046e046c00f80f68053000c00082890a6e0082012c003001e00142db801304aa0d7c03880af00060e240538001080e103414485530a6e0a546898188801f000c00280010b6e0e3c1af8273015e02dc0538569001e03ac1248071004321ac052400f867a00240058dcf09de0bc40008557094e04c4012817506ee0874246800f015a0314107400b800200ec18240058012))) (q (q (ReplayFast.packedGroup 3 0x14029855114e20324778402188ca001a008c0010021006e006800708de254c007c00f000d003600d800d0041008e2378a6c8013002402840038122000a010c6290005007e0048368803707cc00140198ac6000a00bc00913b1004e1d480028017229c001400780261fb4003800b10b2126c1fa400b8012000c00b87ed000e02a400588511036027c25782b100360564418886304a6009440640178006002428e87ed000e02a4072834f0a16206c00588510faa005c07881b5017a21642998117153e106408740078012000c3a680190fda142c40d8021003e154c00382150faa01ec04b8b30803f000c3a6800b0fda) (ReplayFast.packedGroup 2 0x10407040018002001c007800308de2902001c00708de000c003800b001e006c127800d14be005c45281ad19be3a54624821f003e2c3c3dd8015187e2fdc0934003800e002c00780210046006c285800d026603e409c8a5f002e06b462487bb024e2c3c50f86330a5a21ac15285f7043e007c05380130006)) (q (ReplayFast.packedGroup 1 0x400e85350a7214dc003801904fa11bc4cf81f514e1000e000801d001214d429c85370036001c0d6801108de297c4cf8a711892084c3dd828301ae) (ReplayFast.packedGroup 0 0x1e0004003846f1211000600780070002000c23780168003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24061 : (runProg 6 (evenMask 217) (s24061,get4 s24061 0) p24061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h15 h28 h30 h46 h52 h56 h63 h64 h75 h76 h80 h84 h85 h87 h90 h98 h107 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s24061 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1472 u30 30),Z5700,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2491,(R (R Z7203 u75 75) u85 85),Z2491,Z2491⟩,Z3756⟩,⟨⟨(R u71 Z319 71),Z5253,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u98 Z1756 98),(R Z5972 u80 80),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2735,(R Z7571 u85 85),Z2735,Z2735⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z702 u80 80),(R Z5398 u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u98 Z1968 98),Z6741,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u121 Z2963 121),Z4636⟩,⟨⟨Z1082,Z5543,Z1082,Z1082⟩,⟨Z2256,Z6892,Z2256,Z2256⟩,Z3372,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5133 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1554,Z5743,Z1554,Z1554⟩,⟨(R u121 Z2547 121),(R Z7294 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩,⟨⟨(R u65 Z430 65),Z5299,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1814,(R Z6131 u28 28),Z1814,Z1814⟩,⟨(R u62 Z2789 62),(R Z7639 u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨Z811,Z5429,Z811,Z811⟩,⟨(R u56 Z2047 56),Z6770,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u121 (R u107 Z3058 107) 121),Z4704⟩,⟨⟨(R Z1127 u85 85),(R (R Z5580 u63 63) u127 127),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u76 Z2283 76),(R (R Z6936 u28 28) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3505,Z5015⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5165 u84 84),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1639,(R (R Z5778 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u52 Z2623 52),Z7349,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3881⟩,⟨⟨(R u76 Z592 76),(R Z5330 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1869 u116 116),Z6276,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7826,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4400⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5463 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3181 62),(R Z4913 u84 84)⟩,⟨⟨(R u57 Z1248 57),Z5610,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2344,(R Z6996 u28 28),Z2344,Z2344⟩,Z3574,Z5052⟩⟩,⟨⟨⟨Z267,(R Z5188 u84 84),Z267,Z267⟩,⟨(R u65 Z1700 65),Z5845,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R (R Z7448 u28 28) u80 80),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z4116⟩,⟨⟨Z650,(R Z5361 u90 90),Z650,Z650⟩,⟨Z1922,(R Z6552 u28 28),Z1922,Z1922⟩,(R u57 Z2947 57),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u52 Z974 52),Z5513,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2185,Z6834,Z2185,Z2185⟩,(R u126 Z3210 126),(R Z4950 u90 90)⟩,⟨⟨Z1369,(R (R Z5652 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2429,(R Z7078 u80 80),Z2429,Z2429⟩,Z3668,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5111 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1496,(R (R Z5707 u63 63) u127 127),Z1496,Z1496⟩,⟨(R Z2503 u80 80),(R Z7218 u75 75),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3763⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z5261,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u98 Z1760 98),Z5988,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2767 u85 85),Z7579,(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z4236⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u71 Z2012 71),(R Z6751 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z2971 57) 62),Z4652⟩,⟨⟨Z1089,Z5549,Z1089,Z1089⟩,⟨(R u107 Z2269 107),(R (R Z6905 u75 75) u85 85),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3413,Z4985⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5141 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5752 u63 63) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2556,(R Z7301 u80 80),Z2556,Z2556⟩,Z3861⟩,⟨⟨Z459,(R (R Z5309 u63 63) u127 127),Z459,Z459⟩,⟨Z1825,(R Z6180 u75 75),Z1825,Z1825⟩,⟨(R u126 Z2806 126),(R Z7672 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4332⟩,⟨⟨(R u65 Z845 65),Z5433,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2071,(R Z6780 u80 80),Z2071,Z2071⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4718 u63 63) u127 127)⟩,⟨⟨(R u56 Z1195 56),Z5587,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u76 Z2288 76),(R Z6942 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3530,Z5034⟩⟩,⟨⟨⟨Z141,(R Z5172 u84 84),Z141,Z141⟩,⟨(R Z1653 u80 80),(R (R Z5788 u63 63) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2655,(R Z7359 u28 28),Z2655,Z2655⟩,(R Z4060 u90 90)⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R (R Z1895 u5 5) u39 39),(R (R Z6311 u28 28) u80 80),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,(R u56 (R u52 Z2891 52) 56),Z4422⟩,⟨⟨(R Z915 u90 90),Z5481,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3198 126),(R Z4917 u84 84)⟩,⟨⟨(R u121 Z1279 121),Z5625,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2380 126),Z7023,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z5195 u90 90),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨(R u98 Z1739 98),(R (R Z5852 u63 63) u127 127),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u52 Z2675 52),(R Z7470 u80 80),(R u52 Z2675 52),(R u52 Z2675 52)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z654,(R Z5369 u90 90),Z654,Z654⟩,⟨Z1934,Z6675,Z1934,Z1934⟩,(R u121 Z2951 121),Z4532⟩,⟨⟨(R u52 Z983 52),Z5519,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u107 Z2223 107),(R Z6843 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R Z3315 u120 120) u127 127),Z4954⟩,⟨⟨(R Z1390 u75 75),Z5668,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2454,Z7162,Z2454,Z2454⟩,Z3708,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5116 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u126 Z1530 126),(R (R Z5716 u63 63) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2509 57),(R Z7241 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R u71 Z366 71),(R (R Z5267 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u98 Z1764 98),Z6012,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2772,(R Z7596 u28 28),Z2772,Z2772⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u71 Z2019 71),(R Z6755 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R Z1100 u30 30),Z5564,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u107 Z2273 107),Z6921,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3456,Z4995⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1606,Z5768,Z1606,Z1606⟩,⟨(R u98 Z2592 98),Z7309,(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3868⟩,⟨⟨Z473,(R Z5317 u90 90),Z473,Z473⟩,⟨(R u52 Z1835 52),(R Z6212 u75 75),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2818 126),(R Z7749 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4356⟩,⟨⟨(R Z859 u85 85),Z5444,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z2079 u120 120),(R Z6786 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3121 u116 116),(R Z4904 u84 84)⟩,⟨⟨Z1222,Z5596,Z1222,Z1222⟩,⟨(R Z2318 u46 46),Z6960,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3550,Z5038⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R Z1657 u80 80),(R (R Z5827 u63 63) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2661 u116 116),(R (R Z7413 u28 28) u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4080⟩,⟨⟨(R u15 Z615 15),(R Z5345 u90 90),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1902,(R Z6328 u80 80),Z1902,Z1902⟩,(R u57 Z2938 57),Z4464⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5493 u63 63) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2140,Z6813,Z2140,Z2140⟩,(R u126 Z3202 126),Z4931⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z5636,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z7055,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3616,(R Z5067 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5207 u63 63) u90 90) u127 127),Z290,Z290⟩,⟨(R u98 Z1744 98),(R (R Z5859 u63 63) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u52 Z2680 52),Z7492,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4160 u84 84)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5380 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1950 u34 34) u46 46),Z6717,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,(R u121 Z2955 121),Z4564⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5526,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z6868,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,Z3333,Z4960⟩,⟨⟨Z1427,(R (R Z5686 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2472,(R Z7179 u75 75),Z2472,Z2472⟩,Z3715,(R Z5090 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5125 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u126 Z1542 126),(R (R Z5737 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2538 121),(R Z7258 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3823⟩,⟨⟨(R u1 Z389 1),Z5288,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u107 Z1796 107),Z6081,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u62 Z2781 62),Z7622,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4288 u90 90)⟩,⟨⟨(R u15 (R u7 Z725 7) 15),Z5424,(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z2030,Z6765,Z2030,Z2030⟩,(R u57 Z3033 57),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R Z1123 u85 85),(R (R Z5571 u63 63) u127 127),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6927,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3472,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5152 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5773 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7325,Z2613,Z2613⟩,Z3876⟩,⟨⟨(R Z491 u90 90),(R Z5323 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u98 Z1848 98),Z6240,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2863,(R Z7762 u28 28),Z2863,Z2863⟩,Z4370⟩,⟨⟨Z879,Z5452,Z879,Z879⟩,⟨Z2083,(R Z6794 u85 85),Z2083,Z2083⟩,(R u62 (R u57 Z3131 57) 62),(R Z4908 u84 84)⟩,⟨⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5603,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2325,(R Z6978 u85 85),Z2325,Z2325⟩,Z3568,Z5045⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5834 u63 63) u127 127),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z7437 u80 80),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z4096⟩,⟨⟨Z644,(R Z5353 u90 90),Z644,Z644⟩,⟨Z1914,Z6359,Z1914,Z1914⟩,(R u57 Z2943 57),Z4496⟩,⟨⟨(R Z967 u84 84),(R (R Z5508 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2162 u34 34) u46 46),(R Z6822 u85 85),(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,(R u126 Z3206 126),(R Z4938 u90 90)⟩,⟨⟨Z1341,(R (R Z5642 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2394 126),Z7064,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3642,(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨Z295,Z5245,Z295,Z295⟩,⟨(R u98 Z1752 98),(R (R Z5871 u63 63) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7512 u28 28),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩,(R Z4172 u84 84)⟩,⟨⟨Z684,(R Z5393 u90 90),Z684,Z684⟩,⟨(R u98 Z1957 98),Z6724,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u121 Z2959 121),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5535,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6884 u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3351,Z4969⟩,⟨⟨Z1447,Z5693,Z1447,Z1447⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7193 u75 75) u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3735,(R Z5096 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5104 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1476,(R (R Z5701 u63 63) u127 127),Z1476,Z1476⟩,⟨Z2497,(R Z7204 u75 75),Z2497,Z2497⟩,Z3759⟩,⟨⟨(R u71 Z322 71),Z5254,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u98 Z1757 98),Z5976,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2740,(R Z7572 u85 85),Z2740,Z2740⟩,(R Z4192 u90 90)⟩,⟨⟨Z703,(R Z5401 u90 90),Z703,Z703⟩,⟨Z1974,Z6743,Z1974,Z1974⟩,(R u121 Z2964 121),Z4644⟩,⟨⟨Z1083,Z5544,Z1083,Z1083⟩,⟨Z2259,Z6897,Z2259,Z2259⟩,Z3373,Z4980⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5134 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u15 Z1556 15),(R (R Z5746 u63 63) u127 127),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u121 Z2548 121),(R (R Z7295 u80 80) u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u65 Z431 65),Z5301,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1818,Z6151,Z1818,Z1818⟩,⟨(R u62 Z2790 62),(R (R Z7646 u28 28) u85 85),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5430 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2058,Z6772,Z2058,Z2058⟩,(R u121 Z3059 121),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1128,Z5582,Z1128,Z1128⟩,⟨(R u76 Z2284 76),(R Z6937 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3517,Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5166 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1641,Z5779,Z1641,Z1641⟩,⟨Z2632,(R Z7353 u28 28),Z2632,Z2632⟩,(R Z4050 u84 84)⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),(R Z5333 u90 90),(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨Z1871,Z6292,Z1871,Z1871⟩,(R (R Z2877 u87 87) u127 127),Z4416⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5466,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6805,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4914 u84 84)⟩,⟨⟨(R u121 Z1274 121),Z5611,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2345,(R Z6997 u28 28),Z2345,Z2345⟩,Z3579,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z5189 u63 63) u84 84) u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u65 Z1701 65),(R (R Z5846 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R (R Z7449 u28 28) u80 80),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5362 u63 63) u90 90) u127 127),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1923,Z6573,Z1923,Z1923⟩,(R u57 Z2948 57),Z4516⟩,⟨⟨Z976,Z5515,Z976,Z976⟩,⟨(R u107 Z2216 107),Z6835,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3302 126),(R (R (R Z4951 u63 63) u90 90) u127 127)⟩,⟨⟨Z1372,Z5658,Z1372,Z1372⟩,⟨(R u107 Z2432 107),(R Z7133 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3675,(R (R Z5080 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5113 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1497 u85 85),Z5711,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2505 u80 80),(R Z7221 u75 75),(R Z2505 u80 80),(R Z2505 u80 80)⟩,Z3764⟩,⟨⟨(R u71 Z361 71),Z5262,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u98 Z1761 98),(R Z5992 u28 28),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2769 u85 85),Z7581,(R Z2769 u85 85),(R Z2769 u85 85)⟩,Z4240⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u71 Z2013 71),(R (R Z6752 u75 75) u85 85),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2972 57) 62),Z4656⟩,⟨⟨Z1092,(R (R Z5550 u63 63) u127 127),Z1092,Z1092⟩,⟨(R u107 Z2270 107),Z6918,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3452,Z4989⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5142 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),Z5762,(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2560,(R Z7302 u80 80),Z2560,Z2560⟩,Z3863⟩,⟨⟨(R Z462 u12 12),(R (R Z5312 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u52 Z1826 52),(R Z6184 u75 75),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2807 126),(R Z7734 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4340⟩,⟨⟨(R u65 Z847 65),Z5437,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2074,(R (R Z6781 u80 80) u85 85),Z2074,Z2074⟩,(R Z3118 u116 116),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨(R u56 Z1197 56),Z5588,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2295,Z6948,Z2295,Z2295⟩,Z3531,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5173 u84 84),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z1654,Z5819,Z1654,Z1654⟩,⟨Z2656,Z7367,Z2656,Z2656⟩,Z4064⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),(R Z5340 u90 90),(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z6315 u80 80),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,(R u56 Z2894 56),Z4428⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5486,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z6809,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3199 126),(R Z4919 u84 84)⟩,⟨⟨(R u121 Z1280 121),Z5626,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2382 126),(R Z7037 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5197 u90 90),Z287,Z287⟩,⟨(R u98 Z1740 98),Z5855,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R Z7489 u85 85),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,(R Z4136 u84 84)⟩,⟨⟨Z657,(R Z5371 u90 90),Z657,Z657⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z6714 u75 75),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,(R u121 Z2952 121),Z4536⟩,⟨⟨(R u52 Z986 52),(R (R Z5520 u63 63) u127 127),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u107 Z2226 107),Z6849,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3318,Z4955⟩,⟨⟨(R Z1391 u75 75),Z5670,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2459,(R (R Z7173 u75 75) u80 80),Z2459,Z2459⟩,Z3710,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5117 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u126 Z1535 126),(R (R Z5731 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),(R (R Z7250 u28 28) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R u71 Z367 71),Z5273,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z6016,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7612,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5418,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u71 Z2021 71),(R Z6757 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3018,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5565 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2274 107),(R Z6922 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3458,Z4997⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5149 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5769,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2596 98),(R Z7310 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3873⟩,⟨⟨(R u76 Z477 76),(R Z5319 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u52 Z1837 52),(R Z6224 u75 75),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2821 u120 120),(R Z7751 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4364⟩,⟨⟨Z864,Z5447,Z864,Z864⟩,⟨(R Z2080 u120 120),(R Z6788 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3124,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R (R Z5597 u63 63) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2319 u46 46),Z6964,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3563,Z5040⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5178 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1658 u80 80),Z5830,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2662 u116 116),(R Z7416 u80 80),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4082⟩,⟨⟨Z631,(R Z5346 u90 90),Z631,Z631⟩,⟨Z1903,(R Z6340 u80 80),Z1903,Z1903⟩,(R u57 Z2940 57),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z958,(R (R Z5498 u63 63) u127 127),Z958,Z958⟩,⟨(R (R Z2157 u34 34) u46 46),Z6817,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,(R u126 Z3203 126),Z4935⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R Z5637 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),(R Z7056 u85 85),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3618,(R Z5071 u84 84)⟩⟩,⟨⟨⟨Z291,Z5216,Z291,Z291⟩,⟨(R u98 Z1746 98),(R (R Z5862 u63 63) u127 127),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u52 Z2681 52),Z7500,(R u52 Z2681 52),(R u52 Z2681 52)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5381 u63 63) u90 90) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u98 Z1951 98),Z6718,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u121 Z2956 121),Z4568⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5527,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z6870,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,Z3335,Z4964⟩,⟨⟨(R u76 Z1430 76),Z5689,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7182 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3727,(R Z5091 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u126 Z1546 126),Z5739,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z7262 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3827⟩,⟨⟨(R u65 Z418 65),(R (R Z5291 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u107 Z1799 107),Z6083,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7626,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4292 u90 90)⟩,⟨⟨(R u15 Z768 15),Z5425,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2041,Z6766,Z2041,Z2041⟩,(R u121 Z3046 121),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R Z1124 u85 85),Z5572,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6928,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3498,Z5006⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5153 u84 84),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1633,Z5774,Z1633,Z1633⟩,⟨(R u52 Z2614 52),(R Z7332 u85 85),(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3877⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1851,Z6244,Z1851,Z1851⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7795,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,Z4372⟩,⟨⟨Z882,(R (R Z5453 u63 63) u127 127),Z882,Z882⟩,⟨(R u57 Z2089 57),Z6795,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4909 u84 84)⟩,⟨⟨Z1235,Z5604,Z1235,Z1235⟩,⟨Z2334,Z6983,Z2334,Z2334⟩,Z3569,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5183 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5837 u63 63) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u52 Z2668 52),(R (R Z7444 u28 28) u80 80),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4100⟩,⟨⟨(R Z646 u79 79),(R Z5355 u90 90),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1919,(R Z6364 u28 28),Z1919,Z1919⟩,(R u57 Z2944 57),Z4500⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5509,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u98 Z2171 98),(R Z6825 u85 85),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u126 Z3207 126),(R Z4940 u90 90)⟩,⟨⟨Z1358,Z5645,Z1358,Z1358⟩,⟨Z2401,(R (R Z7070 u80 80) u85 85),Z2401,Z2401⟩,Z3645,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨Z296,(R (R Z5246 u63 63) u127 127),Z296,Z296⟩,⟨(R u98 Z1753 98),Z5956,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2686 52),Z7513,(R u52 Z2686 52),(R u52 Z2686 52)⟩,(R Z4176 u84 84)⟩,⟨⟨(R Z699 u80 80),(R Z5395 u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u98 Z1961 98),Z6725,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u121 Z2960 121),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z1076,Z5536,Z1076,Z1076⟩,⟨Z2242,(R Z6886 u80 80),Z2242,Z2242⟩,Z3352,Z4972⟩,⟨⟨Z1461,Z5694,Z1461,Z1461⟩,⟨Z2482,(R (R Z7195 u75 75) u80 80),Z2482,Z2482⟩,Z3737,(R Z5097 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5105 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1485,Z5703,Z1485,Z1485⟩,⟨Z2501,(R Z7208 u75 75),Z2501,Z2501⟩,Z3760⟩,⟨⟨(R u71 Z326 71),(R (R Z5257 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u98 Z1758 98),Z5977,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2743,(R Z7577 u85 85),Z2743,Z2743⟩,Z4212⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u71 Z2007 71),(R Z6748 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨Z1086,Z5545,Z1086,Z1086⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6901 u75 75),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3375,Z4983⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z1565 15),Z5748,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u121 Z2550 121),(R Z7298 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3859⟩,⟨⟨(R Z436 u75 75),(R (R Z5302 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1823,(R Z6172 u75 75),Z1823,Z1823⟩,⟨(R u62 Z2792 62),(R (R Z7648 u28 28) u85 85),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4324⟩,⟨⟨(R u1 Z823 1),Z5431,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2061,Z6775,Z2061,Z2061⟩,(R u121 (R u107 Z3060 107) 121),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1182,(R (R Z5583 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u76 Z2286 76),(R Z6939 u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3521,Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5170 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1643,(R (R Z5782 u63 63) u127 127),Z1643,Z1643⟩,⟨Z2651,(R Z7357 u28 28),Z2651,Z2651⟩,(R Z4052 u84 84)⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),(R Z5334 u90 90),(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨Z1879,(R Z6300 u80 80),Z1879,Z1879⟩,(R u56 (R u52 Z2884 52) 56),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R Z913 u84 84),Z5471,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6806 u85 85),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3195 126),(R Z4915 u84 84)⟩,⟨⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,Z7016,Z2346,Z2346⟩,Z3589,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u65 Z1703 65),Z5848,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2673 52) 56),(R Z7454 u80 80),(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨Z652,(R Z5366 u90 90),Z652,Z652⟩,⟨Z1924,Z6581,Z1924,Z1924⟩,(R u121 Z2949 121),Z4524⟩,⟨⟨(R u52 Z977 52),Z5516,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u107 Z2217 107),(R Z6839 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u126 Z3303 126),Z4952⟩,⟨⟨Z1376,Z5661,Z1376,Z1376⟩,⟨(R u107 Z2438 107),Z7153,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3677,(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1498 u85 85),Z5713,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2506 u80 80),(R (R Z7231 u75 75) u85 85),(R Z2506 u80 80),(R Z2506 u80 80)⟩,Z3778⟩,⟨⟨(R u71 Z363 71),Z5264,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u98 Z1762 98),Z6001,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2770 u85 85),(R Z7588 u28 28),(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4248⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5413 u90 90),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u71 Z2016 71),(R Z6753 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z2992 121) 126),Z4660⟩,⟨⟨Z1095,Z5559,Z1095,Z1095⟩,⟨(R u107 Z2271 107),Z6919,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3454,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5144 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),Z5764,(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u52 Z2573 52),(R Z7303 u80 80),(R u52 Z2573 52),(R u52 Z2573 52)⟩,Z3864⟩,⟨⟨(R u76 Z467 76),(R Z5315 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1827,(R (R Z6188 u75 75) u85 85),Z1827,Z1827⟩,⟨(R u126 Z2815 126),(R Z7736 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4344⟩,⟨⟨(R u65 Z851 65),(R (R Z5442 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2077 u120 120),(R Z6782 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z3119 u116 116),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u56 Z1200 56),Z5591,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2313,(R Z6949 u28 28),Z2313,Z2313⟩,Z3534,Z5036⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5174 u84 84),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1655 u80 80),Z5821,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2659,(R Z7404 u80 80),Z2659,Z2659⟩,Z4074⟩,⟨⟨Z599,(R Z5341 u90 90),Z599,Z599⟩,⟨Z1898,(R Z6316 u80 80),Z1898,Z1898⟩,(R u56 (R u52 Z2897 52) 56),Z4448⟩,⟨⟨Z926,(R (R Z5487 u63 63) u127 127),Z926,Z926⟩,⟨(R u121 Z2128 121),Z6811,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1282 u90 90),Z5630,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2384 126),(R (R Z7038 u75 75) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3614,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z288,(R Z5204 u90 90),Z288,Z288⟩,⟨(R u98 Z1741 98),(R (R Z5856 u63 63) u127 127),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7490,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,(R Z4146 u84 84)⟩,⟨⟨Z663,(R (R (R Z5372 u63 63) u90 90) u127 127),Z663,Z663⟩,⟨(R Z1948 u46 46),Z6715,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u121 Z2953 121),Z4540⟩,⟨⟨(R u52 Z989 52),Z5522,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u107 Z2232 107),Z6864,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3326,Z4956⟩,⟨⟨(R Z1393 u75 75),(R (R Z5671 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2461,(R (R Z7176 u75 75) u85 85),Z2461,Z2461⟩,Z3712,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5121 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u126 Z1536 126),Z5734,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2518 57),(R (R Z7252 u28 28) u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨(R u71 Z370 71),Z5275,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1788 u3 3) u39 39),Z6059,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u62 Z2777 62),Z7613,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4276 u90 90)⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5419,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u71 Z2022 71),(R Z6759 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3020 57),Z4680⟩,⟨⟨Z1114,Z5566,Z1114,Z1114⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6923,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3470,Z4998⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5150 u84 84),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5770,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u98 Z2605 98),Z7316,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3874⟩,⟨⟨(R u76 Z479 76),(R Z5320 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u52 Z1838 52),(R Z6232 u75 75),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2825,(R Z7753 u28 28),Z2825,Z2825⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z875,Z5449,Z875,Z875⟩,⟨(R Z2081 u120 120),(R Z6789 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4906 u84 84)⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5598,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2320 u46 46),Z6970,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3564,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5179 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u1 Z1672 1),(R (R Z5831 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),(R (R (R Z7424 u28 28) u80 80) u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4084⟩,⟨⟨Z632,(R Z5350 u90 90),Z632,Z632⟩,⟨Z1905,(R Z6348 u80 80),Z1905,Z1905⟩,(R u57 Z2941 57),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5502 u63 63) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2159 u46 46),(R Z6818 u85 85),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3204 126),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z1312 u28 28),Z5639,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2391 126),Z7059,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3619,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z293,Z5233,Z293,Z293⟩,⟨(R u98 Z1749 98),(R (R Z5865 u63 63) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7503 u85 85),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,(R Z4164 u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5390 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u98 Z1955 98),(R Z6719 u85 85),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u121 Z2957 121),Z4576⟩,⟨⟨(R (R Z1047 u5 5) u23 23),Z5530,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z6874,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,Z3339,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u76 Z1439 76),Z5691,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7184 u75 75),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3729,(R Z5092 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5128 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1547 u90 90),Z5741,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2542 121),(R Z7273 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3829⟩,⟨⟨(R u65 Z421 65),Z5294,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u107 Z1805 107),Z6108,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7634 u85 85),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4300 u90 90)⟩,⟨⟨Z774,Z5426,Z774,Z774⟩,⟨(R u56 Z2042 56),Z6768,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u121 (R u107 Z3047 107) 121),Z4696⟩,⟨⟨(R Z1125 u85 85),Z5575,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z2280,(R Z6933 u80 80),Z2280,Z2280⟩,Z3501,Z5010⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5155 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1634,Z5775,Z1634,Z1634⟩,⟨(R u52 Z2619 52),(R (R Z7333 u28 28) u85 85),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3878⟩,⟨⟨(R u76 Z587 76),(R Z5327 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u98 Z1857 98),(R Z6245 u85 85),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2874 u87 87) u120 120),Z7822,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,Z4382⟩,⟨⟨Z897,Z5457,Z897,Z897⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4910 u84 84)⟩,⟨⟨(R u57 Z1239 57),Z5606,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z6988,Z2336,Z2336⟩,Z3570,Z5049⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5839,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u52 Z2669 52),(R (R Z7446 u28 28) u80 80),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4108⟩,⟨⟨(R Z647 u79 79),(R Z5356 u90 90),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1920,(R Z6495 u28 28),Z1920,Z1920⟩,(R u57 Z2945 57),Z4508⟩,⟨⟨Z971,Z5510,Z971,Z971⟩,⟨(R u98 Z2177 98),Z6830,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u126 Z3208 126),(R Z4946 u90 90)⟩,⟨⟨(R Z1363 u28 28),(R (R Z5646 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u15 Z2405 15),(R Z7073 u80 80),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3649,(R (R Z5076 u84 84) u90 90)⟩⟩,⟨⟨⟨Z298,Z5248,Z298,Z298⟩,⟨(R u98 Z1754 98),(R Z5964 u75 75),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2719,Z7518,Z2719,Z2719⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u98 Z1962 98),(R Z6731 u75 75),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u121 Z2961 121),Z4624⟩,⟨⟨Z1077,Z5540,Z1077,Z1077⟩,⟨Z2253,(R Z6889 u85 85),Z2253,Z2253⟩,Z3353,Z4973⟩,⟨⟨(R Z1469 u30 30),Z5696,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2485,(R (R Z7196 u75 75) u80 80),Z2485,Z2485⟩,Z3738,(R Z5098 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5108 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1495 u85 85),(R (R Z5704 u63 63) u127 127),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2502 u80 80),(R (R Z7217 u28 28) u75 75),(R Z2502 u80 80),(R Z2502 u80 80)⟩,Z3762⟩,⟨⟨(R u71 Z329 71),Z5258,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u98 Z1759 98),(R Z5984 u85 85),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2766,(R Z7578 u28 28),Z2766,Z2766⟩,Z4232⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5406 u90 90),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u71 Z2010 71),(R Z6750 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z1088,Z5546,Z1088,Z1088⟩,⟨(R Z2268 u12 12),(R Z6904 u75 75),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3378,Z4984⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5138 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1580,(R (R Z5749 u63 63) u127 127),Z1580,Z1580⟩,⟨(R u121 Z2551 121),(R Z7300 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3860⟩,⟨⟨Z440,Z5308,Z440,Z440⟩,⟨(R u52 Z1824 52),(R (R Z6176 u75 75) u80 80),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2803 126),(R Z7654 u85 85),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4328⟩,⟨⟨(R u65 Z840 65),Z5432,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2067,(R Z6779 u80 80),Z2067,Z2067⟩,Z3071,Z4716⟩,⟨⟨Z1193,(R (R Z5586 u63 63) u127 127),Z1193,Z1193⟩,⟨(R u76 Z2287 76),(R Z6941 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3524,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1650,(R (R Z5785 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2652,(R Z7358 u28 28),Z2652,Z2652⟩,Z4056⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),(R Z5338 u90 90),(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R Z6304 u80 80) u85 85),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,(R u56 Z2888 56),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5472 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6807,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3197 126),(R Z4916 u84 84)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5616 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2377 126),Z7021,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3591,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5193 u90 90),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u65 Z1704 65),(R (R Z5849 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2674 52),(R Z7469 u80 80),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4124 u84 84)⟩,⟨⟨Z653,(R Z5367 u90 90),Z653,Z653⟩,⟨Z1928,Z6585,Z1928,Z1928⟩,(R u121 Z2950 121),Z4528⟩,⟨⟨(R u52 Z980 52),Z5517,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u107 Z2220 107),(R Z6841 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3306 126),Z4953⟩,⟨⟨Z1378,(R (R Z5662 u63 63) u127 127),Z1378,Z1378⟩,⟨(R (R Z2451 u79 79) u127 127),Z7155,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3707,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5115 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1499 u85 85),Z5715,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2507,(R (R Z7232 u75 75) u85 85),Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u71 Z364 71),Z5266,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u98 Z1763 98),Z6004,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R Z2771 u85 85),(R Z7590 u28 28),(R Z2771 u85 85),(R Z2771 u85 85)⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u71 Z2018 71),(R (R Z6754 u28 28) u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2996 121) 126),Z4668⟩,⟨⟨(R Z1098 u30 30),Z5562,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6920 u85 85),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3455,Z4992⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5146 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z5767 u63 63) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R Z2585 u34 34),(R Z7308 u85 85),(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3866⟩,⟨⟨(R u76 Z470 76),(R Z5316 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u52 Z1828 52),(R Z6200 u75 75),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2816 126),(R Z7737 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4348⟩,⟨⟨(R u65 Z853 65),Z5443,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2078,(R (R Z6783 u28 28) u80 80),Z2078,Z2078⟩,Z3120,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),Z5592,(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R Z2316 u46 46),Z6955,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3545,Z5037⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5176 u84 84),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R Z1656 u80 80),(R (R Z5822 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2660 u116 116),(R Z7412 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4076⟩,⟨⟨Z609,(R Z5344 u90 90),Z609,Z609⟩,⟨Z1900,(R Z6322 u80 80),Z1900,Z1900⟩,(R (R u56 Z2902 56) u64 64),Z4452⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5492,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2136,Z6812,Z2136,Z2136⟩,(R u126 Z3201 126),(R Z4921 u90 90)⟩,⟨⟨Z1296,(R (R Z5631 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u126 Z2386 126),(R Z7046 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3615,(R Z5066 u84 84)⟩⟩,⟨⟨⟨Z289,(R Z5206 u90 90),Z289,Z289⟩,⟨(R u98 Z1743 98),Z5858,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7491 u28 28),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩,(R Z4148 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5375 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z6716 u80 80),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,(R u121 Z2954 121),Z4560⟩,⟨⟨Z1032,Z5525,Z1032,Z1032⟩,⟨(R u107 Z2236 107),Z6865,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3331,Z4959⟩,⟨⟨(R u76 Z1426 76),Z5680,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2463,(R (R Z7178 u28 28) u75 75),Z2463,Z2463⟩,Z3713,(R Z5088 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5122 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u126 Z1541 126),Z5736,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R (R Z7254 u28 28) u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨(R Z386 u80 80),(R (R Z5276 u63 63) u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u107 Z1793 107),(R Z6063 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u62 Z2780 62),Z7617,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4284 u90 90)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5421,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u71 Z2023 71),(R Z6764 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57),Z4688⟩,⟨⟨Z1118,Z5570,Z1118,Z1118⟩,⟨(R u107 Z2276 107),Z6925,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3471,Z5000⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5151 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5772,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2608 u116 116),(R Z7322 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3875⟩,⟨⟨(R u76 Z481 76),(R Z5321 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u98 Z1845 98),(R Z6236 u80 80),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u56 Z2826 56),(R Z7760 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z877,Z5450,Z877,Z877⟩,⟨(R Z2082 u120 120),Z6793,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4907 u84 84)⟩,⟨⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5602,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2323,(R (R Z6972 u28 28) u85 85),Z2323,Z2323⟩,Z3566,Z5043⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5181 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5833,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2664 u116 116),(R (R Z7427 u80 80) u85 85),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4092⟩,⟨⟨Z635,(R (R (R Z5351 u63 63) u90 90) u127 127),Z635,Z635⟩,⟨Z1911,Z6352,Z1911,Z1911⟩,(R u57 Z2942 57),Z4492⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5505 u63 63) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z2161 u34 34) u46 46),(R Z6820 u85 85),(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,(R u126 Z3205 126),(R Z4937 u90 90)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z5641,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z7063,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨Z294,Z5241,Z294,Z294⟩,⟨(R u98 Z1750 98),(R (R Z5868 u63 63) u127 127),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u56 (R u52 Z2684 52) 56),(R Z7508 u85 85),(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩,(R Z4168 u84 84)⟩,⟨⟨Z683,(R Z5392 u90 90),Z683,Z683⟩,⟨(R u98 Z1956 98),Z6720,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u121 Z2958 121),Z4582⟩,⟨⟨(R Z1048 u5 5),(R (R Z5531 u63 63) u127 127),(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z6877,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,Z3341,Z4966⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z5692 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7185 u75 75),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3733,(R Z5095 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5132 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1553,(R (R Z5742 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R Z7274 u75 75),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3830⟩,⟨⟨(R u65 Z422 65),(R (R Z5297 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u107 Z1808 107),Z6127,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7636 u85 85),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4308 u90 90)⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z5427,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u56 Z2044 56),(R Z6769 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 Z3048 121),Z4702⟩,⟨⟨(R Z1126 u85 85),(R (R Z5576 u63 63) u127 127),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u76 Z2281 76),(R (R Z6934 u80 80) u85 85),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3503,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨(R u52 Z2620 52),(R Z7339 u85 85),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3879⟩,⟨⟨(R u76 Z588 76),(R Z5328 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u98 Z1859 98),Z6252,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),Z7823,(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,Z4384⟩,⟨⟨Z909,Z5462,Z909,Z909⟩,⟨(R u121 Z2115 121),Z6797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4911 u84 84)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z6992 u28 28),Z2342,Z2342⟩,Z3572,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5186 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨(R u65 Z1698 65),(R (R Z5842 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2670 52),(R (R Z7447 u28 28) u80 80),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z4114⟩,⟨⟨(R Z649 u79 79),(R Z5358 u90 90),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1921,(R Z6536 u28 28),Z1921,Z1921⟩,(R u57 Z2946 57),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z973,Z5511,Z973,Z973⟩,⟨(R u98 Z2180 98),Z6832,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u126 Z3209 126),(R Z4947 u90 90)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5649 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),(R Z7077 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3661,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5251,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u98 Z1755 98),Z5968,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2729,Z7535,Z2729,Z2729⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z701 u80 80),(R Z5397 u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u98 Z1963 98),Z6735,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u121 Z2962 121),Z4628⟩,⟨⟨Z1079,(R (R Z5541 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2254,(R Z6891 u28 28),Z2254,Z2254⟩,Z3355,Z4977⟩,⟨⟨(R Z1470 u30 30),(R (R Z5697 u63 63) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2488,(R (R Z7198 u75 75) u80 80),Z2488,Z2488⟩,Z3739,(R Z5100 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24061 ok24061)
