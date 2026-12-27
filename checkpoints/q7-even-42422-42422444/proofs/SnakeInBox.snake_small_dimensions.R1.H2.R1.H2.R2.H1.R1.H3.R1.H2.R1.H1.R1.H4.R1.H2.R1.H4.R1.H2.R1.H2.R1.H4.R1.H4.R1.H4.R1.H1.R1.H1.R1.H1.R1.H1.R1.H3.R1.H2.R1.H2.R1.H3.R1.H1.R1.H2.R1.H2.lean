import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39489 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3318163) (lf 972874287541518372) (lf 90117)) (node (lf 15100813457) (lf 9150449837458353291292) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 128658296356966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1062978719843958954) (lf 738675003700232200) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1155085) (lf 9060401163) (lf 7674737344151785357360) (lf 1155085)) (node (lf 1417261) (lf 14630469672) (lf 1417261) (lf 1417261)) (node (lf 1531274456545771540) (lf 9150621011627589025888) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8121147495) (lf 999913472794427400) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 900825483422728203) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 9150539918246993887276) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869853) (lf 1103490770423824406) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 8191264172823892541452) (lf 3293449) (lf 3293449))) (node (node (lf 51129505521685) (lf 1117009263874179083) (lf 51129505521685) (lf 51129505521685)) (node (lf 97322144410151951708749891) (lf 13422477384) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181492323) (lf 134702926594110) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 8191237156723686408214) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3457383) (lf 999917875538673700) (lf 1335431)) (node (lf 12013887651) (lf 954848889621086236) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 1008922871475208276) (lf 7449731147) (lf 7449731147)) (node (lf 13503584176538181550126) (lf 101166075904008) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647185) (lf 85767678558219) (lf 936857586492899398) (lf 647185)) (node (lf 97318390243469) (lf 123151745466408) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 134700106678280) (lf 52232641470535) (lf 52232641470535)) (node (lf 25233924214) (lf 7674512144379207122956) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537312403) (lf 13422911560) (lf 10537312403) (lf 10537312403)) (node (lf 12819259547) (lf 8634085127377715462188) (lf 12819259547) (lf 12819259547)) (node (lf 53332690001951) (lf 134704671227936) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925))) (node (node (lf 990879889489084564) (lf 1117012563415990362) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042021381) (lf 1053952271081717832) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603340847750594596) (lf 936856482887630916) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3473779) (lf 7305793449980110340134) (lf 4630618117)) (node (lf 11074289796) (lf 1116978477548732444) (lf 11074289796) (lf 11074289796)) (node (lf 53331750412361) (lf 1144034160575987798) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040960209) (lf 118758664650760) (lf 16040960209) (lf 16040960209))) (node (node (lf 1695883) (lf 109960491499560) (lf 972891881472655422) (lf 1695883)) (node (lf 7449468967) (lf 128649974808616) (lf 7449468967) (lf 7449468967)) (node (lf 15101272265) (lf 16443441160) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 7674566187574735667212) (lf 2089087) (lf 2089087))) (node (node (lf 12416376981) (lf 1144024264971190283) (lf 12416376981) (lf 12416376981)) (node (lf 11732696719620923834398) (lf 8486403099391829803072) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1144037465621479582) (lf 1103503965503078436) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3473693) (lf 999900282278887444) (lf 3473693) (lf 3473693))) (node (node (lf 10805829787) (lf 136347495727115) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 9150639012831959007304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 1103503968455868496) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 7674593220167616217120) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1368199) (lf 3441021) (lf 891813892698193962) (lf 1368199)) (node (lf 22542605918217) (lf 1144008871808172072) (lf 22542605918217) (lf 22542605918217)) (node (lf 5704933443) (lf 8634085152666482901082) (lf 5704933443) (lf 5704933443)) (node (lf 1666398940256026706) (lf 891817184522125320) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 3288604689) (lf 126452897726504) (lf 1071975471858434118) (lf 3288604689)) (node (lf 35737416622121) (lf 8633977040986658373676) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610379350219) (lf 1103503963892465676) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 7305703363693911605260) (lf 3162371) (lf 3162371))) (node (node (lf 10404098780955983101962) (lf 15704342539) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 105559827857472) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 1103512761730449446) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457321) (lf 972867689532129302) (lf 3457321) (lf 3457321))) (node (node (lf 10625756950164884652048) (lf 85768618180636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1477224663142154248) (lf 17046683734) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 61030076801099) (lf 101165002031112) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391829) (lf 7674737335355692335136) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 936849888569327652) (lf 286731)) (node (lf 1335331) (lf 8265042150715703230492) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 139653681234026) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742765) (lf 882790193923571720) (lf 7315742765) (lf 7315742765))) (node (node (lf 9887652990688889487364) (lf 85770966990876) (lf 8191291214212866113584) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 15704342568) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 9372063005305799114848) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523800663) (lf 5534689831825006821388) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013723795) (lf 954868679756480523) (lf 12013723795) (lf 12013723795)) (node (lf 2523156) (lf 94564711579692) (lf 2523156) (lf 2523156)) (node (lf 15101305051) (lf 1103512760656707606) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 999917873928060940) (lf 3244301) (lf 3244301))) (node (node (lf 10478164980977407000588) (lf 123154362794070) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 126457259802696) (lf 15235326147) (lf 15235326147)) (node (lf 7181459491) (lf 134704134553680) (lf 7181459491) (lf 7181459491)) (node (lf 3424565) (lf 972891878788300822) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3457387) (lf 7674638259462424887334) (lf 1597579)) (node (lf 2751766563) (lf 1008892084881113116) (lf 2751766563) (lf 2751766563)) (node (lf 14027448523) (lf 1053958868151599188) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 118758261948424) (lf 16040943823) (lf 16040943823))) (node (node (lf 385031) (lf 1035913685262712860) (lf 936859785516154954) (lf 385031)) (node (lf 1062946280693907596) (lf 136347495612456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65427317907479) (lf 134701180551176) (lf 65427317907479) (lf 65427317907479)) (node (lf 1121531563521802424) (lf 7305586270103599759372) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295474325) (lf 981894678989979720) (lf 14295474325) (lf 14295474325)) (node (lf 12752142490) (lf 1116987273641754668) (lf 12752142490) (lf 12752142490)) (node (lf 69825364418639) (lf 1103475378200330276) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 972867689397911572) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 123154362826848) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 8486484168583169130568) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 1103512763743715396) (lf 1892455) (lf 1892455)) (node (lf 3506497) (lf 891813891624452122) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 7674737338654227218470) (lf 10000375941)) (node (lf 3154452519) (lf 9371999917527620468764) (lf 3154452519) (lf 3154452519)) (node (lf 1513262256791076880) (lf 1144037459110920278) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16040730801) (lf 909823886718533640) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433759) (lf 116553870016523) (lf 7674755369545411149892) (lf 1433759)) (node (lf 12819243183) (lf 1117021358502264872) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1103466580496564236) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 972867688861040652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14564139159) (lf 704523) (lf 14564139159) (lf 14564139159)) (node (lf 140200686117039) (lf 12885606464) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 101166210834470) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 972885281584218132) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 1117021358502264839) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 123159530176596) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16577781927) (lf 134706148081774) (lf 16577781927) (lf 16577781927)) (node (lf 3195211) (lf 828759099197227040) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 972886382572257322) (lf 79791760605864921497911300)) (node (lf 1333088032240467976) (lf 1035933474257109032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107586627) (lf 1053962166686482522) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 891820483057057800) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 136347495235595) (lf 999917878491463760) (lf 11879456909)) (node (lf 35737416572945) (lf 123156845821996) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610245066955) (lf 1103475377126588436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 891813890684928012) (lf 3260675) (lf 3260675))) (node (node (lf 10537361555) (lf 16643981323) (lf 10537361555) (lf 10537361555)) (node (lf 106115624272032) (lf 8634058116775067467840) (lf 106115624272032) (lf 106115624272032)) (node (lf 123709890896033) (lf 1103489672254357546) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244331) (lf 8191102048734865047574) (lf 3244331) (lf 3244331))) (node (node (lf 106113677910173) (lf 1144000075715117084) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490512069) (lf 128657491050586) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133265261609002) (lf 936830091722391560) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539285) (lf 972891879459389472) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7305793448880598712356) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 10469687324) (lf 6644097059) (lf 6644097059)) (node (lf 8634058124478159274122) (lf 116554944135252) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941677) (lf 747685501624123400) (lf 1941677) (lf 1941677))) (node (node (lf 95118293049477) (lf 900805696441352220) (lf 118760007991358) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 981901273039798312) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510599237781) (lf 1144042956669141092) (lf 121510599237781) (lf 121510599237781)) (node (lf 974935) (lf 6124985642184786214924) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 981890277923356683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986274327) (lf 8265123224305089069100) (lf 7986274327) (lf 7986274327)) (node (lf 15101304989) (lf 1103472079396962336) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 828747003763834900) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682651) (lf 128649974693899) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161633475) (lf 8043735289215570313288) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 134706147819630) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 7305631313796454940698) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 981870487385358364) (lf 6778331173) (lf 6778331173)) (node (lf 13893198023) (lf 9371981933915436531796) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 882796790993436680) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 1144000076319801372) (lf 1071971072872398928) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1035947767908483112) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 134701985955848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007725) (lf 7305604284502109274124) (lf 1007725) (lf 1007725))) (node (node (lf 1237015) (lf 1008916274136809483) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 9150638997438796218412) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 1103486373316771876) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 972868788909555732) (lf 3162395) (lf 3162395))) (node (node (lf 6375612447) (lf 1053965467167572064) (lf 6375612447) (lf 6375612447)) (node (lf 116561655931012) (lf 1008916274405441608) (lf 116561655931012) (lf 116561655931012)) (node (lf 61029808136231) (lf 1103503967784779846) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 7674737332057157451802) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 972891879862042662) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 11543085096) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15101206729) (lf 139646433263702) (lf 15101206729) (lf 15101206729)) (node (lf 1712305) (lf 107764488110088) (lf 1712305) (lf 1712305))) (node (node (lf 1187857) (lf 119856096297000) (lf 999917877686157380) (lf 1187857)) (node (lf 16040452267) (lf 864785693166534700) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1103475376589717516) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388927) (lf 7674593209172499939340) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14564139169) (lf 14630871130) (lf 14564139169) (lf 14564139169)) (node (lf 1144019871287591070) (lf 126456722931776) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457348640) (lf 1103490771497566246) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326241) (lf 8191246162823429537812) (lf 3326241) (lf 3326241))) (node (node (lf 14966579351) (lf 774704900767809564) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 136353669906516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040039) (lf 720652908340805640) (lf 2040039) (lf 2040039)) (node (lf 3178833) (lf 936849888300892192) (lf 3178833) (lf 3178833)))) (node (node (node (lf 106507) (lf 3473791) (lf 891813893100847152) (lf 106507)) (node (lf 90068884478223274941366282) (lf 954873077803057192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 9150639022727563657306) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 999906875724562440) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 11543085067) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681310224) (lf 136350985551916) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 999920078253867210) (lf 1103496267847827476) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3350935) (lf 7674701295563557027852) (lf 3350935) (lf 3350935))) (node (node (lf 14698143899) (lf 116557292945492) (lf 14698143899) (lf 14698143899)) (node (lf 1597507) (lf 1053947873035321408) (lf 1597507) (lf 1597507)) (node (lf 1013431976714698912) (lf 134702523875376) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391789) (lf 891813891356016662) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454623) (lf 9150359765465805717532) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013061) (lf 126458870415456) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407546245291) (lf 720658405899026440) (lf 131407546245291) (lf 131407546245291)) (node (lf 3490135) (lf 972868789983297572) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3506533) (lf 7674737337554715590692) (lf 1335429)) (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 8486484175180238897236) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 891800691847462920) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 774704907479523466) (lf 954848888546885639) (lf 118760410644548) (lf 774704907479523466)) (node (lf 11068532859376786243596) (lf 1053958868151468072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406036) (lf 9372063010803357253738) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139654621749478) (lf 7010429357724455305228) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1946329093) (lf 1116998269764829248) (lf 1946329093) (lf 1946329093)) (node (lf 170432221462550) (lf 9150566939844758159404) (lf 170432221462550) (lf 170432221462550)) (node (lf 53332690034775) (lf 134702523744288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 972862191839690772) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 1008926169741606923) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734143692867) (lf 9150539933640156676168) (lf 46734143692867) (lf 46734143692867)) (node (lf 59930162520101) (lf 1103512763341062206) (lf 59930162520101) (lf 59930162520101)) (node (lf 3522871) (lf 6125057707475405668378) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 999900283486847014) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 8486511165991677591580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 1008926169741606998) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485263) (lf 999890383049900040) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433745) (lf 94567328481320) (lf 7674737351848366751806) (lf 1433745)) (node (lf 3154468903) (lf 1035951066443415592) (lf 3154468903) (lf 3154468903)) (node (lf 136903762026697) (lf 134703462531080) (lf 136903762026697) (lf 136903762026697)) (node (lf 2007277) (lf 828750301761896460) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 1053952273028038728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823350956079) (lf 7822320312737077985344) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 1103492970386636836) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326235) (lf 972874286467776532) (lf 3326235) (lf 3326235))) (node (node (lf 4228112407) (lf 1144037459110920203) (lf 4228112407) (lf 4228112407)) (node (lf 47834058006599) (lf 1053952271081832520) (lf 47834058006599) (lf 47834058006599)) (node (lf 13208400242012120989734) (lf 118760812798026) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227975) (lf 7305649331493499338784) (lf 3227975) (lf 3227975)))) (node (node (node (lf 188423) (lf 3219847) (lf 828759099868315690) (lf 188423)) (node (lf 126455045701766) (lf 1008900880973791272) (lf 126455045701766) (lf 126455045701766)) (node (lf 1008921229322158224) (lf 1144042956669141078) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974931) (lf 14497021960) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 9060515880) (lf 972891882009526342) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 900814489246040108) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825608357357895706) (lf 1103490769752735756) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271870) (lf 7453250294686092181516) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 118759605059732) (lf 1106020) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926223028256) (lf 8265096213702441074752) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 936839990213214246) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 999917874464931860) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293663) (lf 954848888546983964) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453641) (lf 819286) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644882632) (lf 118756651139080) (lf 16644882632) (lf 16644882632)) (node (lf 3293521) (lf 7305793446681575456800) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1155211) (lf 9060024331) (lf 7305793455477668479024) (lf 1155211)) (node (lf 15772000427) (lf 1035937872303685672) (lf 15772000427) (lf 15772000427)) (node (lf 1744981) (lf 1053965465221365856) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 118760543928328) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 1053936877918584839) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 8265096202707324796972) (lf 106114751766673) (lf 106114751766673)) (node (lf 999919527894007962) (lf 1103473178237517846) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 7674737324360576057356) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 116557293060180) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 9371981922920320254016) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1103496269726875696) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 972881983183503382) (lf 3522861) (lf 3522861))) (node (node (lf 106113677893777) (lf 8265006121918684200988) (lf 106113677893777) (lf 106113677893777)) (node (lf 972891882211819716) (lf 15435874404) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 129207851638955) (lf 936831191234035720) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473755) (lf 828759099465662500) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 855785095276511268) (lf 155653)) (node (lf 15101075617) (lf 109961632350236) (lf 15101075617) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 136354877866086) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 747682203089190920) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 24740957921293) (lf 123154362793995) (lf 972886382974910512) (lf 24740957921293)) (node (lf 26941055131685) (lf 15033172008) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544200348022960848916) (lf 9371981940512506298464) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147479) (lf 1071971067906097160) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 9371900847131911159852) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 1103496267982045206) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 8781559983183671934988) (lf 3326217) (lf 3326217))) (node (node (lf 10477894764999764770828) (lf 1144030862645379156) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 119860189937736) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 134703329247300) (lf 6913024067) (lf 6913024067)) (node (lf 3326257) (lf 7674737329858134196246) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597575) (lf 3359083) (lf 1071975469576732708) (lf 1597575)) (node (lf 15235113123) (lf 8486457122796149047324) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 8634085149367948017748) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 891802890870751240) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 253963) (lf 981870486713761803) (lf 118760544862278) (lf 253963)) (node (lf 130303739076749) (lf 6711590952) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641470487) (lf 134700240912392) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130777) (lf 972858892767887372) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295408787) (lf 954873081225707592) (lf 14295408787) (lf 14295408787)) (node (lf 12819194011) (lf 9150593961442522431532) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701903) (lf 118757994225696) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277077) (lf 972865490374623252) (lf 3277077) (lf 3277077))) (node (node (lf 990879889489084556) (lf 1117012562409111563) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953868501719538221060) (lf 1144024264971305032) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1603336999258325028) (lf 134704671522884) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3506547) (lf 7674728331454972461094) (lf 2483200005)) (node (lf 94569074278532) (lf 1144000075715608604) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750363153) (lf 123152013983830) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960177) (lf 101166881308680) (lf 16040960177) (lf 16040960177))) (node (node (lf 1302663) (lf 1105960) (lf 999917877283504190) (lf 1302663)) (node (lf 7449600047) (lf 136347495727144) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 134705073340424) (lf 16711950553) (lf 16711950553)) (node (lf 69826975227999) (lf 972865489837752332) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14563860629) (lf 14228185172) (lf 14563860629) (lf 14563860629)) (node (lf 12953575599) (lf 8633977051981774651456) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 1103512761596231716) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490077) (lf 7674701299961603538964) (lf 3490077) (lf 3490077))) (node (node (lf 10805829783) (lf 139647037456484) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 9371999941716876279880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 1103512764549021776) (lf 16040911047) (lf 16040911047)) (node (lf 3424585) (lf 972868789714862112) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1630343) (lf 3473789) (lf 936849888971980842) (lf 1630343)) (node (lf 26940786663433) (lf 900825483422728232) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107619411) (lf 9150593986731289870426) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 936853181466918920) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 126453166161960) (lf 8781650087062056714310) (lf 5436088337)) (node (lf 35737416605737) (lf 116559775957036) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610379350171) (lf 1103512759985618956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 15704612970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 1053947873035206720) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 1071947979034574886) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522857) (lf 828753600967917590) (lf 3522857) (lf 3522857))) (node (node (lf 87046201075363972919820304) (lf 1035913683047612444) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1477224663142137864) (lf 123159932829786) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076604459) (lf 855765297221763080) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424597) (lf 972886381901168672) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 118759605174308) (lf 548875)) (node (lf 2617548835) (lf 900805694092541980) (lf 2617548835) (lf 2617548835)) (node (lf 1053955576127045770) (lf 139654620758136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315693613) (lf 891797393312530440) (lf 7315693613) (lf 7315693613))) (node (node (lf 86321394720901) (lf 85764591550475) (lf 999917876343980080) (lf 86321394720901)) (node (lf 59926672416805) (lf 16643981352) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 1117019159478976612) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040503) (lf 5682263784414951669772) (lf 1040503) (lf 1040503))) (node (node (lf 14161207443) (lf 105562176667712) (lf 14161207443) (lf 14161207443)) (node (lf 20669825044) (lf 1053936877918928940) (lf 20669825044) (lf 20669825044)) (node (lf 14832853205) (lf 1103472078994309146) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 8781650055176219508748) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875768844) (lf 123151745466379) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13624729795) (lf 128656283091016) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 16443441336) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 999917874599149590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1335443) (lf 3506539) (lf 972874287675736102) (lf 1335443)) (node (lf 6778298403) (lf 85768618557468) (lf 6778298403) (lf 6778298403)) (node (lf 14027448519) (lf 1117009263874310228) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 765703198936973320) (lf 16040943791) (lf 16040943791))) (node (node (lf 385055) (lf 1053928081825431563) (lf 1071967774337515594) (lf 385055)) (node (lf 1062944631225090188) (lf 139646433148968) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 90168208162824) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 6272586616372495335436) (lf 1040507) (lf 1040507))) (node (node (lf 14295408773) (lf 981894675969933323) (lf 14295408773) (lf 14295408773)) (node (lf 12752076954) (lf 1144008871808630828) (lf 12752076954) (lf 12752076954)) (node (lf 105784551419033653416149022) (lf 1103478676735262756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 828753600833699860) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 123152013983755) (lf 2214846491) (lf 2214846491)) (node (lf 109964384813188) (lf 8634058121173113978952) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808365639) (lf 1103496271203270726) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 936849887898239002) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 972886382303821862) (lf 11074117765)) (node (lf 6912548903) (lf 9372062967922403770396) (lf 6912548903) (lf 6912548903)) (node (lf 12396644407632502259728) (lf 126450683117654) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941713) (lf 936845484885409800) (lf 1941713) (lf 1941713))) (node (node (lf 1695903) (lf 9060401192) (lf 972891881875308612) (lf 1695903)) (node (lf 16040468655) (lf 1144042956669141032) (lf 16040468655) (lf 16040468655)) (node (lf 52233044189267) (lf 1103469879031496716) (lf 52233044189267) (lf 52233044189267)) (node (lf 14093884496544902398014) (lf 828753600296828940) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416458901) (lf 14630469639) (lf 12416458901) (lf 12416458901)) (node (lf 140200686117023) (lf 119859653066816) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051105) (lf 855775196920397862) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211553) (lf 8191237155624174780436) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 1117021359509012586) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 14227898452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 130856380227694) (lf 15503777959) (lf 15503777959)) (node (lf 3244363) (lf 7231916398394055458848) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 8781541985277836836906) (lf 9740205152082650513412)) (node (lf 1333091880732491784) (lf 1053947873035026472) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 102157552558725185994768402) (lf 1117012562409193562) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 909834881834975240) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 136348770959400) (lf 1071975472529522768) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 11543543852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610245066907) (lf 134702523645972) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 118759604977676) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 16644137080) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624206496) (lf 1008911876358930496) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 1103490771766001706) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309867) (lf 7305703369191469744150) (lf 3309867) (lf 3309867))) (node (node (lf 123705863954589) (lf 94568469331996) (lf 123705863954589) (lf 123705863954589)) (node (lf 119311039013063) (lf 136354072559706) (lf 119311039013063) (lf 119311039013063)) (node (lf 109412288176133265261412394) (lf 118757188075528) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359063) (lf 999917875270238240) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3391845) (lf 7674728330355460833316) (lf 1106053)) (node (lf 11208532131) (lf 119857237147676) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1117009263874195540) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 765699900402040840) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 900805692213133323) (lf 891820490707484740) (lf 6346382602072256233604)) (node (lf 11068532859376786292772) (lf 1008922871206674472) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311307415701) (lf 1144050653250650212) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114800375) (lf 6272559594774731063308) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1220629) (lf 1220629)) (node (lf 170428463366166) (lf 981879283478380588) (lf 170428463366166) (lf 170428463366166)) (node (lf 14832803997) (lf 1103473178908606496) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 7231817312605183361044) (lf 3211535) (lf 3211535))) (node (node (lf 86322065875085) (lf 136348502523990) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 8265096218100487585864) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 1103490773108179006) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 7453205266386399789082) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3285391) (lf 909828290939273254) (lf 1089541)) (node (lf 3020201989) (lf 8486484144393913319452) (lf 3020201989) (lf 3020201989)) (node (lf 14966972619) (lf 9150639019429028773972) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 891803990382395400) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187979) (lf 1144000075715018763) (lf 122060287705182) (lf 1187979)) (node (lf 3288719399) (lf 1117012562409111592) (lf 3288719399) (lf 3288719399)) (node (lf 123709622493385) (lf 16443179016) (lf 123709622493385) (lf 123709622493385)) (node (lf 1007709) (lf 7453178237092054122508) (lf 1007709) (lf 1007709))) (node (node (lf 47830836371475) (lf 109960223293512) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592303) (lf 9371999926323713490988) (lf 4362592303) (lf 4362592303)) (node (lf 123710025195679) (lf 1103489671851704356) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 8191102047635353419796) (lf 3195163) (lf 3195163))) (node (node (lf 2080595991) (lf 1117015861950873696) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 8634085142770878251080) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 1103512763877933126) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3227973) (lf 8191246166121964421146) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 8191291208715307974694) (lf 13221798021)) (node (lf 127005338427555) (lf 954857684640038952) (lf 127005338427555) (lf 127005338427555)) (node (lf 123709085524113) (lf 1053968763756265558) (lf 123709085524113) (lf 123709085524113)) (node (lf 130857723101360) (lf 108863999754248) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1140957193) (lf 123154362794024) (lf 1071975471724216388) (lf 1140957193)) (node (lf 12819226791) (lf 8633941012189639344172) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 1103478675124649996) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310257855) (lf 8191102043237306908684) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 101165808402580) (lf 15033491552) (lf 101165808402580) (lf 101165808402580)) (node (lf 1581121) (lf 128655746220096) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 891803993939427366) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309861) (lf 972891878654083092) (lf 3309861) (lf 3309861))) (node (node (lf 14966841503) (lf 864776894657396764) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 139652204838996) (lf 1646665) (lf 1646665)) (node (lf 1892553) (lf 882782497342062600) (lf 1892553) (lf 1892553)) (node (lf 3211601) (lf 7231979448788838760480) (lf 3211601) (lf 3211601)))) (node (node (node (lf 221195) (lf 3506559) (lf 936849889374634032) (lf 221195)) (node (lf 10994736874783047434250) (lf 981894675969933352) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14698569923) (lf 9371999951612480929882) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 1071964470836232200) (lf 1859763) (lf 1859763))) (node (node (lf 936845490254913676) (lf 94564711235591) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 106114751783085) (lf 139649520484396) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867162) (lf 134704671129620) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3449251) (lf 7305793435686459179020) (lf 3449251) (lf 3449251))) (node (node (lf 14698111123) (lf 116554004594699) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 1116998268758032448) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 1103489672657010736) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440941) (lf 936849887629803542) (lf 3440941) (lf 3440941))) (node (node (lf 10805813393) (lf 105563585773596) (lf 10805813393) (lf 10805813393)) (node (lf 14027399365) (lf 128657893703776) (lf 14027399365) (lf 14027399365)) (node (lf 130307900137643) (lf 101165136265224) (lf 130307900137643) (lf 130307900137643)) (node (lf 3359067) (lf 8191102056431446442020) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 972886382169604132) (lf 1597573)) (node (lf 11476983971) (lf 128653330300956) (lf 11476983971) (lf 11476983971)) (node (lf 7449747535) (lf 8634058127770183745620) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 909815090625380360) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774704907278172292) (lf 954848891969896476) (lf 999906881764573252) (lf 774704907278172292)) (node (lf 97318390292645) (lf 1117009263874179112) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 16443179131) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 5704491029) (lf 1144019867529101376) (lf 5704491029) (lf 5704491029)) (node (lf 16711688377) (lf 9371927868729675431980) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 1103489671583268896) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 828750302298767380) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 1035947770123173978) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530236715075) (lf 981894675970048072) (lf 55530236715075) (lf 55530236715075)) (node (lf 55531981545509) (lf 1103490773510832196) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162431) (lf 6493992588950267789338) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 1071957877524906022) (lf 4630585349)) (node (lf 94569074278532) (lf 9150593952646429409308) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040845519) (lf 119853479051350) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 882798990016725000) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695889) (lf 105557411561483) (lf 972886383914434622) (lf 1695889)) (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 14564368585) (lf 108859906113544) (lf 14564368585) (lf 14564368585)) (node (lf 2007261) (lf 7231844329804901122060) (lf 2007261) (lf 2007261))) (node (node (lf 10671546515) (lf 1053952273296474184) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 900825484362317888) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202699612319) (lf 1103496268921569316) (lf 140202699612319) (lf 140202699612319)) (node (lf 3375389) (lf 882806691967041556) (lf 3375389) (lf 3375389))) (node (node (lf 6375596055) (lf 126452897726564) (lf 6375596055) (lf 6375596055)) (node (lf 56630687899719) (lf 1117002666804543560) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911075) (lf 1103503968053215306) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 828753601639006240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 3375485) (lf 7305703380186586021930) (lf 319495)) (node (lf 126455515504774) (lf 1035922479140667432) (lf 126455515504774) (lf 126455515504774)) (node (lf 1728595) (lf 1144050653250650198) (lf 1728595) (lf 1728595)) (node (lf 1007715) (lf 122058139484168) (lf 1007715) (lf 1007715))) (node (node (lf 2214731785) (lf 6711214091) (lf 8191291226307494019142) (lf 2214731785)) (node (lf 1450033) (lf 8265042159511796252716) (lf 1450033) (lf 1450033)) (node (lf 104576584816600607743361050) (lf 891789700288266252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243140798) (lf 972870987395973132) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 118759605141654) (lf 819211) (lf 118759605141654) (lf 118759605141654)) (node (lf 1441187619047604256) (lf 954868680830386240) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212113) (lf 134704671277094) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 7305631311597431685142) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 85767678656540) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 15435874390) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 675621309442588680) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 7674728328156437577760) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1269899) (lf 105562176487435) (lf 7674728336952530599984) (lf 1269899)) (node (lf 15772016811) (lf 1053952271081603112) (lf 15772016811) (lf 15772016811)) (node (lf 51132995625029) (lf 1117015860944076896) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007253) (lf 999907975236206600) (lf 2007253) (lf 2007253))) (node (node (lf 5570207763) (lf 1053936877918584843) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 954857685714108460) (lf 12953460909) (lf 12953460909)) (node (lf 1810525) (lf 1103478675795738646) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 972886380558991372) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 116554944118795) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 9150639008433912496192) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 134704671359024) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 8191210135125922136086) (lf 3178801) (lf 3178801))) (node (node (lf 123705863938193) (lf 864776897073512476) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 15704342628) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690250) (lf 118757322309640) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3490139) (lf 7231916400593078714404) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 882806693040783396) (lf 286725)) (node (lf 123708011454609) (lf 7822320292945868685340) (lf 123708011454609) (lf 123708011454609)) (node (lf 129207314800843) (lf 139653412798566) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941613) (lf 792718200033984520) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 136348502523915) (lf 8191246178216592326704) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 819240) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531274456545656852) (lf 9150639026026098540640) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 991351) (lf 122060286967816) (lf 991351) (lf 991351))) (node (node (lf 12013707411) (lf 12885426187) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 981879282807259180) (lf 1466515) (lf 1466515)) (node (lf 6510321693) (lf 134704671146006) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 8191291194421656813580) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875818004) (lf 1144030862041055243) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624713411) (lf 123158724870216) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 134703463465030) (lf 6913024035) (lf 6913024035)) (node (lf 3375413) (lf 972886381230080022) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1204363) (lf 3391851) (lf 828755801064947750) (lf 1204363)) (node (lf 8338730055520019054755) (lf 9371900838335818137628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 909817289648668680) (lf 16040943847) (lf 16040943847))) (node (node (lf 385035) (lf 1008892087498440732) (lf 999907981276201030) (lf 385035)) (node (lf 792728653582860428) (lf 126450683002920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 47834326425623) (lf 82471626653704) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 8191020978444014092300) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670547) (lf 109960223178824) (lf 117108525670547) (lf 117108525670547)) (node (lf 12013887643) (lf 1035922479141126188) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701855) (lf 1103503965234642976) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162391) (lf 828752501322055700) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 1144034161180262490) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 8265123239698251857992) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134568224772871192612) (lf 118760410144836) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 7453277323980437848090) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 972885282792177702) (lf 4630683653)) (node (lf 11544076420) (lf 9371981903129110954012) (lf 11544076420) (lf 11544076420)) (node (lf 12396644407632502259728) (lf 1053965465221333078) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958097) (lf 882802288551657480) (lf 1958097) (lf 1958097))) (node (node (lf 1433735) (lf 327691) (lf 972886384317087812) (lf 1433735)) (node (lf 11879702699) (lf 139646433263656) (lf 11879702699) (lf 11879702699)) (node (lf 16711885001) (lf 134706147213320) (lf 16711885001) (lf 16711885001)) (node (lf 69826438225983) (lf 828752500785184780) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458903) (lf 14227767307) (lf 12416458903) (lf 12416458903)) (node (lf 12953575583) (lf 9371846814931498893376) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621381278) (lf 1103478676869480486) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522845) (lf 7305793440084505690132) (lf 3522845) (lf 3522845))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 14227783764) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911015) (lf 134705074339934) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 8191102054232423186464) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 972885283060613162) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 1008911876090232872) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151171) (lf 9371954915616207143002) (lf 5839151171) (lf 5839151171)) (node (lf 2007267) (lf 118760006991880) (lf 2007267) (lf 2007267))) (node (node (lf 5436219409) (lf 128652189450280) (lf 972891882277961802) (lf 5436219409)) (node (lf 26941055115281) (lf 11543429164) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510733439179) (lf 1103472078591655956) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 972874285930905612) (lf 3195139) (lf 3195139))) (node (node (lf 10404368998033136959498) (lf 16643981319) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 981890278594658368) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961617) (lf 1103478677137915946) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162411) (lf 7305658333195195957270) (lf 3162411) (lf 3162411))) (node (node (lf 10625756967207516225552) (lf 1053928081825529884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114912455614661) (lf 14630551642) (lf 114912455614661) (lf 114912455614661)) (node (lf 58830516477995) (lf 882786895388639240) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473749) (lf 8191246169420499304480) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3514795) (lf 999900283352629284) (lf 548883)) (node (lf 2885984291) (lf 8633977032190565351452) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212746) (lf 981901273039814740) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1941739) (lf 936833390257324040) (lf 1941739) (lf 1941739))) (node (node (lf 95117487743109) (lf 864776899422322716) (lf 882809992917844030) (lf 95117487743109)) (node (lf 59926672416781) (lf 17046683688) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 1144040757645852772) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986798679) (lf 5903624713299868942348) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013756563) (lf 105558888153099) (lf 12013756563) (lf 12013756563)) (node (lf 20669825044) (lf 1116987273641639980) (lf 20669825044) (lf 20669825044)) (node (lf 14832853149) (lf 134702523695130) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 7674521155976508391444) (lf 3293453) (lf 3293453))) (node (node (lf 88521223397525) (lf 126452897726550) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 136352864600136) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 14497022075) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 828750302701420570) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3162479) (lf 855785095410728998) (lf 1597587)) (node (lf 3020234789) (lf 1144000075715493916) (lf 3020234789) (lf 3020234789)) (node (lf 14966989007) (lf 1144030862041186388) (lf 14966989007) (lf 14966989007)) (node (lf 17114718439) (lf 101166210138120) (lf 17114718439) (lf 17114718439))) (node (node (lf 647199) (lf 1116978478555529244) (lf 118761215950928) (lf 647199)) (node (lf 1062946280693858444) (lf 1008926169741606952) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12618104422856248672326) (lf 134701314785288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007723) (lf 828747003226963980) (lf 1007723) (lf 1007723))) (node (node (lf 117108525670533) (lf 981894679258415176) (lf 117108525670533) (lf 117108525670533)) (node (lf 11946770586) (lf 8634112148975479734316) (lf 11946770586) (lf 11946770586)) (node (lf 105785658223678075989245982) (lf 134702523777060) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293463) (lf 7305658332095684329492) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 1035951068658057312) (lf 2214846487) (lf 2214846487)) (node (lf 954873085387358340) (lf 9150566955237920948296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808365607) (lf 134704671539270) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 7453340374375221149722) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 8191246172719034187814) (lf 13221601413)) (node (lf 6912532515) (lf 864785690750451752) (lf 6912532515) (lf 6912532515)) (node (lf 14027448521) (lf 128649974808662) (lf 14027448521) (lf 14027448521)) (node (lf 1941681) (lf 118759067353096) (lf 1941681) (lf 1941681))) (node (node (lf 1695919) (lf 119855827861544) (lf 8191291225207982391364) (lf 1695919)) (node (lf 11745452199) (lf 1144050653250650152) (lf 11745452199) (lf 11745452199)) (node (lf 51133398278219) (lf 1103472078054785036) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093884496544365527102) (lf 7231871351402665394188) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14563942549) (lf 14630838362) (lf 14563942549) (lf 14563942549)) (node (lf 17114325167) (lf 123158187999296) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 1103489671985922086) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244321) (lf 7674737328758622568468) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 1117021358502264843) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 126458065109076) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143297191) (lf 1103512765488545886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 7305703374689027883040) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740205152083120300038) (lf 3408255) (lf 8781650071668893925418) (lf 9740205152083120300038)) (node (lf 1400875) (lf 1116998268757737512) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1144034160576069722) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 936856480001851400) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 139647037456424) (lf 8781650092559614853200) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 126455380754476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245001371) (lf 1103489670777962516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 7305766414088694906892) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 17046757502) (lf 14698127515) (lf 14698127515)) (node (lf 869299194036617376) (lf 8486511185782886891584) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976714764496) (lf 1103496269324222506) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326251) (lf 972874286601994262) (lf 3326251) (lf 3326251))) (node (node (lf 12953329823) (lf 774704904525938716) (lf 12953329823) (lf 12953329823)) (node (lf 14027399367) (lf 139652607492186) (lf 14027399367) (lf 14027399367)) (node (lf 109412288167125515646877738) (lf 999880487445102600) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408215) (lf 828753601907441700) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3424613) (lf 972885282657959972) (lf 1138821)) (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 8265123246295321624660) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 101165807435784) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 702640716170477700) (lf 10470088732) (lf 909834889216999492) (lf 702640716170477700)) (node (lf 11068532859376786292748) (lf 116554944118824) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510330671253) (lf 9150639029324633423974) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 6493920523659648335884) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329107) (lf 105559827677195) (lf 1946329107) (lf 1946329107)) (node (lf 170432221659174) (lf 8486484153190006341676) (lf 170432221659174) (lf 170432221659174)) (node (lf 1008927827197329564) (lf 747685507328426016) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244303) (lf 7305604288900155785236) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230805) (lf 139647037456470) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 954873078876897352) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1053968771877191842) (lf 134704671473726) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3424567) (lf 7674566195271317061658) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3309935) (lf 936849888703545382) (lf 872488965)) (node (lf 6778363941) (lf 9150566931048665137180) (lf 6778363941) (lf 6778363941)) (node (lf 16040714443) (lf 9371999948313946046548) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 936839987327189000) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187975) (lf 94567060045864) (lf 7305793463174249873470) (lf 1187975)) (node (lf 4228259887) (lf 1144034160575987752) (lf 4228259887) (lf 4228259887)) (node (lf 136904298930389) (lf 134702925594632) (lf 136904298930389) (lf 136904298930389)) (node (lf 893021) (lf 7674539165976971395084) (lf 893021) (lf 893021))) (node (node (lf 5838659603) (lf 109960491728968) (lf 5838659603) (lf 5838659603)) (node (lf 4362592287) (lf 9372062976718496792620) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862863) (lf 1103490771363348516) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 7305703368091958116372) (lf 3244315) (lf 3244315))) (node (node (lf 4228112411) (lf 1117015860944044043) (lf 4228112411) (lf 4228112411)) (node (lf 47833655337027) (lf 9371954905720602493000) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400242012121219110) (lf 1103496271471706186) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 999917874867585050) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3539321) (lf 999917875672891430) (lf 1105927)) (node (lf 95668720124038) (lf 94563771711528) (lf 95668720124038) (lf 95668720124038)) (node (lf 14027399313) (lf 1144040757645852758) (lf 14027399313) (lf 14027399313)) (node (lf 1007735) (lf 111063023042568) (lf 1007735) (lf 1007735))) (node (node (lf 2214731789) (lf 123151745089547) (lf 8781650085962545086532) (lf 2214731789)) (node (lf 16040452263) (lf 9150449846254446313516) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961290) (lf 134702523580428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 828755799320117260) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 118757994446996) (lf 15033171979) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 1103492970520854566) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162407) (lf 8191291198819703324692) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 900805692213231644) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 14630469718) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711999689) (lf 891789696731021320) (lf 16711999689) (lf 16711999689)) (node (lf 3244369) (lf 7305766425083811184672) (lf 3244369) (lf 3244369)))) (node (node (node (lf 352267) (lf 3539327) (lf 118759605272624) (lf 352267)) (node (lf 11745468587) (lf 1008916274136809512) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 9372063002007264231514) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 909835981346619400) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 94567060504620) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 954857684774584364) (lf 11879702701) (lf 11879702701)) (node (lf 999920078253801626) (lf 118757188919316) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3547567) (lf 7674728317161321299980) (lf 3547567) (lf 3547567))) (node (node (lf 8043492070650799079562) (lf 981901276059746388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1144019866924908608) (lf 5033730115) (lf 5033730115)) (node (lf 1013430876934635680) (lf 1103490772168654896) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457325) (lf 118759605059606) (lf 3457325) (lf 3457325))) (node (node (lf 12953329821) (lf 864776896133988380) (lf 12953329821) (lf 12953329821)) (node (lf 14564270277) (lf 136354475212896) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962059) (lf 882787994900283400) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391835) (lf 828755800930730020) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 8191246171619522560036) (lf 1138823)) (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 5302214727) (lf 9150566961834990714964) (lf 5302214727) (lf 5302214727)) (node (lf 13503516619794991923246) (lf 936836688792256520) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139275) (lf 954848888546885643) (lf 1071964475802632260) (lf 139275)) (node (lf 97318390292621) (lf 1144030862041055272) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 16443441275) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25233924214) (lf 7305577262904345001996) (lf 25233924214) (lf 25233924214))) (node (node (lf 5704425477) (lf 1144019866924613643) (lf 5704425477) (lf 5704425477)) (node (lf 16644571321) (lf 1008900881242652716) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001999) (lf 1103490771094913056) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 7231844334202947633172) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 1053962166686400523) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021443) (lf 1008916274136924232) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162274341) (lf 1103492972534120516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244351) (lf 972867689800564762) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 972881984257245222) (lf 1409392645)) (node (lf 11544076450) (lf 1035913683048103964) (lf 11544076450) (lf 11544076450)) (node (lf 8781650092566125297862) (lf 1053962166686400598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 891806189405683720) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302667) (lf 105562444922920) (lf 8191246185913173721150) (lf 1302667)) (node (lf 7449468971) (lf 1144037459110920232) (lf 7449468971) (lf 7449468971)) (node (lf 16711885013) (lf 134703730999304) (lf 16711885013) (lf 16711885013)) (node (lf 1941725) (lf 7305631306099873546252) (lf 1941725) (lf 1941725))) (node (node (lf 86871553228934) (lf 1117002667811340360) (lf 86871553228934) (lf 86871553228934)) (node (lf 8523341871) (lf 8043681241621995257920) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621479630) (lf 936838890701586468) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391773) (lf 891813891221798932) (lf 3391773) (lf 3391773))) (node (node (lf 6375858207) (lf 136347495727111) (lf 6375858207) (lf 6375858207)) (node (lf 56630687883331) (lf 1144024264971419720) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007367) (lf 1103512764146368586) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 7231871362397781671968) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 3391869) (lf 972874287944171562) (lf 581639)) (node (lf 1035923583015338118) (lf 1053936877918584872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839167571) (lf 1008926170010091610) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 130854232637448) (lf 1007699) (lf 1007699))) (node (node (lf 3288473609) (lf 9328951336) (lf 8781587036667273412678) (lf 3288473609)) (node (lf 26941189365801) (lf 900814490185564204) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825607806998102042) (lf 1103492968776024076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140203706269886) (lf 828759097855049740) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 118759605141652) (lf 15435874315) (lf 118759605141652) (lf 118759605141652)) (node (lf 175926222913568) (lf 9150539929242110165056) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212065) (lf 118758396878886) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408169) (lf 972865490508840982) (lf 3408169) (lf 3408169))) (node (node (lf 53330676293649) (lf 981870486713860124) (lf 53330676293649) (lf 53330676293649)) (node (lf 1477224663142154308) (lf 15704342614) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 61030211084363) (lf 720657306387382280) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277139) (lf 8191237162221244547104) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1400971) (lf 109960223064075) (lf 972885283463266352) (lf 1400971)) (node (lf 15771984035) (lf 14227767336) (lf 15771984035) (lf 15771984035)) (node (lf 51132995510293) (lf 1144037459110953056) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 1071965570347876360) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 6510321755) (lf 134702523662358) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 8191246158425383026700) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 1035944471588290644) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 9372062987713613070400) (lf 6644359235) (lf 6644359235)) (node (lf 6778806339) (lf 1103503966308384816) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 7305793441184017317910) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454621) (lf 8486367050803601473564) (lf 123708011454621) (lf 123708011454621)) (node (lf 58829174300739) (lf 16643981412) (lf 58829174300739) (lf 58829174300739)) (node (lf 1071986469458690218) (lf 999881586956746760) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3539291) (lf 7453277329477995986980) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 891813892295540772) (lf 548869)) (node (lf 8265006124671624773776) (lf 8043681221830785957916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129207314768067) (lf 136355146301546) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742821) (lf 101165404733448) (lf 7315742821) (lf 7315742821))) (node (node (lf 9887580933094851559428) (lf 85764591550471) (lf 972891880533131312) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 15435874344) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 9371999954911015813216) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 130856380121096) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403111059) (lf 954868683179196480) (lf 10403111059) (lf 10403111059)) (node (lf 2523172) (lf 1008900880974135340) (lf 2523172) (lf 2523172)) (node (lf 6241820701) (lf 1103503964563554326) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 8781587004781436207116) (lf 3195149) (lf 3195149))) (node (node (lf 10478164982626875817996) (lf 119855827861590) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 13422592072) (lf 14161584323) (lf 14161584323)) (node (lf 7181459523) (lf 134703731900490) (lf 7181459523) (lf 7181459523)) (node (lf 3391797) (lf 8191246163922941165590) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335435) (lf 3441003) (lf 828759099599880230) (lf 1335435)) (node (lf 1351717) (lf 981870486714236956) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1035944469373681748) (lf 7449862223) (lf 7449862223)) (node (lf 17114718443) (lf 936838887815544840) (lf 17114718443) (lf 17114718443))) (node (node (lf 647179) (lf 85768618082315) (lf 1071965575314260038) (lf 647179)) (node (lf 1062946280693907620) (lf 128649974693928) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 134700912082952) (lf 52232641372183) (lf 52232641372183)) (node (lf 16711884985) (lf 8781316788803793485836) (lf 16711884985) (lf 16711884985))) (node (node (lf 10537312389) (lf 981894675969933319) (lf 10537312389) (lf 10537312389)) (node (lf 12752142506) (lf 1053936877919043628) (lf 12752142506) (lf 12752142506)) (node (lf 69825364451415) (lf 1103473179177041956) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 7674584206371291693076) (lf 3211543) (lf 3211543))) (node (node (lf 990879889489035404) (lf 1144034160575987723) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 116561655931074) (lf 981894676641169480) (lf 116561655931074) (lf 116561655931074)) (node (lf 1603340847750348836) (lf 1103503967650562116) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440961) (lf 882806692369694746) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 8191237165519779430438) (lf 4630814725)) (node (lf 2751782947) (lf 9150638988642703196188) (lf 2751782947) (lf 2751782947)) (node (lf 1513254010252492816) (lf 1117015860944044118) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958065) (lf 891809487940616200) (lf 1958065) (lf 1958065))) (node (node (lf 1695879) (lf 116557292929064) (lf 8191246189211708604484) (lf 1695879)) (node (lf 11879702695) (lf 1144040757645852712) (lf 11879702695) (lf 11879702695)) (node (lf 1117015867454554312) (lf 1103463281961631756) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 14093884496544902529118) (lf 7674584201973245181964) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563942551) (lf 1106006) (lf 14563942551) (lf 14563942551)) (node (lf 17114341567) (lf 116561118134336) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530023070) (lf 134702523793446) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3490079) (lf 7674728321559367811092) (lf 3490079) (lf 3490079))) (node (node (lf 14966595743) (lf 1144040758250029158) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 119860995244116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 122060287205470) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 7305676353091263610912) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 7674737340853250474026) (lf 9740205138888510980100)) (node (lf 1333091880732508196) (lf 105559827677224) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5839151123) (lf 1035947767908565082) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 999903577189629960) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 136348502523944) (lf 999917878088810570) (lf 10805715085)) (node (lf 35737416605713) (lf 119858310889516) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510733373595) (lf 738671711003901972) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 882806691430170636) (lf 3227907) (lf 3227907))) (node (node (lf 10671595675) (lf 16644104312) (lf 10671595675) (lf 10671595675)) (node (lf 106115624272048) (lf 8486484164185122619456) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709890961569) (lf 134702523826218) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195179) (lf 972868789043773462) (lf 3195179) (lf 3195179))) (node (node (lf 10805829789) (lf 1116978477548240924) (lf 10805829789) (lf 10805829789)) (node (lf 119310502125765) (lf 126458467762266) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261609034) (lf 891794094777597960) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3490133) (lf 972888580924456992) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3539297) (lf 7305766427282834440228) (lf 548899)) (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173196812426) (lf 1008922871206690900) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726061) (lf 118757590777864) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 864776894657298443) (lf 891817192172601406) (lf 95118293082253)) (node (lf 59926403915789) (lf 116554004594728) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510599237829) (lf 1117021358502264932) (lf 121510599237829) (lf 121510599237829)) (node (lf 974951) (lf 6051198665889813790732) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 981890280943468608) (lf 14161240211) (lf 14161240211)) (node (lf 4228177943) (lf 1144008871808516140) (lf 4228177943) (lf 4228177943)) (node (lf 15101305045) (lf 118757591572506) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 972859992816402452) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397517) (lf 128649974693895) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 139651399532616) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 134705074077790) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7231844337501482516506) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3211631) (lf 882806693175001126) (lf 1597603)) (node (lf 55528357437477) (lf 8265123215508996046876) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040730831) (lf 8634112170965712289876) (lf 16040730831) (lf 16040730831)) (node (lf 16040911055) (lf 855775192826560520) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 1116978477548142603) (lf 999913478834339920) (lf 647215)) (node (lf 1433647) (lf 119853479051304) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 134701583253512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007707) (lf 7231817308207136849932) (lf 1007707) (lf 1007707))) (node (node (lf 954848892909928580) (lf 1008916276754251848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104465551409306) (lf 9371981911925203976236) (lf 104465551409306) (lf 104465551409306)) (node (lf 123710025195727) (lf 101166076616740) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 7674593213570546450452) (lf 3326231) (lf 3326231))) (node (node (lf 4228128799) (lf 1035951068926492768) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 9371927884122838220872) (lf 116561454579844) (lf 116561454579844)) (node (lf 56631493189671) (lf 118760544362566) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457347) (lf 7674728324857902694426) (lf 3457347) (lf 3457347)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 8191264187117543702566) (lf 11074183301)) (node (lf 6912598055) (lf 900814488306286632) (lf 6912598055) (lf 6912598055)) (node (lf 15101206735) (lf 136347495727190) (lf 15101206735) (lf 15101206735)) (node (lf 15906513073) (lf 104465953177608) (lf 15906513073) (lf 15906513073))) (node (node (lf 7600842271574581133446) (lf 119852807553035) (lf 8781587035567761784900) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 105564659515436) (lf 12819226795) (lf 12819226795)) (node (lf 51133398212635) (lf 1103473177566429196) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388959) (lf 7305658327697637818380) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139157) (lf 14630469643) (lf 14564139157) (lf 14564139157)) (node (lf 17114325151) (lf 12885721152) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 882796794684669990) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277089) (lf 972886381095862292) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 1144050653854679160) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 128657088397396) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076870067985174806694) (lf 666609712007053320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 891813892027105312) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 3441023) (lf 882806693846089776) (lf 1138699)) (node (lf 10994466657705893576714) (lf 13422362664) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916739) (lf 9150621008329054142554) (lf 14295916739) (lf 14295916739)) (node (lf 2023603) (lf 118760409694216) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 139646432772107) (lf 14027071633) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 128654404042796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120410684874907) (lf 1103490770289606676) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326211) (lf 7453340366678639755276) (lf 3326211) (lf 3326211))) (node (node (lf 10671579283) (lf 17046683659) (lf 10671579283) (lf 10671579283)) (node (lf 106115221553312) (lf 8634085138372831739968) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714764448) (lf 1103512761998884906) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375405) (lf 882806692101259286) (lf 3375405) (lf 3375405))) (node (node (lf 15100813471) (lf 8633850931400998748188) (lf 15100813471) (lf 15100813471)) (node (lf 14564270279) (lf 15033204832) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176132714901618730) (lf 693636807732150280) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424599) (lf 7674593222366639472676) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 8191237164420267802660) (lf 1204357)) (node (lf 12013838499) (lf 10469802012) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 981901273710936148) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 882793492458504200) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 774698310208405636) (lf 10469212171) (lf 936856486981271620) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 1035944469373550632) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 9371999958209550696550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 828743704692031500) (lf 17114783975) (lf 17114783975))) (node (node (lf 5704425491) (lf 105562445217856) (lf 5704425491) (lf 5704425491)) (node (lf 170432221659158) (lf 8634058105779951190060) (lf 170432221659158) (lf 170432221659158)) (node (lf 1826911) (lf 1103478676466827296) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 7674539170375017906196) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230797) (lf 139646433148939) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8634031099575349706824) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 118760007491646) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473719) (lf 972865490777276442) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 118759605190694) (lf 1409359877)) (node (lf 6778298373) (lf 1008892085149630492) (lf 6778298373) (lf 6778298373)) (node (lf 14966972615) (lf 9372062998708729348180) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 118758396182536) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302673) (lf 94560953106443) (lf 972885284402790462) (lf 1302673)) (node (lf 7449485359) (lf 123152013983784) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 134703328296968) (lf 15101272277) (lf 15101272277)) (node (lf 208915397443676) (lf 972862191302819852) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5838725143) (lf 1035937874518523976) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 109964048269376) (lf 8523358271) (lf 8523358271)) (node (lf 140202833862815) (lf 891802894427799588) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 7674638249566820237332) (lf 3277083) (lf 3277083))) (node (node (lf 6375596059) (lf 1144037459715145824) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 1035937872303915080) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400238163494748198) (lf 134704671572042) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 8781650062872800903194) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 3187075) (lf 1071975469710950438) (lf 73735)) (node (lf 1035923583015338118) (lf 981879282806915112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101206673) (lf 1117021358502264918) (lf 15101206673) (lf 15101206673)) (node (lf 974947) (lf 114361557975048) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 6711214087) (lf 972888583474593862) (lf 3288473613)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825608357357961242) (lf 1103489670241091596) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271902) (lf 7305676342096147333132) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 972878685320429716) (lf 15033524320) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 175926223028272) (lf 8043735284817523802176) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323032608) (lf 1103496269055787046) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227943) (lf 8781587009179482718228) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749213) (lf 10469310492) (lf 35736342749213) (lf 35736342749213)) (node (lf 40136939708425) (lf 15033172054) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 936825693675814920) (lf 2040009) (lf 2040009)) (node (lf 3260753) (lf 972881983854592032) (lf 3260753) (lf 3260753)))) (node (node (node (lf 614411) (lf 85770966892555) (lf 7305766433879904206896) (lf 614411)) (node (lf 11611234467) (lf 109957874253864) (lf 11611234467) (lf 11611234467)) (node (lf 981901281160872082) (lf 1035951066443448416) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1108019663920054450) (lf 936857579513495560) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1543675923) (lf 94564711235595) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 8043735273822407524396) (lf 12953460911) (lf 12953460911)) (node (lf 990912328639266970) (lf 1103472078725873686) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3383707) (lf 972885281047347212) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 981901273039798283) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 8634112159970596012096) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 1103492971191943216) (lf 1859683) (lf 1859683)) (node (lf 3506477) (lf 999900282413105174) (lf 3506477) (lf 3506477))) (node (node (lf 15100813469) (lf 8043645193033766928412) (lf 15100813469) (lf 15100813469)) (node (lf 14564335817) (lf 139653010145376) (lf 14564335817) (lf 14564335817)) (node (lf 131407411765419) (lf 891795194289242120) (lf 131407411765419) (lf 131407411765419)) (node (lf 3440987) (lf 972870989006585892) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 972891879727824932) (lf 1204359)) (node (lf 15235080355) (lf 139648446742556) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 9371927890719907987540) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538449985582) (lf 118757993480200) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253969) (lf 85770967367708) (lf 909835988728627270) (lf 253969)) (node (lf 95119232770189) (lf 119852807929896) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 134699569741832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25233924214) (lf 7453151215494289850380) (lf 25233924214) (lf 25233924214))) (node (node (lf 10182981046450943836164) (lf 13422878792) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819259563) (lf 8486511174787770613804) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701911) (lf 1103496268653133856) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195157) (lf 7305631310497920057364) (lf 3195157) (lf 3195157))) (node (node (lf 720662262378037388) (lf 1053962168901124186) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042054213) (lf 109957874368584) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603340847750594628) (lf 1103496271069052996) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 8191210143922015158310) (lf 2483134469)) (node (lf 94569074278532) (lf 1053928081826021404) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 1117012562409111638) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 936842186350477320) (lf 1958125) (lf 1958125))) (node (node (lf 1433739) (lf 109960223064104) (lf 8781541996272953114686) (lf 1433739)) (node (lf 4228243495) (lf 126450683117608) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930377) (lf 134704133701640) (lf 136904298930377) (lf 136904298930377)) (node (lf 16376496348) (lf 7453205258689818394636) (lf 16376496348) (lf 16376496348))) (node (node (lf 10805764245) (lf 1144024265575612488) (lf 10805764245) (lf 10805764245)) (node (lf 8523341855) (lf 900825485301841984) (lf 8523341855) (lf 8523341855)) (node (lf 1008928926708908190) (lf 134704671260708) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 936849887495585812) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550798358) (lf 136348502524004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 56630687948871) (lf 8634112164368642523208) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007335) (lf 134704671621200) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 7305658338692754096160) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 3416479) (lf 882806693443436586) (lf 1237127)) (node (lf 26940786663461) (lf 1116987273641295912) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 882809985133166600) (lf 811091) (lf 811091))) (node (node (lf 5435957257) (lf 126450682626055) (lf 999917877820375110) (lf 5435957257)) (node (lf 35737416622125) (lf 8486403088396713525292) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610379350227) (lf 1103496267310956556) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148553160883421374) (lf 7231916387398939181068) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1269787) (lf 15704342535) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 981890277923536960) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1103503965637296166) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424553) (lf 8191075027137100775446) (lf 3424553) (lf 3424553))) (node (node (lf 10625612834976808796176) (lf 1008892084880736284) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1477220814650114056) (lf 16643981398) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 59930565173323) (lf 747678904554258440) (lf 59930565173323) (lf 59930565173323)) (node (lf 3375445) (lf 8781532972581023940640) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1663115) (lf 1105931) (lf 8191237171017337569328) (lf 1663115)) (node (lf 8633859947400709554314) (lf 704552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1531274456545771588) (lf 8634112177562782056544) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 8523817079) (lf 118761215098888) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 900825487650652224) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8634031084182186917932) (lf 12953460881) (lf 12953460881)) (node (lf 6241869909) (lf 1103489670912180246) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 7674755338759085572108) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 1117009264881107028) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 116561655005256) (lf 6644392003) (lf 6644392003)) (node (lf 6778806307) (lf 1103512762401538096) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 7674728322658879438870) (lf 3244337) (lf 3244337))) (node (node (lf 12953329809) (lf 8633941003393546321948) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 17046683748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1071986469458493610) (lf 720660604922314760) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3277151) (lf 7674638258362913259556) (lf 3277151) (lf 3277151)))))))
set_option maxRecDepth 524288 in
private def p39489 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c058528181e210ac067527f81e249f621680ce8de31bc4044472390661c8a93dc28105d949e61ec8446a4ef171412b5275a37a1be2376c05700ee1bb492852738e661eda206c07f0819492603083ed249148fe1bc923ea4e331cc630851f187949be3e8844aa4db1edc3e4c8590f9149ae03e82c5019d1c4602b80b10e22215c37c8069000a0912934c2fd019d474e02983aa8f7302c48e981388e2b02c4388871510ae211c37c87b900ce001c1e0441180fe1042933c061058e033a932c3db0889491602b9244a4c710b42a352618876151a92fc5e1220149763489100881b10a4206525b806a022292cc5b10c411c66058871924af200441a8620a4ab1bf43b45251882a015c1bc9250a4a7015c928c3d90785493e05891870e21492e92580b0a49b01fc21a840ca4971c5437e8068a493172c1e752478ad61162922c00700cd490e1f584588e371c6c058524180ae04e291fc5e3080548f62a69112a4771bf43ea52398e2202c2122c24504a120f642f883d0cc148de2a4844aa46b0e0c24983a8a467015c130803900c948c617d836aa45f1bf43bf522d86aa0bc2915c54d08951e7e419879ea36f02c48db81e4a4530a0418052278e521cd28ddc011016246ec372476b90021daa3d9c8470f65489610a82a88f7f1e843df46f18de202c2911c04b24430a7c90fc21504751c4e38980b0a22702c422591130e2148760748300a43747ac0ef521980ae034c0428067242f1bf4384521589fa118c28c84d6a427146463e51a380c2468a137c07504dd45c6171835c8ebf45c43af52118fb61e8438743c980c610ac1c183c8a41f1dac400870ca41b03a41508300a3a301e407482a123a1482e1018574a41321343d34255858e095234fc69f240f1adc425885f10b948163c5876190721d828d3c0b1234e019a8d1c2c72345480e8a38550a40319fc34f51ff90da1fd642f87f4909b213c42651fd8e3202c28fdc4510ae947e62a3842d0ae947de3f8880d10e51f8642f87e0a3eb07f41b546cb8d12147c3655107a20e1ada434c86b10d2462a8f9c45f220147c621780cea3df09c43b3c0b123761d9a3b2c8570ec947b634291e68eaf211c3ab51eb8e9a1bf642386fca3c7016c13191e2a3d301fc20651e7860e46268c4869ea3cb01e404b51e3806e0192383c8590e0d46a68d482eca203198435b910110751bde37b86caa3b316848d7c661235e20428e8c04b01251d6642c87668eab016c8ec46f18e22215c38246ed8f7e02c4378871a8dc71d543ac86e30dda1be43de91d0a3c31c5405851d1a3a201a28efc37301620f0c38a91dd908e1ee28edc75910021ef28ecc20f04a1475e1bc84a7078d475603f8429019d1ca64238728a3a71ca442387148f031bb43c051d1800e0f0a392c8570e49473e02c803901b6473603291cb8162469e8d386f8a3930b4c8e3c06104a91cde4198736a38b08c462151c3a37a1d228e0c079012946c68d88754a37f215c3aa473390b21cca8dec8570f6946ee42c8712a3731d240f051b7a34e1d228dac0b7060146ce39291b190ae1be238fc8590e3d46be435883aa24b01fc89251ad8dda1d628d5c86d104b217c41242458eb202c43768718847b08f400c8244a35302c43bd91a790ae1c428d2c06105a6468e1098254a3430184169821304ad467e33f86c921f343e434e519d80c60e0c1e6519b803600bc11d46f790d21bdc42dc85b0d6d1e6631686d88deb1bd43cc5199843a087c33b519784963d9a8cac693232712f48c8c67906361aa28c7c6810d3946360898154a31719fc8b9518990961e1e42f87868de7213437987a706ad461e37187d1088d46160778206a3071a341dd84aca30303342a2517f8d161b2a8bec359062e1e8e3d1879190d61e428bdc60d0d7d45e63f0885f100d45de0ed8358a2eb07cc09481a0a2e71aac36547898f120d648b8c6f30f4d45be434886b0f0945b6184912b8d6e44ac3c4516b84960c5241fc83f0cc11f8e42787e28fe71fcc435873aa2d31a4c36c51678a6a453a8b2c35f06c2194c35e86a70ae9458e3ef916190d61fca8afc0ed060145760fe8574a2b71bcc3ca8316a2b319843fb884f107d455e25687df0fd721ac3f5515586520cac181827ea2a7213c3c4515186d6453e17f82f7019d4536166827ea2971a748a4c54f228f21344278808a28b1a2c19b8314a287117423f5141802e00b41d44ef79dee0a2483e513f842e0854196513d86520cb403e8215059e09fa89dc347065144461c59110a27301fc218838b082144de05b80bb0a7d1e6e15a82ef06821dec42b879aa26b018c1e4472b90661caa899c5bd0b8e19da898c0c1018e00c2897c5a7225b1adc40a912b909e2182894c217043219da893c06308620f22892c4330821448e349853ca24310ec067511f885a44760e3853ea23710542245119816a030c10351178cf21a4c35451158192081a889c8570fa1444603f84310811443e2b486bea217156c35f454180fe0e14885453d8a82032c29e510d838e158c2168542a21710a420451098d6e0d5c42e885f0f49441e43086f30f120c1a882c4d522071adc3f9910190d6216a87fc69f0b4243f6425881390be204a87dc4fd09ad43e642490f790d621a287ac10f02e91a8634286a0a1e711bc238803084bb086c166825ca1e313f4357851908c61352877c24b04cd) (ReplayFast.packedGroup 6 0x24128537380ee1084406537180f2039c067536f87060f9c89a536d809a47029b5c04f04814da60d981b7036a3dea9b3c3c324ea01a293ec1c701de49f29b2c17f01094d8e2c585faa69f035c9a7536181ae0104378535f8a22069a9aec03b07ae0f0c9add27500cd4d66841907d87ae41f29abc07b0a6a14c4067801f02e913ae27590f4a6ab13042b95301810a4c040f052c18572083c8f192c10df14d4e1d583af07ea142c24c535181b24d3e0208088a69b01348f2534b8c861afa953c593254d4d262168544a68f16bc41e53458d82151a9a1c5950ced4d0628986bea67f0e3c1c68676a67b46c4128533b8336470299cd1db07514cde21583caa66b18cc36b5333859203b41b18300a66344fc120532f8a320782855c41b082e42ac84f85c307d20f2a996c41910194cae895830aa653017c0e780cea63300d41ed9318a64f1c0c3ed844aa64b193435f53238f460d5a990c04923c94c7e31c86d6a3731c948dc531d8c1a4c6e31385fea50f017c9435319a5da019a327c64f0d7d4c5e15e91e0a62b033422c470d8ed61c3441f531380264702988c04923814c26074804b26114c3e30882aaa61b0d14067530b8592074c93f530985424792890c1d322414c1e1b983c0a60b18a40675303820204f2956c1cf00be4ab2980c7070e951d1e21b83d087030e043a3512185ae448297fc437079d4bf63908708a5f71c7c08f52f98c1a180297bd1eb03c14bd61c192f3886e44d2978d10321e14bbe01a8064a5db1bec3838086a46b014491a52eb88ba4ae2974c3ed22694b9e2159134a5cb1d24971c1df25c30c1c3c387a506ad4b7e1f49134a5bb170c1e852db82721cac37452d98856116296bc64b0d7d0a8e15186bea5ab0e0c89a52d3805e0eaa968c6790d7d4b3e40691b8a59b05dc09752cb8272489c0b152c99002187a963c11f0e461ba2962c38307a14b0e010823aa5831d9413952bf8096470295ed12904854aee37e8068a5731bbc3c252b788560f4295ac19923814ace30782a6a5631eac35b52af87060fa41d652818daa0b5c1a8527981ce4792932c3d308b1496e3f887aea4a703ac8e05241810a1c2437e8064a47f03ac8f2523987060eb2916c60f055148ae35b87ab06b148660cd86bea3b70e241c38676a3af06dc40651cf8836111a8cfc177238145fe18a90fb8f221e12435c0ef08b1025602481990129219e8ed83c28de301c4378424580b6091237bc6ab0ded219607292788ddb107437646e380ba1b8a431c1ad239d218606f926490bf1064915485d856a48b242cc077247d215e20f91d6909f01c490c484780c64a02422c1ad2481210620b9252907f01c492d48398d56467a41bc6ab22fd01a602b806880cb015c032406b80ae01aa033c05700cd01b602b806c8bdf1ab42f745eb8d5a17aa2f6c6ad0bd917a635685e88bcf1ab42f344dd8d5e137226cc6af09b1135635784d482c301cc0b0408980e20222138c07504e1058e039816282cb01cc0b243c380ba0f0a042c0710109100603b8400878301741e043c780ba0f1a1e2c05d0789094602d82508273016409c43ff80ee0ffa043c071010d09ce03a8272880701dc20146c78d561b1a26dc6af09b5135e35784d6906b1abc87d46c98d561b22366c6ab0d9920ce427883e903f213c40f47ef909e1fba3e1c84f0f851e564278794902b213c40a482d90be21023b8c85f0ee11cf642f873c8dcf211c3734721908e1c82406c85724711b8642b86e08f8f215c41647ad90ae1f1a3d5c7ad0f551e3e3d6878e8ef31eb43bc47638f5a1d8a3a2c7ad0e8906fe40681be9017203440547fb901a1fea3f8c80d0fe11f9e40687e68f8b20343e24743901a1d0a1c0c839070120a641c8828904320e441048179072205a377c86b0ddd208e43588228f431e8441b48038f42200a3edc7a10fb5200640088348ea720043a9446b906611aa3ffc8330ffd1d3e419874e8dcb216437247b190b21ec235bc8670d6d210e43286b69083217435b483b90c61ada3eec8610d6d198642286608f5f210c330474790821982377c83b0cc111ae3ee846a87031ebc1c041bf8e8e06fa008c6ef00211bae37580108dd31ba400846e78dce0042372c6e500211b863708010a557036c02b92aaa2eb144c8ba52a983564aa2924c42b249109560308254a42b1abc90a46cb8d561b2a8a6c07d2299102603f8408813701e404d440b80fe102a207c07f081d0966030825884af018412b425b80c2096a13fc07d04fd126633d84988797018c1e5413d80be04f2049c0790125026603c8098893f19ec24f449b8cf6126a24bc67b092d127633d849c8d5319e435450f580f643d20bac07b02e90f3603183cc879f018c1e751278716449a12ec06104b94ab616b91f0a557486c03252a980e603e40bc8160a54f164401852a58f161dd641c8774a3c703748f152a3856a03841aa82eaa543097c176511f8ac6447a04ac07901ce025204bc0790502025a94fc7d108910f4603183d0a53b071c2a3529b8ac24a660e38544a52f189c36e52958a3e2c123e7c7a10f9d1cc642b8730a52700b41d7529180f6073493f528f820600c2946c23121fd4a2e2eb831ca513084c16a927780c249da943c1c3019d4a1601783aea30f02dc05d85468f6b461c3da52838d164402269c2d10c79133e26984cf22011c5e21686528163)) (q (ReplayFast.packedGroup 6 0xd1c1b5552d8a7e1b6a47ac22d046223d2a95c50d0d7d54a60308e2d204e09947f6552784c609847fc48d9898a12f435388d8aa4b0ccc18a551d91960eec45f48d9aa3a174446c951b0046004c1d6824b126e25f44dd839f1ca2098480248d98046004c1d68063119622fc46388e111b2548e1dd839f212554860318e5304c641c2a8fc24b126d547603180610046004c81890351c5a194481383ad205e546c1eb8fed04ca22faa8dc0130042090292dc68d24b6460aa8cc0c7016a1162a8bc4e70811545637f87bb07b249141e0551385660912371c6e304a145f60d981b522f95446105950f85820942a86c513092d542e22292bba5761f52a84d1310795541e21c83caaa0b02ec05c86d50c79540e1c28408aa0303b41b182070ac20562a7fc2b701ae4782a7ec4010c3a20043e654fb89a20592a7cc07500e638fc1918e0ca9ef01640dd91fca9eb0e4c33b54f389da4442a78c10b02794b2e0d980fd02f24b2a172c05d0b6201dc2f1820f05ca0944a77d4eb0eb50b9617294ed84e21db4a75c7a10c390b96172949ba93618729d7d3af0d4153a633b85f5886a17d41c9840aa9cf07aca6454e5907620a42f354e380be080c0aa54e1846a08b446c54df80c2095c01380cea9bb212c409859ea9b71fcc0c354d98c7e45a2a6bc62d29ab1a5c36b54d388de0eaaa68d4a10611533e1cf94cd8af6167aa65c659292153262888570a98f0714a1354c5873e4f629ffc50327fd4c8635e81a326420682a61c4fd0a361352949c0172525429e19b8358a13b12dc9ee4e5da13a39741eb90a6a98338b481783d7206152fe81290330bc640ea99ed33d00d1154e28b8552a97b141434f54bb8fd612baa5cc07f00fa19ac97c54b78d1e160488047998d2e1e6276ac2891da952d62bc9100a96701fc03d850d09e950aea158550a963130c354531b8c1a4c6aa57c7af295b1f9c23f54ab8a7e1b7278dc6130d913c4678d8f1102f63a5aa4bc509292d52a68c48308a94f01e400a807d004e5222a52c07900fa51fc15254a38b42528640b878aa93f01e403e82fb290d525603c807b2929527608981a4a93720048fe53eda7da1adaa4cc57b0b41525e03f807b0a6213d2a4ac51103fa068a9dbc50310861f743f393b6a927117c240548b80fe01ec285948aa9231204a47c309291b1e3c3f4548b88da13da2ddc5bb0ced522612082aaa90f184415454859076205c2cf548386ce05141b55481855651fe00a802704814e9e9d385e8a63701fc03e931aa8fb1a14a3e515ba2b621baa3cd479062d51f618b947b8d3a51e637a8854a8ef146c26b5475806a019c90b883ea8e707d41b4547180f201ec288946f83ee068a75ac17f02f23ad2a36c83310dd4eee9dd87dca7cb4f9423f546b8c4e194a761c17d1d8551a6163945ea8cf1e1c416828f0619088e11082230ced519633b82230659518e87885190fea201c2a8546180ea0ac48fe545f8426095aa2ec41d06f20f1c9368402a8b7016c10586e0a8b303b41b28300a8af10841bc85b1078d51562d883c4a8a703f43dc545180ee107c4064dd181ae03846e84fe7a1ce15347f3544f81d20a748f2544d8bb609faa25c6870d9151260769447838a033aa22c0ed2887071c067544188720f3aa1fc60d0bf521a64348848a87b15ec87f50fda1fa1a72a1dc57b0b4950e6a1380cf00f60cb24acc91f073e2562903d2070d414d6e9ad83c0a3ff47fc26b54378812180aa1ac0ef01ce3a82a19c035010d50c626883fea41f083c042920f04dd50be0d980fd02c150b691d8446a857202c42154298bc6187aa13c07d059e033aa12c0f701fa3a2aa11c61123c950862ae819b040d507e37286fa8f7301643dc5227836605849138138a4ab4954137541d850a506e107826ea833014c1205417856208341418270a82b0724083813ca7df10c49f754138cae1b1aa08d1530f4d5036a06836ea81f0cc49c0540da61615d2a05c24b205950262bc85a0a80f117424053ff88ba4ffa8ecc57923b1501628f86cb28071544a00c80b10e54ffe36584810fc621ba9fec4c30a2215ba9fdc50f0d7d4fe62878496a7ef0b3c1a853f58a5e102a9f9c46d092d4fc625a93dca7df0e2c1e553ed8e8a06229f5c6790763184435f43a7874e006c1d853e980a60ec29f3c78f060d4f963f38842a7c707542b753e18a364f7e27e8550a7bb142c2368498a7b7181c9c853d98fc2204c2cf865f08fd137629384dca7af11b424e53d582da06929e9c337062d4f4641d88290bd91dbe411876ea79f09e419653cda77e12029e5c6690d7d4f260fe8368a78f0cc419453c58a1a4f0e0b684f2a783146c26c53bf8fce4ef6429869ca7771f8c24053b990961a729dbc84d0902196434e53898a0a4e229dac46d09e149a617a9268a6f313fc9bc53b38c6a18cc06781eb08ae15c29d8c635019d4ebe904835883d707ec0f580cea75b12dc2b653ab825212629d4c11b03114e9e414883aa74b0cc41ac53a384f217f29d0c14f03414e7e35b86550d394e7613c8326a7370d1c9ca539985f6194a9cbc331272b189c36c5393842a09fa9c8c07700ea4dea9c7c84d104d4e360ea836aa7171b4c194538980e601c49c3c1db030d4e1690a9383a6fe1fda9c0c1d506d14dfe426869ca6fb10b422b80cea6f715ec2f6537988be136a9bbc05b0f7a47748d69375a3c2) (q (ReplayFast.packedGroup 6 0x3cfe0a78e569e1b3c347a1814f1e7d3d0e786809707a600847aa86a110a6215440587ab0aaa153c282936b018e02d40308f4308b24c4aa80c5790b3d4c4e06d806100be3e2482890e9203e06b401c820b00ca4aac37c8353237e4c4c1878356a627018482882b321d609427abc26111cd3d5678680970f620184010936b11ce3d0e7a1826104ca4144328902a9e873fc480f82630ca2400279bc78706193c3604b83d3018e02d40318f0d08b23d32786c09707a654647868f27aa363c9a786c0611e5e017c78687b104c23d0c79b887911ce1a8432388531eae202c21282c110c615527a1c0611e5e098401c8f5500be3c343d88f4306a6239c3508853101615542a781ad0a0a4aaa7a1c0611e5e0acc06e820b04c2017c78680c324660c3c37c8f43237e4a0412885b11ead421601180130cf60eb46765061806a473279fc09707a6031c05a906108b23cfa830d061029a025c1e980c7016a4212830c05f20c2056a842c459215941861e987b1098e124c03183d3012e54647c8d0a11dd30f5c84b492faa4e54a204bc3d30f62018cab3892f1ca6263485180971e7a124c2634097925e018cab38e532146429402f8f7100c240c422183d30f62030c089803701ee3e4437d87010e0e1c7c3c0830f211e4184774809702a654040bb9071823e11e4263409780c6018481880b5002641c4a9082b3012e0bb2830c0631ca600dc08980c300be021c41f817702fe05f47e78fa906465404830828520e13e460318e5300c240c4919951b200d24beab3806300be24bc7c88f86925f0f4cab6892f25fa4d727f2c0b5262524be1e987b10886559c30f956b098e11e40a880b500c6004c01b80f71f223f940d6892f1dfa467c0308063209a00dc062811f0e421c8c3a686ff03be48cc8f18353203a4834842492f82fe24ba7c8c61f07a61ec4ab3956d2ad6131c06380c30a7e11b428592fd09393ac67588f9102fa3af2758c17f02f23ac2ab5c3db07a6018cab5556d8c3e0f6cab383d300c6053cab5d2fd218939f613088c29cc319fc363461faace018c73d887f00c238cc65d805f1bee110422180c7018601540118e79029e05446f38e19035a55ac29f854509921b04ab687130e360c3c3e487a11cc21b5473e861f0c42176c2c0925b08ca0ffc2058e74aadb01840318e3305820afc73e86d51cc155ae031805f1bee06b407b80611c66031c06187b905820ae415f8e7d1c7a398436a854309920c8c9658e0aaad31ec4263556787aa0f643d880c70186557c7378e511ce2559c29f846d0a16053c24e48d9818e008c46c556787aa0f6473783d3098d55961bc83fea8a706cca295563825e054aaa9c0611c6e0154743955305821c62ab0c30f1cc9557e1e992fcaaab19ec35f554590961e1c183551f846a182c2d352fd8046004c1d5492f810e4bf408f48d98c1a102a3d8c7b111b21a9c49784bd07a6018c01180132a3e5514729551f87a6008c00983d907aa547aaa6c3d30d4e018c0118013097a26242e889ad075a0eec6a4c98d1ca524be46c85d7124a1a4425e892308ba24bc353955500c222fc2e8954d1266092c2bc8d490f5d55763f0955b900e55662818550aaaf003c0029366aaab140c02f87e71016501c2a881132aa307540a9554d898a24daaa5c2fb06dd55161ec83db075a424aa8fc3ad1ca14d76031935d07b20f6c7a2535d80c6379c1ea8de4a1135514463498d87b20f6c84948e18046004c1d648d98f62018c46c88cb11c2175caa58e7891c3037c46588d310f2018c030805f00aa004c0108241131a175c45f844107b23e142e8813711c2412c829d2330df2093c406498d80c6406c1ec905291b3018c03080130042263446c83d920960984120901a91b3018400980211c6e090471485d111b126360308013004209044c68ff10bae08c4499502986e64d727f7c0611c6a3fbc132902893774ae4183498d8ba2175ca8f48d98462092c4dd47b18f62236484485d71319547612f82611c99415ea508306931b018400980210482263471b90511fe21944322803929c240ac82b826501ba0adcaa78064931b004c01082410ba25474aa68261131a39faaa6ce29203e098caa6551d80c6238412790eb0c8a554c328951d2aa2420aaa9c0631d0e16c473c555180260084120806301ba547480d94e12466553e91782eca1d7030c031805f1f12436418785b121824a04875498d80c238dc00980210ca22632aa6c013004219441209000aa8b092c4be5543818e030caa1498d9c9a097c1208e288f63551418d88d900c6437c030905500be3e2c874898d1d0a031406180550f6221e409b8135061e553486183510d261b5c32485d507e6422c47090d10566037412683bf077a00ec8dd554d91b2018c86f898d2a97174445f83bb11c11ec6131865121150e8e3d883a2a1130c6caa250538bae22fa4c6d54520a64224465824b0ba22632aa4c8cb04c6098418792e0a113265406280c300c20c6c485903f86a20cdc81f505380c21a4c36b90890c8a414a844c8cb0d26552436b82630c8e1a4c36b86452111552634986d70c8a3a02aa2c8d92a8a42caaa3c98d0496232aaa2c0c701861aa4aa1c6930a89550619b88372a7f0d5ca9ec7ab10e954ee286816d034154e63c38308aa4b516ca92880caa6f0eec46555358a260ea2a99c33122d154c614d8300aa5f) (ReplayFast.packedGroup 6 0x32ee06a808693531b041a8488380c6054473c401180c6004473c44a98046004c28783a88023004425b806307a6008c00983a924ca39a21efc1e102ee05fc8e08dd480230f4c06380b508b200421cdc6090d3d00460318e531cf21a9c0318e7707ba394c02f8df71cf2054470c8de70a9a106425184a901c603dc0308e33197626cc1ef80450d3a21246ed888300aa26a41cd84490fb600426f3c0631cf20f7408983d3018e030c73d87b1012e14fc26389b308da142c341849d072e0f7e34e931307bd0f761e980c7016a0f7422c8f452abe018c6f38e531ca20f5472b4de7aabe3d146f34de980c6385c70e83d51c31379e79f8de89bcb0f5471a4ddd9bae0f546e944ab9c8a0f5472543dd9e8a557c255806307ba37e46ee8e190296379a6eecddd1bca052c70b4ddda10a15ac0a78ddca10b0f546f4814b1c3937e61ee8f452abe12ac0318e531ca238541ea856b1cad0f767a2955f0956018c1ee8cb31ca639441ea8f4f1cad0f7625583dd0a2e0754aaf8f451bf23d348424df98aca053c6f44df580be37d41ea8df8a4cb0f4c4ac50859e8a12ac84286be9bd34d746f45085829e32827a6c6bd0c9615c27a3c05f194637d41ea8f4f1bf13d167a384ab00c642147a28f4d0aca49946c286bea4cb1594031814f19de1afa7a6c0c71e8a02d49324f459e8a0f6c7a384ab00c642840a78f4ca10b3d141ed8f47210a3cfc031864b1e9942167a283db2abe018c3258f909e8b3d1caaf84ab00c6424c0a78f44a10714ac401872e9e8f0f4c255955f07ae0f647a3814f07b20f5caaf83dd00c6018402f8f911ede40bcac5865120dd3d1e8428f471ea754647a7c56525ad3d263ed84489e87063c8e04f3f829e12aa79cc3d31bc6561a798c78f06193c3e011801311a7123c1d444ab9e1e0f4c011801f002612ac288850f075204bc4694f278776412a6f5c6830d3912aeac384aa91a7018c6f58f4f07ae3d22255c3dd0a2e018c01095811ea63cc40a58f390956234c86c8fe30a9a3c9a79cc5171e62052c030805f00423cfc1ec90511f124dac253901f04c2232a798c14b0ae53c3e1ee85172ada3c3cac08f531e6212ac2b6814b1e7d3cc6ac08f3100c6234c28b805f004243648418f850832098c159936b203615b40a58fe30a9a220c4314f3180c2017c1ec90511f12562c8434f0f87ba145c02f958d2b0e3cc47a18f0e9e630f74ac884a72ada5614ac695871e62560cac48f389e63145c0308f431e6156461ee958d2b0e145c0318f431e9d563e06e8263056620343dc86f900060192ac6d58500c655b41ee806100be428c7ba903720ea562e253958984c6232aac2ce592b0a561e1e99518ab0b0f746f595838a2e3d0a7a9c0631bd63d3c1ec8f52ab03018cabdce5921460f64856556d87a6018c992957519821944ab383d907ae432aab3cdab07b6366a79fc05f1c3e39fc6fd854d1e1b129c4c444ab80c639e21eec3d30956559c79f957b07ba0f641eb8f0d2ada43442ad90ca9e1b3cfcabd8f0d07b955fe1078244aafb182c11a830d2942169a786c3d307ae435c96b8f0ca1af55d46d14f0d87ae0f641e9802300260eac86543dd8956559c79f957b07ba018c1e990a321b20f6cabe90c48f830ae43aa43ddaaf63cfc03195672afe158c7f180db00c2412c78683dd218a00ec3e0806504c619449ac47c180be018c7c285631fc606b406d80612096031c06280c300aa008c37c86ff0e9e07941a9865121060acc1aa90bb06a24a0429890e126e6102486b43dd887e0e5c1ee95390f8155fe03190deaaf73cfcab384ab00c655ec73c8e5907a639fc1ea957d1cdd21a64349200aafb55b40a58574aaf7559c79f8e850ab6330496b55798eae0942abbc25f2a2555d601180130cf60eb2ab6c023002612541d44f43829615ba79fd567095655b479f855f029e396a79fc4ab2ace55b47a18f3f029e12dc1ea8e512ae70f4c470529f901a4a7a79fc4ab2ada3cfa4acc95912853d0eab68f43095555be27f9492aadb559c255956d07ae0f6c1cb80632ae6157cab7557380c6053c7c8556daace12ac1e980632ada157c0a784b711c2263484b55719fb20f647ed556f829e4292ab6c3d3096e55b283fc65120fd55b6470814f21354bde97b9232aad7098480455679e1a1ec44d989891ea31a0ca544f4380c6053c7294f35aa72212a797c30f21713c9e9b5956b2035234e0318061209512ae1e980630046004c25588d31e9a0eac9ae48d380c612ac7a8805f2ace3c3425580631bce0184796865111a63cd2255c4ab1e1a0f4c7a195191e4d234e13188d29e4f0f6479380611e5e55ae13088d29e870f4c25583d707b23d0cab58f471bc63d4aab5c05f2acf157c2b181549e873d647a58de38046004c6efc4b70751376e10886ee936316c416091e123ba0f1c1be837b062226b634e86ef109112ae6f084ab1bba05446f544ab9bda017c1e981d502aa12ac2af84b71bd223849ae44ab80be376c0308ddf1bda3c341e980c70186018c3d889890a8a14fc4d984c7077612ac236850b135a127434b869d1096204c4d885cf0daa0c3c6f149b1872e15dc2c589a91362181c2cf4f0d87a6031c05a8549012e3c347a184591bd13d0e2a48f42aa53092c47355218af6181c2d04f4387a6031c05a8f0d08b23d0a989c7c510a53d5645681db12313d0e04b8e7f012e)))) (q (q (ReplayFast.packedGroup 6 0x15242b18e850376108c25383110e5e07dc401889f0a5613240ba8e0f02fa47046ec439999821afa11dc23b07a61c8472b801107aa4bf4728423b8476036c06e80d300220f641eb83d30ea641cc8378edd07323f223a9c65100220f641e980632b023e446c48cda84731d4c11c423b80220f64030823b125e40d4919951b201124be1ee803704760194328951b125d1d566ef84588477557c11d47219c460f4c06380b5248e0f74089870d80be0562188c1bb094e04e211dc01107ae018481783d9212e1c043c086f90f8e46fc0628063004219143288e5d20de10942d882b704c60bb43aa861d0502513482f401187a6031c05a8063002208ec188870d2abe263492390a08e1b0f7402f831102260562188d55f06210ff637d871f016a008c00991c1075205dc1fe4399aaea02d4009933b25ad0c4611d801100c60e640a883108733192c03183d302a236b48879518862343141ed90d8847700441ee806300c208ec7e78fbf06223f341cc83df054239f47dc43df816a004c8f2439980c600dc75e80d307320f7c384808687bf0e64031805f1eb603dc01b83d30e42047c23c88e10ca23f641ed8fe08733018c75e805f1eb601847df8eb107320c3c7ea4399818a02d4031835f06463f1c914806100c63efc10782b901a61c34137431187ba018c02f823b1eb601847df801123c60acc37c8765061e3f5418883991d7a3ac4191941d1f8d0e661ee80110476018c188817700c23efc8f187010f020acc13180dd016a004c93d80928623018c02f8f5b01ee01847df91e30df21bec38f870701ba00dc1e98055023e11e44708fd90732021c6ed8ebd1f8e488c7dc887f28b508ee00883d300c6017c1ef83110476364c0d681af1ee23e0c1ed80971efa3e1435388e128fa12dc4d94d9380220f741e9806300c2017c6c990491f0642048f182630566436443c83809b2700441ee80db006e0f4c031806100be0f6c04b81e10e9a1bf43908df923c63d946c990409bf3018c02f90791ed6364e47080f707fb11e408f423b9c4608ec04b801107b60ff418883dd01b600dc1e980630046004c71a80f7035a364c1af81e10e9a1c8408f847907520c7486284c32a99025e2a480969b270ff4008823b07b637e41ee83d31c6a03dc18880db006e044c06280631b260d4c72384790a26047c0d38723241a1bfc1879233201d391e1e9801104760f6c1fe8df91c6a018c011801307520c3c85a4df980c60f4c0308023002635446fc90409c6b018c02f8023002634047be8df9aa6a4c926c9c0db006e018c0d681df061e1d3485a8721023e11e4470423b87fa0b6c18883df00220f74031806100be42848248f831bf208ec1af8f2e8477018c6c98fb11c6a0f4c06280b5060218440308063209236ac32386bf21ba065c1608ef900e208ea71ac06321b1364e02f8063285e3e0a1fec2db06220f7c00883dd0226018c030805f02aa0ff46c990491f063ec4a178df9835a036c39a87310dfa48cc18792e49b2721dc00883dd01b600dc1e9805507b638d42a48e47036210640f0874d0e921bf44068065049237e21fec87700220f7406d83d300aa0ff41ed8df91b2638d42a48e47036210649674df980c601846a88cdb2081364e03182bf1b260c8c3238df89b27018c6c990b519b73c3c99243fd90ee018c030904904760afc15c90b90646419a11dc05f00c63e0c030904901b600dc0098021070248cc80c823b05020a8414d8ef9241e419a1c0c1ad01ee036c01b80550df21bec37f8725101a1c7c3a78845023e078423c85490a3a55a2188c3df00220f7406d80b500c60184009817702fe05e418890491df23ec404982810702474414e901920ce48cc10582b924a90e0602f80631f06018482490811cd2478c18786f921721d94191941b20cd0c461ee817f02ee018c05a805f00260c448e08ea8862305dc1ee817f00c602d40308013062247047674311835a0f7407b817700220f6c725817f01b600dc03183d300aa3f9466d8ef319b23bec78793251dc239a48f1830f0df21bec1888eed0e4a0c8c4228ed700ea4b046ed880d08ca0ff42c383809cd3018c15982bf057241dc191905a9c9705dc03180b5002647047584e47896e130c44d889f115a11743418e3d895a1fc49de4e35812e2292711c3dd0226017c0a943df87be06b402f806303623e1c1ee81132b0e157c0aa43df87a6031c05a83df08b1387607b82470dcd385e183948d228537e616082b920d50f7e00883dd07be1d3437e806300c237e46a88f4f209537e606d811300be48cc4418f4f02a9220e03180130042090469a472d80264b0a1efc5490022036c0f080c302ee007c03183dd07be3ac40ba850902fe1cb477d855f1e991cb60318cd90d7d0f7e0bb8fe48023018c1ee8e53002239e44418e190e5a0f7c73b856500c632e496b43df8a92018c02f8df7035a03dc09c87290e9a02d400980e307bd1cb6031805f1bee0f747298011110638640d680f702721ca43a683d32a3239dc071809703c205dc0bf872d1ba9025e2a680968e5b018c02f8df7035a03dc09c872d0f0202d400980930502385c6fc8e3c9c2f018c02f8df7035a03dc09c87270eb2018471982b9283537e605a801301260a0403080631c66379c14e8e231c8e097c15980e105d932ee0bf8cba9bcf02d4009829f0125376e03a820f0dc9) (q (ReplayFast.packedGroup 6 0x12ae1ea8e80895313fc22f847e888743e436343fd841655da1ccc6f30d41025eaaf809684d707847a48750847746b412840ab89da05d204bc0ab073208ec1ee801107a6031c05a826b012e11640a8887f07fa03dc2af84b724ca06b40308e311c8a39c415980e1094e108c3dc43fd87a6329c7a943b98aca1afa1dac1ad01c21ee21c0c67b0cf2131a04bc01101560e0413584ab05660e6411d81511bd203840d683dd01ee015404b8e6d06e601141fe844307720ed40ef8ddb0dca05dc0bf8e3f041637746f38e26888701d4039887b1c7e3834191836a87fb0e0415980e106aa398ca7c8e6d008a0dcc0d6838101ee01541da87071bb61b9471f820b1c4e32ec9118ddc876b1c9c1da8712812f0044055838104d612ac1598399047605446f480e1035a0f7407b80b500260f5404b844306aa397c1fe81e102ee05fc8e08ddc88870acc07081ad00aa07941dc807500e60c3c71d8e090646397a1fec1ad01ee01541dc807500e638ec1918e0887731d343a48729101a0ed61dc813884d70044055823b0732194432383b5084a0e042d881511bd206b4009826b1cda038c1fe807500e238eca278dd287fb0b0406280c300aa1c6c18787a11cbe0ede310835f135109ae00880ab04760e643288647076a0e0435382db07aa0edc13588c2876f004c03a80711c7e513c6eb426b87ba0044055805504d6259a1dace8307aa39ca135c2c10b62109407b8373008a38744188621240221443b0826b04161ba43958311061e21a21c0c0611bca38c2055c381015600441eb8399047605441e98061076a0edc7de43b58156194405583991e720ed21dbc0c7016a008c0098754876b0e0400883d707ba0e6411d815101ee3f2c35391e304c60acc37c87250f8e239c188830f10d23f747e988ed0daa3f7c2129258870302ac00883d707ba0e641e980c7016a01541da838108b2036c07b8023002615242af84b7076e0ea40d680f707fa1ca43a681e102fe194476f43b78a9206b406d80b500264bf41db83fd862241fa1dac1ad01b602ac00883d707ba0e6407b83d300c254642af84b7076a0ff418892fd208d0ff62a480db016a004c1dbc7290e9a467c0f043b58732157c2a481ad07ba03dc00880612ae63b34823817f23720c42055c01107b20f5c1ee8037073208ec0a883d30c3e110c25483b501b602ac1db83fd00ca4c94a8d8fee87fb0f641eb806107fa410a1dbc0db07a60f5c1ec861f00aa0e04a8d83b707fa4c9483d43b7a4660eda1fec3d3006e03dc1fe4381835a036c07b91e304c60acc37c86fd0e4a46fc42283bb07724dd2055d51b01ee02ac06d83d9018e030c0308ed11d8e098491986f90e4a46fc1888845061e3c141dd8ef10a8a544436a8f0681571a9c06d83d307ae0f6430f803701ee05fc055838100ca1bec38f907087034c947f740ab81b60f4c1eb83d90c3e00dc07b805501560e048f183b7a64a3ffa1c0c17f00e206b406d86ff07021d3c15982bf25c502ae03880aa876b0f4c1eb806325fa55c2055c20b015648cc1da941e8157082c130807101a648cc37c8725237e516c09c83b701560942254c3dd002208ec1cc844307ae05441e980630046004c25488d32ae112a61cc83d31e1e0e6411d86a709f60f4c2548513098d12a61cc823b00220f5c1ec86a71b42018482181ad01b60f7405a80550026470477a807102fe229445686a110a6202c2a78423094e563c4d8907b0c8e433a221c3d907ae05441e980c70186008c00f84430a1212a4288855902ea10247ed90cd1f5e432425384d12595110e25b83d307ae0f6430f8443264a1d4a444c8c7023622223a9c02300260eb483d461faaea367a221c4b707b20f5c1e9844300c2098c4709042888712dc0a8951b01ba00dc03286f9237e1c9407b80612ae60f641eb90431fb6404c159884504160eec128439987ba03dc008811307a601841cc83d707b2435c221861f20a2432c25494e3264a421c8f1826305661be439291bf2a36407c1058251062243ac874461f87ba044c02f861f02a91c860bf81791d6d187eaaf84430ac60e6400883d700c2411486886512b1641f2221c3dd073200441eb803701ee08ec08983d3018602d4030805f0046004c221861f094e0c44393899302aa1c7c18d8207121605dc08f954908f20eb4822461f8022110c30f839907ba0f6411d811300c2017c3d8815503aa155440787ab2b0e41443908919061e0d62390c06120a20d94843826311cd187e4d98f0d0f61110e1e980c7016a1164008839907b20f5c86583dd02260f4c06380c30886129c874853f27ba2382221c3dd073200441ec803701ee044c02f89890d42055442981d5101615542ab83110a06141497d872687330f74089805f02aa0f4c00887211cfe0f547378443095208ec20b875300c238dc06280c3016a0c3c73283510d8215b4940861f26ae383c0398399036624bc726439987a600443908e7f07aa39bc22184a90c9a0e62497c0e52aa5187e0fb8443847600443908cdb07ba03dc73f84170ea6031c06180b500aa081c0bb892f0886187c05887b90e6e129c742942f223a05b4707461f84761c8473f81bb026e187c4c44cdb80c238dc15982c11c9a191c74344438886254a497c07100e637640c78e0e8ea7018471b83612ac11c8600883dd07a6031c05a845901ee030c05a801f0026) (ReplayFast.packedGroup 6 0x9b49e883fb27da13949fe8faf289a2f3aa11c78d0f1e1f9c35b865d09050f761ee8b76a7fb50745e544e58cf21a4c7d892d10dae0c7c27294e8a7db09b41fd93ed17963ebc5e753eda7a20feca1192d10a1209b49f68faf14362d4c7d78bdd17e64ff460453ed84da4fb45b88c4d192231e451f93fd88ba076c28f93fd2ab54fb65a7826d28aa28dc9f68a2b1486147c4368ef0a8ab046c5f78bd917fe076c28f955d1dc1508e13693d107f6508ca26cfaf2893286c08d8c072877532ca54542384da4f441fd941da83a046c50b541da83a2ff2a10cc8f189a3f7c51f541da9961a744258bd908ba4ff2a0dc51f2855501e1c5843108154ff63f084810236286c9f6c8252546285a9e8c50d1fc305b47f04e5f9cbe1b6a9e1c60710594f062319100a77b0cdc60f5391864e072c0ba538f80260084a445383863a054a9bfc6ad0af6181c9bdd12d0b414dd6356857b0c0e539285ad0b50d39435e30a90d6a6cb1a2429386f6a29b291c5bd81db22994a3e065835096c7212c3fa8b62a28f15448a3869c96d301fc24b8499070a4a3a5b1cb6921e22d8a9aec51f18754d5e628946318d94cee1c2933aa6a7209c40a94cca67712f424b5319802224fa980c011127923fe00888fea5f70cdc9d752e5802224e2971c6830d3d4b2e0898308a587117441952c184da3eba958c68318a14a8e303937a8d931a2c19b86c883cf079c0675281872e5332932c0ef034549563fd88730d8d491e9348652a4831ab42c08681135948a63f38818a44f440c9bc520f8d2e173a904d383210d478e95c83088de30ce437851b988be1ab42c086870bde46ce4198826a33f072408381749fcb0cc47f2869ca2c743c48b18ee0a29b0cc489ec789061143e664c8c710d564372875c67f1bf143a60af8328a1bb440c8434e158d4e385286bc5270776438a867c785060d432628d851f181942e67d78b74a16b3cdc425508788be530a842c45f298619fc9c1508188fe12b41ea854ea0ff149caa0507d8d264cd283dd0f70d9541e68249334a0ef0cc44345071861250441ae506b869e4142833cb6528c62d8282fc0e5249d3f767ee835c9fbf11747ef505b80360902828c6db2093198c35f5047886a194a6f4cde902b5410e17c82aca0834ac41ad5019877616ca2f7c5810c2a17ba807c6cb280255627ffc11b1dc13ff61cf91429fdf12fc2b64fdf82363f7a7f2d20922ed3f8627986670d7d3f7e34193cc9fbb4dfc3d34fdb83b64eba79acf350d413f6641488710d913f563c783089fa7454c1844fcd8d5a4f427e5d38f0d413f2633f90fe9f8f046c7dec485291a0c32491c01112453ee60ed81849f631a4c36d4faf8d5a181c2bd93d09f2f046c9f64f918d563e2633f869e9a4334842a68dc49f0b0c746c54f8381be542a7bfc42129f90b9615882e49efb014c9a94f7181aa4c027b6c6b929113dae06f95149ecf01c4a7f4f61839a4d5a432c41b10c91bb606f86ec9c1303b470447538c1e1d4a6edc05b1bb53d6e0db94fa9ea7181ca674f4f81d6508a7a6c1f727f93d2621294549e8f03640434f45838e508279fc2c928913ce607e92269e5f00f49b244dd88c61372787c4fd27813c3606c93189e0f0aec137485f81c6217a42ec0e110b9216620e885890af017442b484f806a213a75ec50d1d7939162858e449e0b087412c49d180a627424d8c415136123860e688e09df30734055461f81d2187a65dc03d19753bd6303943a9ba303746e84ef1866e20da776c1d325013b862819406907f034c41f44eb839a13aa76fc6110c1a3b5c76f80bb0132479475b801b081d3b7e308860d1dae47a42058eb70036026a76bce7d1d9a4792768d1e9081611b41c2849c9d9f47a4205839127853b3600c801b04fe03342054ec78d7a1b5c36e866d064613ca761c5b10dc53af60b684f49d6f1af4754c16d1d0713cc33a832c9c971af47254e7d817202ec13f802f081539de21d8e4985a2033a712ce491c4a098c7fe4e4984be09847244e6d886e4dba734c1290939398e355883a9cbf19bc1934e5d846a0a5a725c4b30ad9391e0fe94c89c8b05b44d94e3f8426471a71ac95b0c221814038807511e2183411a8961052e1dbc9c84e318d7a125c33686a89c4f20542d04e23a70643c270ec22f0c165022707c2c704b53836015801704811c5638a800100164d6a704c365040d37ee10982589bf34e3c34e4df5a366019a6f4d30302b9379e07580989bcb0a0c95146e3aaae1b8a6f1c43b03a61b542a14ddf809e04ba6eec4ff0a0e284a390c7211d863e5a6ebc50f0931374e196829b227936865ca811b1415364e08d93fe99b70e7c537492f806a24ba4e8c29b243d26ce23684f2888719fc22149b186ea0ffa4d4c5c32a0d262610d914c925f034c92048e1886613b42a148d391a608b411889ec91a7274411a89e0914b14441d84755839e0d423a9c279054d187e14e8093809a024a2acc07301fa06cc8dd43dd8d0215e4a6e869c812f16c4a8740118ab2025c00883dd00be018430f8f672a363d8410583d91f1219447b682b304c6478c3a986f88c3f017c6fd4559812e187c00895872abe156230fc09700220f4c30f875507ae3d3c02f957519fd21fe13182b3239921ee37c80648eab025c00883d325fa3d1a3a9d1bf2a6e094230fc3d30022025c6f1855980be37d41eb83d91efd))) (q (ReplayFast.packedGroup 6 0x1174a48500f8a3e403aac9d54d164556462bd86ad0d160c1c3c58785102e1bbc23d8ef4ab1b08d48f6558b846a479a9c6c69d1096204c3c3847d9dea11f4186512b8c1644aa7e4d14f2719339e0ea835c93df1a4c36b4185830a27bc6738bcf1c4e0fecac58bcb0af62b8c7e48bd0ab17389cac4d4d7179615ec5718bcd2b0f08d4ac2c68f21fd5136347869e99cf06144f7944d19ce286c1fd944d2ae7535cab98e27142e15ec4f58a1d1f9308d43498fc9060d55ce50b95852ae61a0450c55859c4e1ab43ee91532ac355844f5544d8a1a41e47674ce793de51340c295850236141c5fd948902ee2bbc184823509ca1e3c20586b7005e00b400d8243025e339aac2c1852b053f267e4878aab07389cac0c6ad0a0e3f52abbc11b061153ee08d850728753f2641486d70c26179a4f7d4fb030a27bcabb8bd315c62f3c27d8fc925a22f427e4cbcb046a15ec35a8fc8aaef3aa42838a1f143613ecabb92d1143955de2838a170cfe55ce28389eb046a15ec35a90fea9f753ec5e794fb030a55caabac43f0c26194aab9d57317a60fec71386ad107620a45248bcd0ba22f42ab9d44917a555c6aa68bcaaadb08d49bf550f8d5a3e22a7dc9ef1d52543ca7d8a1aaad3287c5248a18a9f727bc754950f29f61ab4a7e883b10520fec50e8a1f1492174450c54fb9d5253eaab0ca172a9b08d418354fb8d5a53ea754c50d1d51543e0c2950f2a9953d61c894f4aa6b2bbca44953517f5557e3568af11816300c304955d907620a4524550f830a543a7f7c4511fdd543e741955302361ab4713883b10521adc3c783fb2a162924a87955b97fa17445fc550b8d5a389c35b878f2a15554e3568e27107620a41fd8af315e229242e88aecaa17543c5ff54498d5a3e24713c6072891139606680bb09c929262c086150bcd27be0c283fb04da27bc5248e26a8c73b5c03f8ecf02da068c06680cb22aa07d41a84e278d6a2f3c5718bcb0af64a8c11a8e27104d29264f784fb25a2141ca318a491fc2286aa31cfe1143929261fd826d030a3b5c4f784fb0a06141c52492a3104e1a6c9e89462a71f0d448aa4a49942e4e3c5f749ef93de2f3c13683fb1f5e2f2a4f7c18504da0feca8593d12aa6522452489ef147e1aacaabc235220d554e9e8906aaa170614a85954da91254de08d953717f55526a878b32aa6f2bbca9acc092a3308d4355932aaa1709b41fd950aaa1f08d4186550b8d5a046c7d7944922d952265fd860b15dd51be101856ea8931824575538f82da51ba835cfaf142d414628492d089cb0c048234185830a13ec9e884e520a241ac35f834d0cce13cc191938f1fb73f6c50790eb8a0a2f227edc5030a0e2852272d3d1030a13ec96883fb09ca542c8758bcf17a22d1c50786b50a0a2f245e9948d0cd20c9c5e583310af63f6c90050eb89f64b4435a85030a0e285450d8a1f143a27cca46867f0cd20c9c50b83310af61a747edc84b10aa20943d585e706ae184c16d8653054e0aa422b92be89cb4f440c283fb04da13ec96884e5179e2f445e98bcb21d64a8a272c4fb25a2141c50d8a1f143a19fc50b8df92545061603f93d109ca061496884e706560cb41818fdb289241f42058023003649a412082a6a893543ca8583509fb702dc065840b00364704a444185830a4f44272950f2892397ca268331069e4e3c5e88b47141e3f6c5e4551583b648aaa24c185179e06145e886ad17a62f2c3038f88a29b076c97d4f979e62206a0c2d3d109ca543c0c28e5f289a0cc41a7938f1f2e453408d8a4713fe1a8442588550f0e1eaca24514da87645346424f97a7a20614a2694d70d5a3e5ca8a8a0113fa1604340869d109620f422e89f4aa2b13949e881851cbe3e5c19886ad29fa1adc3d5878f28930d5c16d94e3054d4e3e03f850920f2102c01180cf24d2115c15493710ae13e5e356811b1d0653fc8b64185a7a20614a244e83823650ea0c2d3d1030a1ab4a7e92071439062e3038b4e830b1ab4272807f03161424741815f02e2046ca1d94ff0d6e3e5c3a28081030a0aa49c781d50ae210a4934418b83162fd408d94cf17ed062e272950b0315543e05c80cd05ea102c154801b2381542e17d9047054e0aa4205804b005e0902a65c33722794ede35692069fab1adc08d8fd486b7181c5f7418b89ca4f440c58c071436532c5a9418b89ca4f449db8a1d16aa53fc35681db0d6e046c3d587451f72062c0af808106560aa4198835aa9ff181c5fe53b78d5a13949e893b729f753f490353b7a996046c9db54cba9960b6ca7d94e486b70b6c1ad54fd8c0e285a9dbc6ad169e181c9db54fb844e0a9aa7cc61526e953a61ac861306621b72a65c11b29965152a72c11b299642d2a71c227060d523628486bea8ab076c7ee50478852411a7dec231281113962729455179e09b41fd8fae89cb515413693d107f613947d785d71436046c5448b8b04620e7c7de44e5a8aa1394a26826d27a20fec7d78c091436523460354cf8cfe52a2a31c57b0d5a287450f867f10661174508545589ca51349e894551852324451f811b0d16518c64792d10a1231e4184878d0fce3b84626545597961394a2693d107f6533c2e88a1717fe2fe408d9454a99f1394a2693d117fa285c5ff948d8cfe518e08d94a8a8ab09b42f78fd3104d51361a390510db6139c9fec66f22754fb6214840a89cb) (q (ReplayFast.packedGroup 6 0x14541208edf185e319276fc197053a0cb2632d535066231940ea82ab0646067c089910916d62d848b18b6498cb41048338b6a985f53fc5f28bf908be490256ac4ff17c90e6e89694cc8533061414c861123d2103c066802f04fe10a435e839b0ae2032c101802d03ee283a1cdc299030a18141fd839b18121aaca9a8bf321ba2fa21cdc18505320e6c2e8860507f63b7c56a9535185e3194356953521ba2fc276fc6051dbd405e0fa81a69dbf1ab42e8953517da117ca5b8c048737061414c95350c2218141fd839b1812421c76f8bf29d8f0c9c33785eba38e173a14cd0170bd619e414c8ec70d7e144450d5017830a0a642f5913923d2103c214802f00360e1412085d718122fa45fd90f9202e149c28d8c44a02f405c86690c71ce208c41ec8a7aa1f30e7c5c545eb9d8e0a642f58185081a56cc50d50878d56377458b8c6918e2182c7c450859bba31cc59986af20d7182caab4edfa10a43e22f5c18505320fec6048be90bd62fca6eec4ff0a0631822f5d085180d0a6614c8ec7030a0fec2f58ddd081a556c7238e270ba2234c76f857b0b42204441195689dbf290c5188c65147937761fd8e272a6a17446ee956d15e62b9c6328aec9bbb2b545ff4c6588be1ab42c08687236629222f5c2990cf23b1c0c283fb0d7e13ec8f4840f019a032c2148435005a4e642f58511141e09b483545eb8cf21afc27d83fb23d203340658429086a4e642e885eb15aa30bcad6908729f22fc2617d4f917cd2b565f28bef17f2146c3438c6510da20ba2f5cc2f17d90a660c2839b081a3b1c14c83fb23d2103c0669047005e09fc76f8ad509f613fc6ee857115ce2fac0ea81fd0bd62d2a56ac2db1dbe512456a8e4714392b5671386ad143a1444a6486bf03aa19a4193833120822dccab68ad485330e6c7638185053256c2adac57b0462168214cc3fb23d203340658429086a0a6435a84ff17d62a045f2867f046250f214cd3992b6a2faca7f86ad10860a6476755b59f2253f4ad9c1f7299156c60c28edf9dbe56be27f8bec9dbf302c76f93b6985f3b7c3568c2f10860a6613687fb26f2057c14c4edf8c0e2ffa632c58108be1ab441e482f8c2a1a1c36346c388be4f921cdc6ad030a0fec4178c6507363b7c303857b17d613fc22f95ad09aa4dd442d86c30ddd56b630386ad22053b7e63584ff1dbd0e6e1fd867f073656b422f857b0d5a26b2ad6c67f2b5a562c58855ad8a0655b4573439b8d5a0e6c27f845f210a2c74304885b22c21354ad4c52718850e6e33f86ad18ba2c4c281839aab4b08bc87f4c6598163194acfc6ad1c4e481aac4d56d15e5482682391e8905f061441783fb2a6a48245fa94ff0d5a43745f55209aa6a4824ac2c35b1f21482633f920917ca554e3038f90aa6b13fc2818be2905f06144174c6589fe140c632482f87f647a42098c0b17ee2ffc14086070a061ab47d787dd26ea454c42682bd231e1884417875904de08341834ec7aaa63b1ca9a5549805e09fa895cc7319222cccaa486af225554d608d85072a69556e27291e8a997076ca655553830a47a4214843527323b1c83fcc09208e0b6c5a98be920fe2f72a85c15f065546e69bf823114be174452d4edf8d5a31ec5948c6b0c124372763c11b0d5a141c0c28ec71c4e1f748a9884d0fc60c2c240865908be1a74aa98235045a2aba763c185081e00b48f484350852032c066850702ee0fec9cc8a0f04da3ebc7638ecf0ba230bc5f291b917f13b3e7d78bfc9d8f0fec0bb91e9085210d49cc840f005a032c0668a0f04da1a6c2838faf02ee5072617cfaf17fd283e0ba829986a20caa0c2c1850c0a1ae435e86111d8e0a64a6b95a5141e2bfc6148c2f186608d4acd4a0fab122f4214ccec7179e0614308959f1d8e283c76f81851d8e2f2c76782350c0a2f4414c8b472a16556c875550b8d5a441a14cc57b14fa08d430282e30532206c2d0544d845a2a5276fcec7030a18147678bcb17a619fc76f4fd5904e2054a044edf846a50f2767c61115c53b1e0c286bd0d72542cad28eb71d8e286ca7d8c069d8f0614a858eb70d7a1ae4ad28fd5289a2874a6b8edf0c0a56a42bd82352b093ade35e8eb71d9e10d47635585ab0a2862ad4c6bd2b5a285aa26c61115e21ab446c807f29ae184430289eb15da56a4a26850315d156b60b681a52b57044c79a55a98d7a567475b93b31d8d569e46c861100fe1b7472f84350c6a39f406755a58d263ec483e86d7081617d41c884f3064219da7eac5070d5a06143028fd4aa6f11449aa550b830a1844acf950b1436184430285072a6d5606a478484aab71af4261946eaa1756040c286112b3e542c1fd95a52ab6285c11a8a1f0cfe285c2bd860521fd569650b8605143255a441388151c3a275aaadc5d11439542eac081850c0a542caad82350236141c356932aaab7141c35683fb107620a45248e832ab5542e308811b0a0e542aac0c1850c22567c302958113d5568e1188a60ab43147c363559f8d7a518c75b4ffb8c9a3fea7f7c6bd1fdd56760b8834f09e619b436d559b8af2561283dc68f0ddd4066194869d066241ec42447798b02185480c42998f561de43c7835d2b360a622f5c6090cfe1a744258855104a1eac1ae82db0ca6184c2f5828323d9566e0bf830ca103202c3f887e70d124202accc51f0ded420622e851f2101565ea478ee0ab2b) (ReplayFast.packedGroup 6 0x3f32aaec5010a0a2c44ac38c5eaa1f0cc419554558fba454c7ead2cb09391bce725818523d2103c21a950f0c2242e47ea93350dba411c33e833105b61bcc5a750b98a1e55727eac177019603340168a0f04da556c30883fb208e0b6c7ea867f2b0a51545a74fd59faa42e2aadc4fb0a021414aae8be2aa1f103c016817723d2032c0ba802f019a09fc9bad375266a19bc1965375881e00bc8f480cd04fe00b40658a0ea6af19cc1934fd598fa076c9ab4e4b9faa0614236850b0cf61afc30886050d5a392c5fe857b26ea1f7452f82310b494dd60c28fd50a1619ec35f860517fa392c11a857b0a1611b435687dd0b4b454c40a830b2ab61692725c67b0a161afc72294491c9612dcad34fd5a6ea3f540c295b10cf6142c35f86052a1d56c6236850b09e605c433d86bf27321844ac48bfeaac3044c0c44fd5830a11b428584f302e219ec35f93990c2239147ea8a1f0cfe1a7442587872ac1569e285846d092e4f74ac1c3852a9301441d54a49943227ac11a8a489fab0614236850b09e605c433d86bf273218447228fd51c96552433f850b08da55cc1c283ab00a24272ab9c49d2ae3044ca54554997fe53a6ac68af29c9711447254fd58a0a3f545fb5399868e569a7ead0170a0a2ba411a867f2b064ee2524cfd514914dd60c2846d0a1613cc722954926ea55a4a245375830a3914aa48a1d2a922d540c2846d0a1613ccab495712a920fec5fa86070d5a4e640ed882d26ea1e94a74557197fa5526aa481851c8a55ccab855838a1611b4ac155ad845a2adaab9c46d0a1613ccab495732b3f405cac689eaab07204c3c38ef52ab60c32ab9d0170a0a1bc6ac68ae88233076c33f869d1096214c42a873d10161eac7dc93870aa2155c8bb81190832149406c86f0aae35524acf5569aaba102c0178023003612dc5b4555d88524eb2aadc39702261272aaad4a306195526308818529cb142caaa5449943a4ef62828bf4a73353fc356882d0f4a210c40581db0aa2302c28f8c4f26ea1b141ac51ab8976126285fc0e107f9405e5f78505142d314e5a6850513e530365fb8505143d2d8e0ed90a696af142c2368053009e127214cd18b02be4f1a0c2c299030a2f3a413c337221106166298299030a2d5c8f484350ba210a4763916320fa1ab41fd8bd3181a2f342c0868714922d8c413883309962f1a606c6ad181a5574613956d15f93fbe30a8a492356512a606cc2d2ada2c0a5abc18523d20334629907d01960d4421a91390ba20a641fd94e509ca405c7f78bd327322d5c60c93bd181a2e4430a83bb217d4e665e68b7f21ae2f1280bd017185f30bc5e35017a2c61ab4a2487dd2732454c40a83070506405aa72d07d0cf2184435f904709f60b6ca24d1630d5a2d1c3ee910922a60cdc1838c2d04622a729cccfaf1f9a160461351638c0e2f2a80bcafb14a6181cada4c5398a6458c14c8185227247a420780cd085210d4017802d00360e4c763827f17a21a1421484351d8e02ec8f280cb019a0feca2486bd273217ac337832d02ea4ee43c383090226405aa56c46315e94e667639398a89310a421a8ec71c4e033435683fb273217ac33186bf09f61a7a9ccc69d10961e1cab88afb160637e457e4ec78c224e62629cc5305322d1a629cc53053206148f48435266a1b7433e83311d8e2f4421493c10d7a15c40ea93ae9d8f1ab476393c10c0a2f1c617869ea783411c8d9c2db0de53b1e3568c1d29fe30ac6128c130af613f49e046f38de61a72629c299168e0a645e89449030a46cc14c840d22720fec8f4840f019a10d4017839317a619fc6fc8bcd18a613ec2b881d50d3a212c42a88250f564a8c1ac826d06623b1a6fcc67f0c0e37e4524544985322f2aa10d1492401507619b92e0a49b181c87e94cca367061414c91b3179549062318c12a3672f1c6178c53a6fe08c453e4c2f89fa2f225b1ca49235620ba14cc299030a46cc5b14b7b846a0b8c9704b6f8d021a0c6294b638532458c617818523d24cd433786630cfa10d436e833116c6103c01780cd04fe0fec196815f180e1a7442587f526f22fa25b1d1e907f6184435f904709f60b6c5b1851128422dbc5bd8a6b13fe08c4a724b6f86ae1e9c426869d159208c49704b6385b649045bd8b6f16c61a72920c3570f4a1e9c3fa884d0d3a321462b90f118e130be14c9163185e06148d94edf873e3b7ca665227873e3d4c76fd4ad103130be0c28c2f081a0a648f4840f019a00bc913827f1dbd421e2889240a0f3117461f4edf886a1b7419893350cfa19bc1fd90790d7a15c419681d502be3b7c27f8b4b275e2faa76fce270d5a421c76f5079a0f2560cab950798a2241e2920c1750659489e14c818523d2103c99a86630cde30bc01680cb07f6184435f84fb0a2205d4196826d1f5e50728d9d07d23d1458e0c28347249a1b72896c2350462293286ec3470dba397c21a86352a921042617c299030a0fec8f4840f019a4cd483e802f0cde19f461786050c2209fc196815f2a6a4374356869ea1bb54d4356922717d5421e356956d105a212c34e8af09dbf210c41687fb10964de434e8c6a985f061414c91e9086a1b741a3840f005e006c1fd90471dbe30ba833c19705553b7e99a86630cde02ec06683012a6a1afc28a82411dbe319696082aa985f4cd41a386630cde41f405d80cd29ae0c0416d86ad0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ff68f493c1886610d44f753ad886615129cfc9f50342069400c81f923c94e66194832b00fa4bc29bac07b00fa0caa9aec16913e94cee7eb90c10a9a430a978c303060a00c286dc32b065201f433790daa4b74ff486a51b9868e0da2895c3310db543b635786ad18e1438e42a939ea1bb0b1413f50db868e455419590d785a21b6286ac3470db543361c2840aa03b144c80e50b58d5a4b8a83fc26d2a1541f60fc836a9fab116c7ea50718192074c8aa46598d920cdca9f45ed89fa1ab442d9161107620a428d8f0f2986057c32f86590bda1bdc136950e8ee7147c22142958ee61e9c1ab835d0662075419381a704da020414a501d897a257a7f2c6ab0d5e31ca76bc50d1dae06927e9d3e50b36440214bc7dd1076454c3ba830b052e0204a4e4fcd822607540d04fb9845a0c1a361c6af0d853a064168e4b8f4a0d7260dc50309fa306a632c4bd180d2dbe144830c93ef45b4272c6552951090eaa292008233061408c89f7023247a421a8429081a090c3088ec709ca301c83e907e89cb04648f484350852090c7638611081a2fcc27293350dba19f419893c116a51396206811917d21034604811923d210d4214840d1d8e2d4c28d833710d1103e86690db07ae3a02121c119081e006c0179139081a06141fd824329122dbc27290dd1c9631945f486af25e22f72725cc61190a2c8463c8c870ba2175c11a8c4518fe2ecc29383bb20391396a4491e917e63194272907d18e22cc464786af2aad13968f4840f07222fcc6329489019a0e14065807f07f6139435e8351093a4554089815f22562fa478786ab22052dbe2068119081e522401791e9019a0e4c0168435019644e40c2807f07f6392c86e8bf318ca3ee40ba915513120cc45f486af10b645848788c5916de146c37b4fb998ca103ca4483850722144c24e811322561aac8b64e4b881a0464207802f23d2033413f802d01960614725817526e9392ea44840f070a0e44289849d02262fcc63294550d5e195458b90b518d1319627e8be892bf04a424f4119830a142c08c846d2ad213ca08cc1851c960462379cb330c1632421eec4bd27b904660c2840d02322fcc6038e451436142c23684f302e219ec35f93990a0a19ec28586bf0c0a3e446044119830a3914206850b0cf604641d88c0717e6286ca6b850b08da13cc0af8c6502263b4424e8435266a0e5c36e867d1fca0f7208cc40d030a1bcc603850b08da13cc7228a1b17e60a045a9850502be30244af81188de710343798c0698cb27fc6328b5293ff3f4c39f46f3830a1034236850b1c8a13cc0af8bf30de63ee44ff46f38a1611b4279815f0de62d4a7dcca1b0de714143798c0895a75284a0443dd96e22b4c30583dc98cb14147dc4bbd83b60b8c83846f38cfe076c7c8869d1096215439e87ab270e0d7414688f9023110360c286f3177a143c25a856d08521034205846d070a4fe25dec6f3030a3f3489c91e9081e02ec017801b070a174492d86bd09f6144c8e08241085210d42eb907d07f62ef486a83fb18ca55b434d83fb29f246e286ad56d18ca2bca5decbbd21ae42e45fc861521aa438c87683d5170d496e7e681850de6103c1c8933aa1af2ec46218c7721ae31725dec6ad18da31446468bbd18fa1464231858124b542e628d935c9f9b06143798e4b8bae388e25e95a6946b0cdc36549f9846a08c452c46f3830a392c37989f78a1e10349d646f39c96103c8f489f7266a19bca6b86f31bf20e440c2867b07f628d428986bf0c0a184435687dd10b6454c8b089f90af6564c76790f11c462c32767d54d163127e663589f918f528d620791e91bf200b406583fb02ea0cb413694ff1d9d27de725840f070a0e440c289f714693b3e7d78fcd0b02322a6fccbeb09fa2fd251ace4b23d210d42148df91d8e103c01680cb019a1bcc1fd8a35141e09b47674df99c9606146fc840f07220e144fb4e23846a16926fcce4b0de6103c01691e9019605d451a802f072610d489c83fb1312557a606c58f0ced297e0748652949308d41188a5e9477149c28d8c46946b28d46318501147528d627e8505146927e68788c4e93ef144c734498993ea19bc2e785eb13120b4c19549f5865a0ca4167827e8de7392c0c286f323d210a421a8ec713ee43744fa49f78a1e080c2b849f5881e47a42148435070a0e444fa8513093a044c7638e2713ee1ab48b649f7a99e2fdc27e8bec93eb47a421484351d8e103c01780cd04fe0e4c01680cb22720fec0ba832d0cde17ac4fa8429086a3b1c71386ad07f627dcab6958926fe37e41188a5a93ef1f7442692010d3a1a0464649f59c4e405c606857b2aba2922379ce4b030a1bcc8f4840f07220e14ac390b9266a10d436e83310cfa55cc1fd959f13f227dc71189f4ab3f1ab49e086050c22567c34f55879c9647a40c290b91c96103c1c2839123d2032c066818507f656dcac386852ae542d611a90b4ab0f15ec303802d2b6a561aadbce4b0de60614adb840f070a0e44289849d022652a433f8bfeaae7144cab955b989fa2f92adbc40f070a0e4401691e901960334356818507f6283c13695b529fa3f3432b869eab6b13ec606867f2ae556c611a8a56ab0b1a0c620555b89fa2772960d58506551bce725818507f605dc37986070af647a420780cd0196556c01681752b0e4cd433792c10659561e507958584da) (ReplayFast.packedGroup 6 0x1a844258ce70f0e0c1c1458ecc937b1ab430492068b13140c5b886ad0c124b8c5b0458788fa2dec63d8b291856323c28186ad0c12161c86d815f02da31ac8819215189d161e5bd8c7b1652323c281858718d6117c2c486ad0c1252dc3cc8c8a8b132dcc30486ad21c5161e35685030c1220b43d2884310161f9c3ee8b73138226f40b6850d189e117477095ef0226047408b85870b12068437381d506b215441ae8333066a147417391e0a1c70cc488482e31585311e9088444987b140c9034c238c1657d2590c7ad0e0926ee9a995e688fb26ec23e90db02da30f4aae8c230d0a2c846228c390c0e15ec27f91f2964311f461e90db02da26ec611845d2aba26b42bd8b211bba30963059206984755745bd8c85188e530ca7c84770af649724ddc47d21b605b461e955d16f6308c6128af9181e30542bd868508c626ea61ec47d21b605b4afb850321c657e4afe8b0b187a182caffc6af240d57f63568607240d26b634289acabf3140c86d816d02be1a0c9c295f90c16181c58b55f9a16a2c5cafac2352a7d56de21083fea1c757dc281847d21b605b40af8b7b21da11dc87195571619438e281845d164743b492e857b2b6e31c223ed0e316f657d423e95fb0d5a181cafc8b22abf7563459055f98d661a142bd938d046a2c1c22e89ac96471f7497191532a9a2c1a23ecb7b190a2c8c623823508ba15ec30386ad0d2211f488055f59846309457c8c0f2bea15ec11a868321fd438e23b90e32bee140cafc95fb2bb754fc11a95db240d57ee2818eccabf32dec961cc0716f657dc28186ad0af61f748a98307046a4b0c58650e388ee57dcafc850321c557e65bd8b54abef2dec5e886850d3a2154571823527cd57d6305860715fd0a4e1368292abcb18d48a7907d019d4bae1cf8b84903715ec975476390361d8c8775229a4523bd2632d0db2bc12dee6328bef18ca2dec5f9535d866240728ffc0b10ffe14aa4ddc235137511f62bd86ad08ba1bbc408878508f9407634484630a4e47fc8b94e7d80564d725bdcb7b18ca39f480e857b0d5a08d4183878517c657945eb501d8af6181c3568b11160e118c34886ef10224072af9c691137557367d893e50a7d39f663286ad0af62dec73e86072bea57cc2eb95cd10760e7c40b82351de957d65888b0709fe117c92e55f389fe08d461c92eb860e1a449754e7d982a303c73e846325731a4495c55e588c61a443774e7daa9a2be25bdc16d16f6436c73e4b7babca319428686790d7e18fc8b4833115062ba45bd8b4cab4708d4ad145a5abde116c2d255b1846256c214bc235052d464e2899192abe314645f055ef8d2220ca60fc50309fa307a961c691258539f633c816d0a1a578435f867506520cb473e81f52bdb19341b7547382be0682a09d40322e5464e8c9866d2bd141fe18d9472899f13f442d91610d12133c90a46cd8a3e2f522f4c51b105a17a443694128bd3146c27e882d10b621b48b088230d9a51dc2f4833120fd4a5628d9294abd73bc48b7d16f060d57a609484bd09313f667ec95e78af617a2a4cc231293157960b695e10cea518e196946320e24fdaa32d46513e9578e0c284f4a8c714340b6946309e95786286816d278a13dc83893acab3330b460886892b310e6e356839aabbf140c27e8c16abbb0e7c25455db8d5e1ab458b55d5846a526682b949898d31abc3568c68aba70b448b455b7a2064852adac24b0b694f968b4843b1f614a06219853e9c2f43e49f24835ab6e20d2632cc651c2e2fea711c22d1581385e6328e170bae388c27d95b92baa2f2a711c6ad08ee56d2632ce170bae1a6c94084fd18ca4a0427d8e170bae11dc2bd95d302da388c23b8ae32bb308d4aebd4a3060d574e27e8c2f15ce08d4ae98306abab05b4711c46d1c4613daae9c78b102e4072940ce170bae11dc34d92812ba631965e78be90a2605b423684f718ca569aae9c6af0fba454caa68aeeaba314e4ae4c4f702523b42940ce1708ee1ab43ee9153102a4074aa68ae2a03b4a0480e53a58a2e4e947d84e178bae385c5fd8e1708ee5722ae7c22d14ed572635685032b6b2bacae487dc9c2f140c23b95b521f22bbc11a8e1717b956d628195cd073e1ab43ee93e522a61174ada55cd8d5a572e3ee91532a9a2b5aae4ca8522a63ee2ae3c46324b911de7139488844727d4196802b005e11dc1114e7d8a1a05b41a283610d7e4c8405d8e7d0a8a3af2ae2c6832709570e0658458ab83033416894aaab7f1a5c36c55338c2654caadec43323d156ee8b084d6ab6f1fdc3f184a8834b01340d255b595ca3ee453f559f89023f34a155593a7ee02dc0e29320a7ef0cb49fb8328ab1300ac0178476a74305449d042df85ce0b7c05855878176151286dc34721b555ce35586ad193155a6219840aaa6b044c0d050e3a76e2d4a673c69d2952215408987ab19ce0682766c16d0a1a27dc87181130f5649e40d0801903aa27d41ac8675066213dc766832a985f54d461753bfa77e12a2aafc1610e6e1ba241ac45f106949e60d0927903490ea600c802f0751557635786ad18c15516319853e9fcb1ab47f2553fa7ce438aa3bc45f28ed247e008891eaa1f0c0c193550b8d0a0c52a7cc50309fe318aa67c2e306ad530e631845f184941c605e9070803b01ec00e9398a93b4bc4193545580f6009c4fa51758a2604a48ba934d0349)) (q (ReplayFast.packedGroup 6 0x7f428892d128aa0ca44fa9321068a008405d831b16311b0e23b8c7102da3f943618be9179e30245b98bdc8d8731c40b6847718f6385c5e284ff0d860e7c2eb8b809c2f31c40b68fe51c2e2dcc231857b0b4a2b8a70bc46318e205b45e995af0bae3b7c5c74c7b852a14449688bc7047a175c1d388fb15ce2d2c54095b105c63fea638c2950a224b44ac9832898cb059c838485bab76216a3d7d5ef0fee1ebc26b87e702be54d42404b7b8d122c2c3634b7389fe0a5a5b0cc7309fe30d2111c4c3232107ae23e822303d62cc65f584ff17a107ae57a847d28aa0a543498511129a2cc427f894311f214d49be81eb098615d2598c6b3178e2fa45ea8ae70af611742d24b0d8af6169257ac34f02ce0ca24dec39f171925361a686350db1206e95c8ece8de314d436e422388ee088c3498af108fa1a4c8768697180620ec40b8e1d1515088e11186f115e2253411146f18d5e11dc2eb894d0de2206c70b8afe90371bc4357857b137a2b943488fd3103526f692e8af4929b1abc23b9556844711f45f5847d129a11f433c822302ce0a5428892d128aa23e429a89bd29b24b5c1a68b0583d615d24dec4c3052923ee1cf8b8291f314449d986d68de3117ca5645e988be4902267c34d21ae0c9a23ec2950a2214c475e8eb71fc10a5e29390e8852b0a5c5f78b7b052e0a546478b271c4647b214ac4cf08fa19d414a829718ca56e2267ce27099d11f62f4829708fa31ecadc447d852e23e41d0c50317950a561d0829708fa0a544de8e270de10a5623e83a1052e17a435a84fb09fa23ec63d8b6518da2c4c33f869d109a04a414a82e3155d23ee28182972bbe30b4608816d0cfe40622f4c47d07420a5c47c8c7b099e18245958b0916264a5433f85e891f311f41d086ad052e23e447d860915f62cac5848b1308ba19fc94a8c9291f71a7c7c892b091f30a5c23e816d0a1a0ca419888f90c122bec5958b0927fe3f3480748f982da0ca4198847d2bc2116c196850d052e1ab442195990fce120408981a11dae07545868ebc8de356e49db447d9c4e0a5c23e95b9099f0e8414b86ad25c62f6223ec47d0a2611b426743a1852e2dec5fe429796f60a5c1d095fb190915fe1a390db0db2059c5b043a19cd21bc414bc3a1160a0a5c2bf88f911f613f458bd58d162d23ee14b8b05074215fc47c94892bb523e6289867502da4f1427b84332b563b422bfcb0516f61624598857f2ae623e44de82968aff2c145bd8b310b1215fc87688f998e213f4aab457f8742144c14b8675099f05b4ae893c48743133c582847d0d0a05dc9c28b731fca50ac58b8b3311f623e457f845f0a3626b434e857d0afe212c42487e10fea43dc254848128ee462c1d0811726c950ae7f2906a96e72dcc14b53858a06562c57f5365836a557a9a9c67f24bf4a345294b19a29e0dba4c4c98916052c1692f8e690c0e2c1458c52c3866251f292fc29716e619d40b695e1278a14e428695c898cb05b46324e699cd22dec5784e69852e19d426782351cd13b462898ed09cd3144c183878b102e3bd41cb8e68852f0a5c5f9925f052e181c2bd92c3160e1a0c9468a58a587563492fc29716f62fd2874c46310864d943fd833121d2135a8fbc23527192c8e27f845f0a4e0a62585d1f7095d17a62318c92852f2c8c2f4829709fa1abc6118b0b29124b8a871c7db0ea1324e34e8299909621243fa90f70532135a60dc683183644ea612c57b0c0e569260dc15f27092c8e2f482970c0e2c1627e95fe8bd30a5c59182970bd2324c35590e31836309458b4af795ee2c148f9c45d1359438e303867f0af64a34aa985031521324e14b85e902da0ca423e95e10662116c64990e30d56440a649c33108fa578422d86ab1926140c5e791038af626b2871cb0b210b147c4344c938c1614340b6867f0dee145caf14c8ba9762122591cc7b163356345734b0d8a2e50aa2d2c2352be50a5e2d28b7b161a057c14b4b0d89fa1abc264858916462c3458c4b238b12197c2bd8b2318ad2c6627e86af16310a5e5bd85a509fa1abc26785130b120cb413682970af6322c586c2352b8e2c3214bc589052e2cc2645c4fd0d5e2dec58cc589220d16962678b7b0b1231ec8768b1918e230fc11a857b0a2616946fc87dc98f705b4194867b08da3914af086d328c9313e30286be989b181ca1e49899636117c4d646f38c0e1bca2f4c4cf08fa17a47f28989210a181c61e4989983e2c0cab68c348bd3133c23e8bd30a0617a42f6cb330de657d22f4c47d17a6140c0b6832d04da143435686070fba3ebc3f183fb09ee3af422d85172b3d133e23e8b7b2ae631346498c7b165230ac64785030c12133c33a867306061a2c416886d131231ac22f85ed24be17a24c4c68b191e05b428693c509ee145c41786c71916184ca038988899f31345bd847d2ae6324c63d8c2b191e2ca43048503105a21b48718c6b0bda17a42f084cf189d438e0b6832906621b2c6274ecdab22441a626cb7b189a2fd2673c68b106531365bd858925852dce23e89bd8cea57822c4c60b0c0e2cc22c3c2352a9a1a2caf587850dde145c22d93c488fb11f45f7858708fa162486d816d18d211dc4de4b618c6657924ded5df240d16262c3847d1796140c2c48b270d5a2c2423b92e28b13161c23e8bcb0a0616244de8c690a0611dc90349bd82da14344de8c4d0d06) (q (ReplayFast.packedGroup 6 0x4ac61a58349019d4a56102836aa50712dca37525f8a6215c292ec1db0a0a1542920c51b106d410e0479042a45301ec03f84f6803b02f405f8351003947e65a08615168547de39986faa36b07f49af51758a2e15ba8b7cb7f0a062e128b3c42908b144c60188169273143ee31585fca1d3145c9f18358a0bb04a484e50598c4a17f2801c6c520053fde03d807d06593fd65e8850317e92bde57b90b69dab416476a8ff49f9b01fc7e64ee583a60ca2764cec920ba3b9414390009db707540cf4ec99d920a0c1448eda9d933b241428ff6a1af140c5a350d1816602fc1804af7a1a21b14869416b82d62bda845c54509e93fee0668ffaa0f302dcae15071866220e280cc0c923693fee05d83009e8f01047a34fe5817203346194fe18c8e17f27e9c26321153f361c280309f1303dc09c4ef785f60ab276bc5e304e13b461c8840898c728ec61f851f18c51e263c483068c7b0b5c31e4ecf8d164f4a75ec4a728a5389e0748e26962f143423a816b162e55a427b4b178a1a2c5c279840b02d644c260ec5e920f2307275bc30721f64f4a73ec67f28f24802734c03700cd39162f18f7e96c32d8471095271fd9390e11682668217042c33b4e279846194a711c4b70ae9385e026923e992707440ad4c23817202ec31e4b6198462d82640c42d08b131c616a825698cb016cac74c0fa192303a619c4590ca5308e132825f1c5926de4db89a50a32265260ac6a50d4604f40ac4c0f981e149c60a4c138a3e146c54f4b61a04e549c721471580ba1c52598c79510dd2c6e28892d083cf07cc0f34b178a1a13c2586d16f0d912c16125914495ff2aec1258c8095ef11d42794ae78a221afa4afc33710711ebe1a1930c8de7023c17c82a88d87004c0118063075e0fe22c3c2352aa915fe22f84ff10b51036ade840c848708d412141eb83d60a54288857f0b0e19d49d5464182da13da2c3c58703d60a54320857f03ee0a54288856f0aea319422785468c830a54236816d13ea00bc2888e4527ea13da2f3c0b9016e0d422c3c1eb0cf60a5428886bf0afe179c36186750cde0c0c24c894d0db209fc320858706551b0e14a85110cf61afc2f386c30cda4eaa361c32728aa0a54288894d0db61b6413f85350c82008458245e7852a14442f38675064245d424b45e7869e0d3414a85110cf651542f386c309321bcc0c6856f0aea47ec97e937c8de70d3c1a682950a2227d4a3280210da611f42b646c38bce0a541a78e7d027a12340fb81548bdb07dc2ba45e7852a14444af4587831a15d22bfc295096e07aa23ec44f08ae50e21cec57b0bcd07ae23e857f0d863f942c3829503d614443428aff162e13fc3798e470a2e17b43348c4f0f5e117c27f869d0886212c42487f527b220f487b84d5073a15e48c5898985863dfa379c45121f24efa2f6c685162e13fc22f8c930bd91b0e14a85110de619d433486c30d7d15fe14a81fd0a2215fc334866f0c87190c35f45878af61ab414a847d03fa07ac28889890cea19a433786bf0c861b0c2c349898af61ab423e81eb0de615fc2c3d58d1312161c573845f0af61ab44d64ae78af61ab457b45878cfe15ec303925e8aff0a54a4a81fd068e161c193836b0cc60bdc2bf802104fd1bce0b68c708b0f0a54a4a81fd0a222bd41a3832706d60bdc327827f1c8e00848b3447d8de611f40f5858729122c5caed84ff179d1bce59886070d5a11f40f5858723da08d46098ae68b0f0a5428886690d7e19d470b8e2688fb07ac23e8b0d179e161c3798b1b09fe2fa258dc4771f211bce3798b610f5d2c3623e81eb0c0e2c342c38c23163613fc7c88af29637181c58d867f1f2256c49c64c2383d62c3461984ff184530ce0f5847d161a161c30386ad186619fc8fb8f889867181c11a953f2b0a4e32586c57b0c0e11f40f58b0d26a62c0a59ac2c906a111f60f5847d16622cd458b86af09fe117c8f689ad0b32481a59ac47d0d5a181c59a8c1389fe481a59ac57b0d5a563457b4b338f0e553257fd58d15fd2cc65718b0dab1a07aa3d7d5f51665162619b835683d70a5428881eb0cea19a43378e690d7e16240fe86432ae62f443618b31180e07f45f5845f0af62c343d794af046a1a2c59a4b0d8a220e7c5c6881b898247ea361c51102da13dc46c949503fa14440b693c50a6614bc9908b1908ae388a321c34706d6190c36c4589852a144433486bf0b1219d440d95731c4e2cc45868c070af62fac22f86c325062cd2361c57b18161b0c5aa4b0daaae2c0240dc2951c2e43b45868c070af6206c578845f0af616945ef481b987e117440d4b0da1da304c5808c33183a118c5864e69852a14440fb84c30cd24b5c2ba4e278cea0a54288816d278a13dc299807f271e02e40fb93209c2f14c49e24b7390de1b223d7d22909511b0e11a868b220e5534af5878f0996198214bcef7202907ae0f584770d860a5c70b8b73180e0a540fe95730a2215ec6058b3117d62f7c2f485270d121eba711d3a10ae92dce14a81eb08ee1b0c14b81fd0a2205b45b94e1783d61b0c5e84c71852a07f42888b7393ea0cb49cf81a30032513c91f836f029e15d214bc2970b0e2facab98c0b16e62f7a2c3c16d28c50a5eab98c13186e161c59882971839161e619857b186e2d7458095730b0d1b0e14a86c303fa31c40b3816d0a223d3426191f898f7113c2ba4c71852a) (ReplayFast.packedGroup 6 0x47c38e87230dfe019c4b684ad1c661194a2d496d877e0ef4a92492992a619f4250869d10a6202ca5481130d36017c34c867d0cda1284440894291eb0cc4194815f02da48544ba48c796c2231a440c05f1101219e4a38953094219f4336805f11fe219c483888189761e7c88c918d2951219e34d869d10961f8402f8ee127c617ce08985f28d3355642f9c1d5270517c619b890a8b7305b41944559884a082c43344a18be6031c06185b90a8a12844a989b70d360d4c33e8055003e004c47a8929098e0f4c34c85a90d3a214c405821110d2110c1fa8559110230544b8455986a619f4337888912ea13f4231829884231a74429880b10921fac42587f50fc201544ca8983134a307c4768ee108ba4f8c35790f1242a153c08e89ad095e12b407181ad06f210740af85f1042209242ac49299d0a018482a88d9216621a4861835f1fa623b247ac0c70186151433680b500c6018402f80550046007c00988f512520f4c25d90551f163a1486f879f081247040ba90e71e123ed403b8379083a00d406981b300ce1be48de880d049e0f0a494c0c7018615144a9869b0cfa018402f931900221a7422188691252212c424885305860cc427e84632b8a1fd43f5880b26d243c425784ad0a9e1a642d4830f0dda38e247ac99511ea12ec008892491eb2364434479f8a264eaa2f9c5b9136e19f43cf85f3263212ecab893dc91b3018402f88b5a0aa0c3c7c548a98bee102a2f9c0c7018616e42a2866d0f3e142c27884a1136e198c337802320ee0c9c20585f30d7d1e7e06380c30b7215142508953136e1e7c34d86991152174c49148a98d361a6445480110ba62492454c69b0d3216a41a9867d0d3a222622e85031096212442987e121ee1fac40590811dc2450c8c58e61095a153c2a8811b06e606bc21288888f3f260c281879e9113038c0ef91c307851e7e33693c51d0622c22dcc4a1136e254c06380c30b7214fc367879f0cfa1a74429880b1112153c21f91ed1d8e538447a88b49113141444a479f8cc6143435f866d11b219022f8c0611c723e840338179243516e625089b70cfa198c33789530186007c92d83471cbe1b742dc81750f3e17c42898975183625c22f8c6bf0be221461d882948f3f0d1c281869d10a6202c2a881d50c8e0daa2dcc953136e19f4336896d278a142c34e884b0f0e1f844a185b92aee227a2dccee102362252250c953136e12843cf89470cfa1a5c34e884b0f0e146428b85b913361a5c336896d278a142c454957712f916e633e869d10a2208442584a70a3206ec28b8889002219b4061801f24b616e40ba892912ea144c09491aa8b730d1c36e86130d2e19f44b6850b211216e24b6c6630cda50aa444c7e111123b8243bd3c510ed222623c801106a619b4031806112da22241258f2d2095222623c8889278a23324b6c11300be4efc0a9824b03ea22223cfc953002250043cf89870a2e26dc33e866d278a227c28e94a88f3f254c28f896c8943254c4db867d0942251c28f88ed23ce08c44e1479d8976254c02f89831dc2044c08d815303ea22c228ec11b022625c4258c4bb27b912864db867d0d2e1284aa3947b0631128634b86c10a2e254c4db867d0a42146428e84a1133637aca3e884b10921e1c3c8831909621174a1e897c89630d4c3ce82bf0fd6004425886ef06fa0f0c3dd83418f3e0d023cec2bf00be3294183834104c2082cabc879c8943254c29089b70d820d4c33e805f09421a7442487910fd612c41dd831928fa16bc125824f135a3294a548341006e1e7437e806a8943254c28c86970a2e018c030805f08ba12847b2946f287a4222a37c06300be01847b2824b119950f6331866d2879519e22e84aca8cb16c42214c8b90d20c3c6458dea9eef017c1878f769f7f017c089811b02a607d44564f2d80c60184719814f02a23cb47df9453823604748f5c0db03be47ac03349b7a8a626dc4b3546388ba140c031806100be41547c58ded10da21cc3f0880b210211fc2a7893d28ab0e5c21f83f89bdb19f41879172982b0b0c281854f0aa2106c07181af016220343a786f903be05dc08d812f1bda21147a549b78d4630524c3c953136e147c28d8986a7b30044a004c158186007c009831b1bd24f6460a545392a6018402f801112ce1ec434986952a86500425c94530a3e507c4e39197a32e23b2a29c6630cda265428d8987287b142ca15c4f111b21afaa0fc06300c2147c25389c711da092c8255401924a147c49f53f5897640da9f9c9cf0a3e264a9f1c503228d4f660fa812ea7a71b245989144a77f018c0309031094e40e29dbd41f00d14ece3038813104a50249d8d35b044e09b415353a3a73e09e49ab539f8c1e4e8a9c7c39707f14e362e68c70a0b3183482c439d8c0e0e72320c50d0c814e1628995e8a6b7181caf350eb8a0e43aa97bc60729993d160738f449e5f0354797416b8a1a05aa8bec50b27e5414e02d9052a15706ac8be4f6b882a42aa725c0db25ed219e2d88867012d21161ed803b00cd000e7b583d90e562114006800326b52dbe5738294851b2dbc358828d28ce392a5b7c82d0fba1e948a98b6f06b90be62a7940122e50bce17c82f3019d497e284925ea6cb1a4c36b82d71f6147c607791f0899f1b6416884cf065604340ba535f896e375a9a9c63327614c3629a9334a5fb0d9c95cc2cb2889)))) (q (q (ReplayFast.packedGroup 6 0x254c2f8801100aa1ec4262940080ab054406280c300c6018402f89cf27e622149808689097625fc28185af0be6015448c8135066e57acaa0835105f2097c15990bd1122399a09ac8f51231015628185f3110a0044031806100aa0d4c4738137026a0c3c71c94531e6504d609a845d0a06364c9ff811d06f917ce22e868900c6018402f84af16f637f47b48f870fda10942d880db0fc240a48a1437d826e47ac73d8e39026e1a24355830f0492091c36582f910da038c20b883d06fa46ea2d7cfc50b5e3d7a2f8c339018e030c2a2895300be054c0ea84a127e614742abc8ff12fd14764e786890a0611742a8880710121f843f78ee1095e3efc48c85af11e9128619c89530f620efe26293d88673031c061854512a60efc2509201109243dc19c851f11b21b2a19cc4a1077e254c19c80c7018615142f8898727ba25c42818011124a4804429880b10961f84031805f02aa07542ab943b087e14741fc839708fe116c34c45f18022018c030805f21be41547c58f59088621a4a328425078a03dc0dc87bb0e5604e2250c953077e17c428f84a08be3004449285d7132516be28f85030aa2201487b830f0d950efe008833900be24fc0aa81d50b5e004449f899512a6018c3418deb1096214c3f0880b077e261c9ee886713050efe2a893e309fa260c9ee89a486730ce41df45af8bae273a1dfc99502260efc7a889ce877f00442eb893e877b19d419443398226031c061854512a60ce41de851f0f62236428f886927fe25fa1dec33912a6044c0df8971077a149429183bf27e6464406280c300c601842d7814b00220d442f888cb1fae42ec81e8e650492036c38a45af818a030c1a885f121210efe281943a877b254c28187b12876264a19cc339130e1ec41de83bf132515567bb9038896354e443643bf8cfe55c21dec339130e1ec406380c30a8a0efc4d0846312a613f434487b10d56044c184916d0f0a181487b91610dde1b1c87885770bc2184c1fd85fb13950ce606380c30a8a0ce41de83bf09431ec44b343bf8d12018c030805f21be41547c584a519150ef63d8846d12a6264c34c850b0d56141433d8c4f240d0ce64a9851f128d06fe250867d0cda254c06180b5037e15543d8871d06721a5c4e293010be621dc4bf8503077a07541039559119a201c41687870fc20c1c43e9142877b1ec4336867d12a612c434b89c5260221dc4bf845d0a060ef41df83d3110a018402a87231eaa07640ee88810f261fb4403854f119a198425781350b5d19863d888850cfa19bc4a980c70186018402a831506620ccc446880d0652268429f86f902be38e442288348b5f093c12685af23761984a57804727cd2236337866d11192336337866d0d5e2684446c16d27164f12440c05f0f0e1f8418383092286044c0a9815510fa20b435789a10a1a05b49d0487d8b3a26fa391c45d0a0655644038809101e1e1c3f087ef0f560c1c1849143095e1c8c1ae8359008e0c3c68a8e11107a099406e887c90ef1ec44a9806100be12ec3cf94491eaa44647ae85511f86348c2529347100d17ce0df85550f621284980866d10ee06fc2aa87b109421c744a9867d00be25fc281845d095a1fb43f7878710120c242f9855086731c7425081bf096215543d8888512a619f402a89cf11022334446897f098e140c22e83d3095a1fc43f78873101245cc36385510a9e0ce419d841b03ba493a47fc4bb260123362aa87b1037e128425880c70186151446688f5939e03140618061207d2336063871d018615142aa87b1037e273c25084b1110a254c33e80c500be22344bf850306a20cdcaa095eb1cce3dec80782f904c60acc448c41710c5223625081bf0aaa1ec438e93010976220606380c30a8a1ec44e78953096219b4030805f28c641547c5897f1bda21cc405925d0f3e22b238ec1bf0aaa1ec44c94555894206fc2588953018a030c2aa89930d260d444ca83370022500426286a5212115562aa81bf12a64fcc2508697138a19b418e871c90fb16149db487792a6018c25d879f1eaa44647f1471d92a614644d0851700c61c749e28f5522323f3a38ec06100be129ca948f628aab254c349869500225004262851f138e018402f941f232d12c64a989190f621a4c48d851f121506fe2508555037e145c33e866d0e3a23fca54811310ee12c4483487782364f14446471d92a6243c28c890a8aab06fc4a985550a32251a2aac5550cfa1a7442a87ab10961e1c34d84a1060e52a41138113063a1c72433c503228651542ab471d80c2017c0a981d506ba0b6c5b088cc8aab19f425085552952044c0ea869b00be4e0a2aac1bf12a6155428285030cfa1a7442a87ab06b2212c3fa80110a2e19bc33686990e3a219c9e2889090cf128433e866d11011c7647a889a8d334f1444f45558cfa254c34e88550f560d74429880b0aae039402a8359056a06f420c866d0a2e212c39e85550022493a2aad38910ed06fe43381bf0d2e254c33e869d10a6202c42490f700221a6c250866d00be3bc449f94a91102044c34c8982837f254c33e869d10a6202c433925d128e21243f5879110961e1c008869b00be24a449b887d060e52a40898723037e155438e84792ab2131c0ea81548aab21543d58853101607742aa80e506b906fe0ec8137066a42ac0df472381ee119c257471d80860044031806100aa) (q (ReplayFast.packedGroup 6 0x33ec37c89b3246621141ec8d4d0b96366a67dc6790bb216a433187ad19f6342421884370b96355499a8d5f1a9a26c41ed8b810a4e2e3a684c6650cc617aa67dd1bf04c20c3ca8887c11b320c8c6b74cf98b52342467f8cfb108a172c37c8cf9237e0984a885401a71600e420993f387a64f9ea168066a7bf4e2c01c80f51f0a0bd400f802524d24edc9ec802d002e00ac68193df0df21c949f383ef1b560c446e084330ba636d412b807706f2516c6ab53e78826015c33c867b075a367c32385d91b8616a48148dab086210dc2e58db51b82355c0dd82c128a14f7e9c5802d002e19e433d89b324660f4c6ab83ad0bb2172c6cf83d71b554f6606f80db1a3e05446c453b78cf219ec226844f098d3e1617d8f84a76319e418e4f858cf23e129d5c43907a14e2e17d93698cf20c746595347829e32ca9a0c6fd00cd4c3e9088446a6030e9c6cf4f6d805e006c7b652fd874e335a7bdc04d1ef54b4e33d83a6a57320fc66b5275857a50a2006c00d0781492e19681cb064d48e60f78572a45307bc2b7508b8a86422c067521ba25a299a8fdc42d20f215127fbc4e11335271e2838bcc8e431c844e344b3896647ea4abd49f1fee0a5433991b692a3255c27e8950a40b01e403e930e939f273c778508b818202f403f807b211547c62829514a3cf118c26b4eb181a651d24e1ceb1138547162a291c38a1213da8dbc07f00fa4be28d7c029002a0eaa42bc85724e63d6a8d5c6072931303634b8c0ca3331a0c9265197853a0b2419681cb019d464635a8656a31b14142818a20a2b709e43a991578556446607491c0822b045418450fd8a0a20b287dc2d70bf9439e90b883ea19b0f6469a50bd87b236b267dccfb1a0233fc06f9028a15713b488e508981be03746bc5059a45e0bc267dcd030ca233ea82acd3b0ca234aa1d1c3a30df54136521823113d1344e1318d12963b27e4ad68b1ca08f08c44f3503fa38a2a8281ec053250a09027eecec705293f5e0fe856e9fa746bc2cf4fc585820acc6bf4fc39726046c5044fbfa4ea01aa7c7c57929093e3606f88449f17199435c90fa8737181c1cd4c958d7219942fe86791ad235346ce8d9b1b52178c2d88c949ebf115c7af4f7b8cf648e27bbc67917bd3da608d89de9ecb0e9c65b44538d76114c7afc2010ae93d7635d8667018248a429f4f558d1e56d2799d2051c853cb60e381c124b53c8e1a393e51f6245a497e91b89e3f19ec9a04391872213a42084f1d8b9e46648e44f1984ee0cb278ac01925a5195e11886569e2710ec95c4ee5887610cc9b14ec3839a3b926fbc05700b201746fb4df1836606ac6f841e38a9a078a75dc05701ba0ac40584eb98d7a068a175c97504ca0baa75bc9ef261645a2730c51b1cc13abe341851922952c2e22e86890d96147c5854ead896e127a755c5090a2205d2733c6bd055138e687e8f529c67014424b4c8ba28611748ab49bf8b1641624dbcc8b136e26fa711c77f05d93846289849c9bdb18949b14d2380fa0b448f84ca58d760682645c17f137d313e2128ec2983f034c0344c1b835e038c38d4c1588560f3a5bdd2b10db5273ea9e90a69397272c0be81791d75272e757817f1f1d270e4e18e9c938f3a8c78c817b1e452716789817b1e39270e78f817b1e2926fe75c81791d5926de0be8f8c92eb00e44ba49b38072019a4d2d12926d5268607e8162933710cca814995835a47aa4c3c4c902e9260e1c483aa85d748bc175497d856a46da4bac26500c90f961f283c892db0de420e83c2927f00d4033493988524332494c50f1c45246e00b891a924b01d40398eaa923700b41d5491993be092c51c490f84360b348e3490b88620e2c1e849078016003c12248ff870a55a247ac05900b60c62476c611054d236639486e708ca3e22466c5090a6213ca465cc2d096e31f2458c2d504b5195e8f386572bad224606e954f00d1222628c93de910b105422348818ce213cc27b83932ad121f6a36917290ef10cc2044867a08e18a42fd4835904221c2402c32b06d607048f845a18af6205c41493b10b411e763458eb68f071a2c8ad88368e4709ec13a82948e3b015c92546c7a332096234cc07d00f20a9445c46618b964b122f9c0e505da111c3ed87828be300dc07c817901b6058c8fb80668b5f01f416680ce8b5710741bc83c08aaf03e40d581628aab157c640451d81d610a48e0801b0811128631385fc877f142c4d9437d897a445a19cc50d25a1084681b830f212101560df833900aa251c4a98deb109243dc0088683018e030c2a2806300be0844355851f0d9628d4221861306fa0efc18785b11f0d0efe031806100be41347b485ab094a1bba1bec51f0d06018c030888906fa22fc49b85cf0b1615dc49c89330c0e4a321bec4bb0ba625f2108c33900aa251c1be80110d3624fc0a784bb02a20c744a98deb10961f844c18ee1023622c4008868306a654ec06380c30a8a254c4c3821086fb254c6f5884921ee212c3f08011018e030c2a283bf06fa1e7449f43bf818e030c2a289531bd6212487b884b0f0e1a0c030805f06fa246c18394a9044e044c0a981d51fba0b6c5b088ec86fb018428f85550d9504d62c5939e80ab0154250899280ab0ce406380c30a8a254c02a81350f62053c0898557139e140c28e93ff0be60c3c9df41358672254c1df93f280ab0ce406380c30a8a) (ReplayFast.packedGroup 6 0xc740114107a17a36fa011c2a102760a743348023031e0cb2011c13b0046051c6c540238cf6041c150813b030a0a746b3807900460bf417a82fb02b206642b58207038a044400c91c0833333ac67e8159041a01d402b82811b124f640cc82070352071c0e28d8f1b02106415d87671e0d066602b85611b1e10640cc86f9199106666c781bb01ee01d4392880d1f120c4415d82b9057a4efc6c28d811b2210e479f418583321b8209dcd1901b6008c150829d1ace083402b818504c2351c328864700c236246c8841b02761be44d9884507a60f646678d8282770af403a82810eca203413881a90362178c09d8d8f0866361a664c67b136621141e983a71b05061668c80db00460a8414e8d67041a00e417e82db0c220a0403286f90e061d943ed818502ee332408981931a1a3c1c0d592ab06ae54e43d24cc98072346406d80650e061f6c0ae8cc91996360a664c67b1991333e7bd8d84999719443238d891b220f6c8e741858cca19ec9b691c11b06006c32886471b1217f41ed8185110a361a150c2fb05424ec466a42a19996037c1508cf099970a846654883884e2032150c0230cf219ec1e986510c8e17642d4888319be370c1508d570b9632966d58c9b87ae4c02150c0d30541220e33c83d30bb2191c01182fb01be0f6c1ec8883193619e42ec867b246632942e583a71b35329633c831d1a8d326e14090e6910716a46718cd90b96333c150c261246646c4a8840238cf2184401182a1193610fc44183d307b6191c68485d89107326c06f8023054251fc65282f519ca344466b88450e061f6c22384130832105c6708883288934460118d1f0541339664d828101be51d264dcc9b19c933c6140947499370a8414d80230cf218441e985d90ca2191c2d489bf1a1235b46e183d7057a326c6d54ce58046332e665865119bd332e1408eb0830b55a40c242a180460a0466680d328ea19ec16d83d320aa0f6c6cc4023854233c40118ccb07a60f6c7bd8d329997008c6788ccb05420a7433d861119ca024432392af1a8634ca672c02300c633c466582a1053a34a403a8079194a015c083867b05ea18443708ce5006e344400c804d1a66350c21c8f13271a4dc46a08d2700ce06a420c82b92395350e69486650bfa350ca03841b1a720dd46da4d1185fa4702011c64700451b86024812e804733c41508d3507b2332c14e8d29194a0bf417a8023087a34e41bc86e099f3344422346e18cf60e9c370936d0ba6063c0cc82571a163394693803701f2019c6ed86fa887b013433d8cf880470a8414e8d291a860af430886650bfa33c469a83d9082e10fc665807500f2329417a8d3300760dcc6da8d39087a008c063840a887b10f421994449b6b22142f18d118fa61f24200443d9a8234446988f3f023210f2688c057037a469a678c2a105b64152665c2a105b6037c82a4ca585ea0bec65280db01a634449068cca994b19e43088651194a33c41e986470bb236d41508d331a763dec8664db587a619ec6848d99874e34ca684c3d30cca0a0414d92d30bfa367c6b48da907b20af46cd92b90b96501c3828d4d1b3a1d941078ed699e33294083867b050233c46848d1f1a36335c427817702fe377c6764d1f85363db433d83af80a60eba684c67b1a2234cc666884f02ee05fc6728cfb80a204ba67cc385075d33c665282a11a6619ec69f8cc987ea0e9a652c65105ea0bec140803b19f232941508d3b07b6019c37e87030faa33244428d3899930a8469d829d020e18443ed885f1a8210cc66486651fc247a2664c4c909da342c0d5867b00ce17c437c8ce50e620124097817702c634fc07e814319ed329614082fb05ea194467c803b020e1aec33d8ca519be33341ed829b1eda019c38187db10be3384678843b110a337420484c909da33240d181ab0be2377c6634cf1a39e338a652c1070cf20a0465283d307b60f5c2ec86471a76370c6d585a9053635b44df82bd1937501c64d8db4994b00ec6788ca51a7533c601d867b00ce213c37d817702fe1c1c6ef935119e133e601d8d111a3e48341ed8ccb194b4d449a0870899370dd472246e18cf60064942413b85fa1844934926b00f25202083c2fb0cf20c74083938b002e0bf409d80db01a6346495a8cd48277041c080938b1c1a34b409d801f004a49a43708413005a005c33c867b02b64edc6c49401075a360c64d83db19f51b860a68d8a8277032c083810102063834696802b0d76199c17a811103a6363c27986e11b0604ec10582551a8d1b8633d929282774e2c00f802505ea00ac08381011c1a34b40818d0d02223cfc68c80db19fa01cc01c805701ea00b464d86f90dfe1c94370813b06220dd40bd8d851b0e33541e89139053a26fa64dc8450ca2362209dc1b30e561cdc3a78139265e058a088ccfd1b02471c1878d46820f041c33486670276044417d867903824e0a083cf852716383401586790cf60bd467c81470292041c8e38d19194a34346968c9b19d6351c0bc81ab04c227844ec89db1c96279c22e86910a061a7c2cc89ac99f338349c58f85003e009493493b727b2104c016801719f234ec672803727e6104c33c867b075a34cc1ed8cfb108933e6334866702224e2c7c282f5003e009493493b727b200b400b802b0cf64f7ca0083ad19f133ee38187db246e131a67cc4130cf20b6c32385d919f2))) (q (ReplayFast.packedGroup 6 0x48f62d488831d3a032c91e92c51d3548f609c8e910076092c91e488387923a8409c8e9100b606a44418e89039e07240e881c31d323a2c7528e8d057e01cc0718dcf07b23e1293bc3d5260d220e09c8e911106129c75281d30ef5220e1e48ea111063a3420b80e31beb000c6e7488382723a440e2877b861e3a621e4cdcf02723a4402d81a90ef63a640e281cf0396074c7468e891d16509475280db00e6220c6fa8e9d24ee19441e48e951d360acc131803b239949de213841f1d4e217474f4df58ef63a640e58e8b00e6074c75281cf1d1204e474881a90846129c6328f0691070f4c1f983ed1d363a7401d8df506211dee3bd8f0690bb0e2c4d4477ba4ee3a240e18e8d01b60724745807303a23a9409c8e9104c604e474882bf00b606a4322885d1d4e220c3bd5277827249d61878e90a47b04e4748805b035247346f2c0731d1607240e58de49c971be40364de593363a62606c3eb18290e4606e8dce8273373c1c8813903863a3406d805703a23a940e78e99181a06a406480650e021bf43c091c7121e084c7498e8f1bca0aec74a842708323a9c3248ea08723032401c832f9c7e3a3a09cce89027203248e38e8d038a070410e821b065d04e66e78c0d01b60e44753923d0426086c7478e930072019437c87010e4a1e0409c8e991bca46c209cc1a90396392ca12813887230e44606c0c904b603248e382131d1e3a5c606924f8ba20c72606cdcf1d2e099474a836506be3034746523d819249da865c50f0939218e1f591268723243c74982bd00ea03248e382131d1e096c6e78863084a0e42606cdcf01b63a640d480c900ae38fc487825b1d1e3a4c2e585c504ca3a747538e95084a0aec37e89b307b225d63288ea090f725d474747b7921e01d474946e58c923a522e6c2450b1f2034002887a8723172c74e413384363a4c03a82131d1e3a242e682d3094e3a940e982090b52331c7258ea7084a1b941c88e9f02663a84a1a80f11d1a3a541328862872302ec10d821d0b1e00bc1c88c0d230e13b4196439189d250dc1c846e59d1e3a242538ea50412009c01080cf085a10cc7508e9f1b9e04ce1bc805d0072494437687b702661b92725c5c504363a4c1098e8f005e009c01093ab1d3a129c7528ea30876448436a81d321964a6c72580f28b9b086c74982131d1e00bc0138021057a3a9c91b91211d4a129c74e85cd275548de15e8ea705623a542e290caa467073c09e520d921e3a4a8e7c0ed250d472e20a83750801471615991b18c8e3a528d3c5a9234e3a841668e9300ea0b1c74a82d51d4e01641579461101a20043a48621019a032436086c51d4a15142a485631d1a0d540f251a7859a3a4c03a82c71d2a0b547538059055e033406480e508361c6c38987a10e66187431085e30d821b1474f8ea50a8e13242768e8b284a059289cc2d319fa3a42527c2a50506099452750e785620a0c17650cd8a920792085c13d0212042a865c0f11d4243346e780f11d4203b474690cb1d2202e489c8e9d21ce095a89cc0ed1d1a373c0d6807500ae03c475080d1017602dc1ec8003094e26cc75286f90e061bf440687db05760af474c8ea70daa48dc2a250e7805e02ec1e850cd882a105c74f890b1d39432e03a82b904c2218c187841908363a5c74c8ea51d4e42f61af8eeca0ab0ac4141826e9fc3129c3e34d9983623a346cc8dce9f0b106491e4f6d83a61b542fb91c50a8d3c468d28e8e9e0f194474a4ed7835e0ad440642bb80ea0aec8f04e7f882e39be20a841b1d3a3a7c75385c31215392e21786d50abe1512722c3ed25cd376e3238ea69b331d6402e8e9501ca099401c80690df2366474882b319e23a9c21d84351d4a3a7ca288ccf837606dc6674d998eb23a540728265007201a438187db0e021e0437c91bd1b3216a46e18ea7087610d47528e9f0b56129c74481471d45370e74a826501ca0adc12e82ed1b6b0a0c7494d99882603949288e9f086a3a9c005c00b0895361e1af8e968f8f04f4744477d81be01a23b6c0e508951d661ec8dce8a430b4421a85f7081647a401784e7076209fa1e2c28325410cee67e8e91042603943e387d11062477421283d90896002c2d4825880170f64212884124a20f140058e9f0a42238475242ef8bc60ac403a941705061db43ac87a10efa1c4c93a833b05dd35b615e94ec9acf10cc1c84d4380ea55fa68fce931a230c8c7454ccf999e3a22684c2631b9d33f66e78cf181ca0b041318ceb87b2313a4fac2b300b609148fe91a90412083c40082811d26187419185db063e27d2672c1bd036a3a942768e8a80130004004933c93370c3c74448e1882e238441891dd07860dcc4cd8e9a91c310cc03f806103520adc07284170c3a18842ed86c119ca0f0c8ee87d5089615244708e8b036a06ac0d98e991d1a3a2416980cf03fe1d52672c3712ad1266e4cd84ed1d1606cc671ce8919ae3a5a005c00b056e039420b805d249d338674b81491d45335e0a28e8d0356333ea0a8e8a8b8316c41b98425078d16ee2e085ba99970fa44d44cc9811e069a5aed4cf28223ee238bc0cf26a61c5c99a4a01940239bc1ec90ca94030f541eb8e7e936f182c5794767936e3c42223cb5d02362802150c0df25762212011c023271509c6a03838b0c4a0f420ccc417088d04ee21c938d0b9a00bc1e84111829232ca011c67905f6) (q (ReplayFast.packedGroup 6 0x3a547498ea700ea083c2d88d092a25104642c890708223a9a42ccce11d120afc7488e970bf23a640878e9d0e723a9402c80a90272478438d86fd0f4221648668d091d2a42f41af92a11d4d433615f8e91076e3a2c0548d432761216612583bb00da373a2fccce11d120afc93a4411821e3a7415f8e910b62184c39c8ea5076e3a2c016801f004a04e403a807712ba3a4c74f843309da104406791870bf2483a15fc7391d4a0afc1668e9305aa3a9c03a80a9058e3a541c88ce11d1201641698e9903721c6c3e78859101a1d24066813925d23a341aa81b9219a14fa42cc3b71d16043c74e84c909da216474f52e9857e0b34749807501520b1c74a839119c23a2402c82d31d3206e438d87cf05aa3a9c06687391d4a0edc745810f1d3a3a8c2b090ab223a3a7c2648858a15710cc85551a788663af627684089a23007c012813901a24a14067842d1d411ce601587391d22472474c87391d224e2c74a839119c23a240dd802b04b2469c8e3473999c23a241db8e8b0e7201d46888e928e733af474a93410e71241e1db8e8b005a241a75ecce11d1206ec0878e9d094e02a407a83910f7201d475e8e929eb716c468486229d7b0edc7458ce11d123446191877a920f01d403b8e931d3e10d42fb817308211ce66708e89015206ec0878e9d094e03d43dc4623a6ee241c1e343b7821e3a746708e89015201cc39c8e9507220edc75284231d790ede1db8ea7021e3a74311841713eb19147504623876e3a9c3118e990daa009439c8e9513ea007c09c83911a22033c6708e89036601cc02c80a901ea1c4c39981650992461a311c6231d2233844cd4739876e3a9c3118e9119c23a24039810f1d3a02a400f802502720b2c39c8d11019e03c475084171d2e3af4752830f217a3a62688c3b71d4e338474481b300e6043c74e80590152104c21a843b085e1c6c74f8ea51d421efc1bc84a70eb20f024fac3b71d4e188c42bce9119c23a242c7c2d70ef50ede3118e9119c23a240d9810f1d3a02a42d88425076e373c18793d91d310ede0878e9d0c463a442d88ce11d1203d400f802502720edc0689285019e3a8421684291d4a215c74f43b7821e3a7421286231d22338474481b300e6016405491fd235a0edc74a8d09012e163c6e743b799c23a243118e911d2e0c3c74c810f1d3a10940d980a900e601648fe88010b6204e41db46238c4600ac12c4847885a157c29f47118daa461a311c5a90b7e17140878e9d1d4e10946708e89036601cc02c80a901ea00b4015813927163a541c891c7121e1c4c8fe80cd1d261ccc4008165099250dc2088e9f0bc63d6c31193451d49043e6e7938d0b52338474480a9005a007c01293bf1d220c3c74c810f013e06ec0d681b31d4a3a34745843706463cfc7498e95041e098c12891bf0df24cf2087cce11d124efc7488e97061e3a646e792e9271a16a402c80a9005a005c00f80250272331c9ec87111d2a211c1af8ea106a24a14360869725e216f42e186771d4e043c74580730e311c466e792e9271a16a4054802d0722098c4fa8439226a0f4c004871093eb02a41c892e9271a16a46e782631a863a4c6708e89061e3a6475389f500e634429ecc2c9059e3a54749839104c6350a9dfc5cb27194ba69c692e91d42106c2e18ea6a5d300b420992e8a6173384744801f004a04e4985538d805a4e341e8530ba61603c474c926724e94ede01d82a129e63a7a9d8c3231d254e362158ea1250a33847448059082610dc75281bb015210c474f8077101a1be401683cd1d460f9c74d88451b9d4e2e16382bea6834a144ba533d80da0f4c89a4f6d9d3e16a44854de58eb2313c6e74dd388663a7a39cc01f004a04e40689285019e10bc75040a981520abc15fc02b238d02a6157801f004a00ac09c8e9105660ae474a8e9301520afc934827e857f3a4415c8e93057e3a6419180a905823a9c09c87391d4a1b547b684750a8d1ce674882b91d260b0475385f71d3e176c15f8e9906463a2c1598e95004a02a46e7801f1e7e3a3405780f5005a13447ad87350e721bf43e78403000e0de474e89a907a63792054ce9105823a9c21a8e9f08723a741bc843b1d4a007c15c8e9305663a5415f8e99015e02a405280f5005a005c01292f106463a2c2688f5b0e6a1ce43e784030bb6374c747820b0dce00e46e7532f8dae19ac2fd530180ae106494291e125bf1bf442252bb805e4ad41e652b983623e1295ac3ef1d454aae2f18e92a5430d443608620a48b106c21284211d423a7474f807f108d21eea2f887aa47b4a1466388451d36476c03383d307b23a742e583cca3bf106c16191e0a38b3a640dc8e89035e05147464e6f8b620f0a6f2c0db00cd01ae3ad91bf0f7e1be41e1800700d5220e6678425057a01d46f288830b62383c748488380ea0af4212805d250a1c6c3df880d0df20f644414de580ba4a1438d87bf101a1be41ec85a91107491442043c987aa477a0d4c075050646a209ccdcf02720f2475088831d3a032c1ed92a082730f247508139110639ba09ccdcf02723a446f281a8a3631c0c3ed885e835304e474892ab1d4e47149558ea707923a84942923d02723a440d4871104c646c2955c3c91d424a144418e9d02723a4402d81a901960b048f086fd108a4a8674d838325bd4a1e6ed8e94a50b037c6e7523d9b9e48f409c824f1d21) (ReplayFast.packedGroup 6 0x16a42e28ea7056e002c019823f84ca0cba019c3911b9e170401980070072210474787bd04261e0493d823e8017105c6e783d907221be438191bd0fb6002a0d4c10f1d3a02b416d8dcf0272517c747803904ca170438087811b86095c0d494de815b3a542fc80ad1d220b1c08740ad9e0e3a8474a85f900c604e43bd80ad083610547538e9f059601fc06740ad9d2a376c74a877b0bf2018c0548139015a3a7c03f80cf05921cb474c40ad9d2a0d041228e9305723c1c75092851b9e015c39c877b048a3a4c1078e971d2a17e40318341027202b48e282c906be033c323830100fe3a9c1408e9f0bc635b23bdc2451d260ae46e78e971e0e3a849428e950bf20d0402b8413086e10c421c8ea51d3e3a9c39c8cd703763a2239cc5e300ea526a122cdcf048a3a5c1308e8f1e0e3a849428e950bf2018c02b813924d61bb44e88437086210e41b2835f1d363a9474f8ea71d1a3a641ed8077058206bc7c242459e0e3a849428e950bf2018c1a081391d2e1dec9358739082610dc21884391d1e3a9474f8ea7041601dca8882c1235a215c122477b9d2e3c1c75092851d2a17e403183411b9e015c09c8e9300ea0ae43e08757235a1ed43bd80cf082610dc8fe8ea510af335ca7b8e888ef73a4c03f88e30ef63a7a3dace9300ea4a146e7805705960b247538e99238a477a3bdc5bd0b86180c75385e311c91ce67838ea11d2a17e40318dcf027249ac4e884311d363a7c150c03b054117e63288e9d0682373c750928507b2105c2fc8e9f0f6a4942396c30f0f8d17e62fc813900fe499c7488ea11d3a373c3238ea70582215c1308e8f0e720bec396914e8e73191c7538ea10c9a331c35f8dcf0582215c1308e8f0dda3a4c4418ea5082e4a141a08ff720523a6a376c2c52a6117e674e83410e721af437686470ca23a9c75085f90ef63a422fcc2810826373c160885704c23a3c14d8e931106083c2fc48579b9e4a14675477b921e468c15546ed8682191c7538dcf0ca23a841ec92851ff6104c02b86ed1d2208f47478e9706ca0d7c7468e99035e243c74989b30dfa0aea376cdcf07b2104c1608e9706ca0d7c7468e99035e1bb474f84331d4a217c36292570fb11ce63268cc70d7d17e66b68ea50bc6374a2e0c3d90ef90a861ed82a0868325d41a086471d4e170474885b11d3a16a42fc93ef1d3e108403b80630582373c02b8139250a1ce4162926b060210dc14d8ea51d1e098401c8ea3239a1d6e0d881bb1d1a051c7444739a50a191c75385c11d2216c474e85a90bf24fbc74f8dcf1d261b948ce8e9a8dcb108437245f98b823a443238ea705820fb41f48ea11d3617e409c806324d63a4c2d4890b1d42106c9428dcf1d3e1b961ba85e308024b7c3e543418b823a442d486470ca20bdc7538ea1058216c474e92b5068117e621b84311d4a3a7c03b862286834a1409c924506a6373c02b85f927de10dc74f8ea500ee361c74c86c5037a0d04058462387d23a6c6e78ccf260117e603180cf00520f2a2e0c5a91c1d0f0615b91e084373a7474882b300ba4a1420980a9027233f4753843508763a7c752807706f21d6466791e123ba3f841e041a985b63a9c21d8ea500ba4a14209821304363a3c74982b11b3206a22c7d28505a60b3416a8e991d263a9c0dc807523bd104675183ef25fd0ede13183910dfa01b2175c38319950afe0a88e96821f172c95d8256815f06c4a2840a19d1a373c05780a10dc902be07a8139015e0b2c93f40f58152009c00a802900fe3a7c20e8e9d0b860fb4a8440a1814202b409c80611d220c3c13180111d3201b477686ff06a61d3c0f28549021d02be7468e95057e3a441db8e9906aa373c07a80a1015e38fc74785c505d609746da43b7882604e407a86d50a8a04e49be42bf81ea04e41878e9926fa043e36a84130a8903d616a82d70ef63a42054c02d021e3a741db8e8b0152104c211841d0bf23a92054c3b71d16338474480a901ea007c01281390e723a94208858f0b823a9c483843b019e0afc750943525223a341da8e94857f0afc2c787391d4a34440878e9d0eb2373c31187bf0e0601b2311c10f1d3a1d642e08ea70e723a94208843b076e3a2c01685ab0bf33af474f42bf8b823a9c15f8e910e723a9400f80250bf23a347898dcf04c63a522fcc58f0b823a9c48387391d4a34442088ce11d1202a407a81ad0f71170639c8ea50b1e344420883b71d16043c74e8ce11d12007c2e08e9525223a842fc8df51d1917e62fc858f0e723a9400f83b71d16170474a92911d4210446708e89057e3a44054810f1d3a16c41878e99004a51141b187591b9e10cc7fd8f4904c23a7c3de8e8f10020a6c955861c8bf3163c39c8ea5003e0edc74585c11d2a4a44750810f1d3a0afc7488d11015237922e0c10f1d3a0afc74885b10e723a942c78d110822338474480a9003e00946848623035a3a3493e8dcf19e23a822c7c411057e3a440878e9d19c23a242c785f91d4e16c41878e9905920b3c74a8e931a1244e43e08ea10eb61efca2b85c11d3e150474d45f9857e215a2c7c2bf1d22338474485f90b1e3a9a2fcc3b71d161ce475284ed1d3e132420882bf1d22043c74e8ce11d1216c4187945d1d32178c1678e9288231ce47528411250a0e446888ea11d2a0334985441199c23a2409b82bf1d22043c74e85f91d32104416482cf05ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec05a80b31b9e02a412282b9276e3a6a15cc053070600c410482510b524b12122c00919c23a240d68e8d286a06ec7528dcf07b6091474d42538012338474481ad1d1a50d40dd8ea501a2373c422806d1d361d6474e82459cda3a8a10dc20f1d2a001c6708e890012034405d8dcf00ae20348f091cd18ca1be43ab800500da09441e983bb0b520f3c74e420f800e00cc10e80ad99c23a2400480ed1d1a06b40788ea101a202ec6e78057101a473437c803b041e01b2003c03319c23a2400480d10176373c02b82631d2a03c40768ea11d1a06b410e880d23c21be48ee884504363a6c003824b108202b210ec07500e6347a10dc00901a202ec6e7884500ce083e74d83d9015b3a8c9b78e9c806733847448e9924ea00cc74a8e991b9e468c74780390012383c6708e8901e23a840dc80d100ae0954487821d1d26172415d86fd247900ce6e7803304ca098c0568e8f04263a42019cce11d123a6493a8dcf006603d601c8e8f0426002405c91c6806733847448e990372373c02b800901a200cc8e640ad801202e46e78263238e3a42019cce11d123a643db927480171584855400980663a74004800b086e333c752400b80663a746e780ad00163a44131800919c23a240dc8e990272018ca138e9305660e4407a86f90e0246fc3c087c105da0f142d482811d1e466c1e840f5841e3a840198e9d1b9e02b40058e9104c60e4410d806d1d360f4c96a4009841e3a8407a80331d3a02b40058e910566373c1318391048a3a6c01d83db0e3a002403b8f6c848b03d40198e9d015a002c74882b31b9e098c1c88057070609148f080771d3e094c2d4800904e70f4c893425380663a7403b8e9f08624b12122c0331d3a091489a824500663a742188e9f00ee0f342d48252848b373c056800b1d220f4c1db421b80760f6c3be420f8c8a086c0198e9d04e6083c74f8ea700663a74215813900c6086c15c8245284e3a4c2f1800b1d2203d405682b31b9e098ca7787c08573083c74f807704a600cc74e821b04e716a460a425381ea02b40058e910566373c131839100ae1732122ce99085604e40de81af1d4a3a3497f85630f32151210dc0330571083e019810f841e3a7207ac10f01ea3a82087c10f1d4a002c7488ce113363a640198e9d00c6106c20a8ea71d3e01fc89040f580663a7407a8ea708423a7c107c3ed224d03d60878ea500163a44670899b1d3200cc74e806301ea4482087c00b1d2233844cd8e9900663a7403181390832109c20f8ea11d4e3a7c16b91d4806702a409c87c700663a8c0d682bf1d1900ce0548139027a00cc750810f03531914753410f821e16a46e780ad00163a4474480331d420acc13183910272313c2128f5b0022350c2538ea31d263a942af842d0a8a509c3cc410f815a002c74882b31b9e098c1c88057021e3a9c2d8842512ba1732087c9f500670ecc056800b1d220acc6e78263072204e4678821b07b2105c75380331d2601f416880cf00be3a241228879021d00ce0058e911b9e02b413182b3082e0e441ec86e30b5233c475383b30436083c0198e9905ae06a41228e89265201ec74581b71d4a1b5431e83b70bb61da41394245815204e466381b3037606b47458ea51d1a18fc35f819109c605d20d4c00b1d2201d420b8dcf07b202b415982630722043e02b810e8067002c7488075082e373c1ec80ad0566098c1c880570066043e4068e4a806706e4671400b815a0e446e78057021e0abc16a82cd05a63a9c7498e9900ea06a4750841b00663a741ec82451d1e084c19d800b0b52188430e86c50bc63a9474f941911c20f2474d400b80163a5c75186a70bb100ce00581a91d42043c1668e9305aa3a9c06680ad0722373c33085cb1d364fbc3728e9e8017043c16a8ea7015a06a475082cd1d2601d415783911b9e0f4c1228e8f04a6002c1658e9c8017002c2d48dfa8017002c0194253815a043c15782cd1d2606a4750807505963a7412982c88597172c31184111d490b2674d8dcf015a3a5c1c8810f059a3a4c1e982451d1e06a475083b306e60fe46fd8dcf00ae16a4420814923ba163c74441a983520fdc75142b987da3a72122c03904ca01a4380878121cd06a60d492491d3906a608782cd1d2601d41698e9905aa3a9c15780ad0722373c02b84250352091474f8939070a15042ed83ab19ca014c8fe8e8f0ed6505a122c10f059a3a4c16a8ea7035210941698e99015a0e446e78057048a0bbc74742539b9e09947478245842650620d4cdcf1d360f5c0d4810f059a3a4c05682db1bf6293c747423f9d2e054475141a9821e0b547538425059a3a4c03a82d31d320abc05683911b9e16a42df8253047e3a7c1228e9b00760dcc1eb81a926cd09164df8938847f3a9c749807505b6373c1fd85e306f2180c0d48a7b07ae3a6ca0c8e8f054a0a0c52e41a98b5210941c88dcf00ae09947478e9728323a6c1eb83c31d4647740a491e103723a22087c061015a373c09c810f1d42475474f82451d3a08fc0d44245821e3a8403081390856033c01485cb256d06a60878ea100c204e41fd81a91d4a10b42d780cf1d26191475385e30c8a192c2ff88e48353043c75080ad0c8a3a8c753875b056e0de420e80770722373c02b80a9027247848ee81a91fc20f1a0d4c2b70722373c02b93730df216a443d410f815a373c0878e9d0352) (ReplayFast.packedGroup 6 0x149c33f84631c791b365eb86af07661a0c2318bf70a4e12b43f6883d0af62fba301cd87097644d48938437096e180c6708be28c0712ec8939135086e338403184bd25ce26a406081230c060f3436686df019603346708cdb096e0c146208ec7052a05d483b8d489883480442490f717aa28d45a546df99c22faa366cc4118ea19d466d8c73068212741cb919918d9180e25d9135224e10dc67089a9096e19bc30186df0d9a2fb261fcc6318e9180e03184bb226a030409189a9224e19cc61f831f0c0530fe25d9127226a10dc67084bd096e19d46c38c3f093a0d04366c6cd17c530fe1cb927118c235b46208c3f1876366633f924c9b0f12ec89a843729ae0f32091c123025600c26b6c51f18da466463a4c6198ba0cf461c919918c135269ba91548f83142c3e047b781de1eda1a0c513068117c60d585f09a871a24ad04d1f80ea3aea433c60d10cd2c5e0158b1699cf1aac6734c0f8192303a688c50727513426282938699fb1074ab24b2387d62c8a49cc665127133c620b927692af52544ab493f81a624fa675c2fb11d9339605e8f5c983f00d460f44538982114a2abc1790aad128630684a0803b00a400e4ce38c223bda670c50b2769336e3068dec924b01c44924cd781d64db2667c6ab1d99133e1a684ce9997181c7ec4cc78a063b7a61ec6af187931962098f6a962f005c58b4c4f8c12575260dc60b1cb9303e1a495c0975f142484342e5884a0b9200ec015003926ee30389ba96b314ecace4b2388561d62588cb9b175e147c5d24af9a1063e2253dc5fb0c0210e47244a4f847a090410a8e669403039c9b649f581ce3d0a129c4ed04a506e602c81b923f9274602683850755266e0e5942693070b442fb93928e3306f43628718847f280411f90c492eb352485049398cd619cc1c8490785a6096a428c50d10a123963088f1e91c7147c43d48e1a40637aa441c53926690be628d82f890ff140c840487b83b6273a220d20110a6202c434844305865084220855129d6306a43cc50f096a2166a7893030931215e288940d27911e7e25b879e908b14448ae44d788be524c26b811328e51f1e2888fd68f8345f449c93b48f7b15e47aa47b7885e02a23dac6dd0c920daa3d1c8010c391df628792828ef719ec9fd423f847e43623b2c07100ae034c830475b80ea47ba3acc56b10d5089613e82248e73106c82f472d85a6095a38ec7a306291c0611891068dcb4a9c97c462b83a61b5431581a308761b8e0b685468cc306b40f0462b8a1a14446f144418882148ca1046238b8a22c22e4c5c9150917e604082851da9173699f91348b93336c53e45af8a0e3f1a2c7c41f286115fe0d180490341124602b887e88231f7432d859e8793134c31e8326878b183c96843c1820605d21dbc04924a50d061a084bd18150e4699f83cc8683287c287850b17ee13ec248848f17da12ec5c7853d17c21a0c28c84631d5e1a74425884910a61fd43f5880b242a12b4444817907aa3d2a19ecc6319110cee11882b906190cbe308932085df14f416bc1d30f310b36307827905550b2e3038be88593189409a42bf8c564c1215cd4a10b450a66287857485230fbc2e593ee84e301fc219944284a70734940425185f60d9a122ce851d0e1b14732423f94020f6c73c421d8c1a260c2fd420fa61a3d7c067420d85224a9418341398b5219b4337867d041a0874107823f0d2e04e45f1423f85020a542ed84630a4e4804434844310962124198833d0fea1fac19484ad02be13741bc8f7e841f2ba410785130cc60ec210ec20f0cfa198c34e884b0f0e08745838fb91541087628983b0841f0834900866f0cda2f5c1078697027230845918c5c841f19f49dc8697041a2ccc11f8bd7043a0834337845d2402083c588852709fe0a62107c45d041a1aac337820f048a149c8818c60848b480422e86ab0cfa19bc41e857b1bba0a64630421d8d2e087211fcaf9043a303c4348331066e2d640fa9230843b19bc336813884370cdca67420f826a09e43099071064d04e69e281390c81083634b8bf683531844a7241399d864eb2099c1d30a89043e30782790c0103d6357857e815b10640de880c81530b5ca2340a181c20f02004c0e32659001e0268fcc8007001c7488ce11d12000c00480a123463a3c91b920c814308fc00180091d2a03cc15b81a880670c743538154800f000c15982c1250d000e0048003000e39fca1a40078006028400480f3000e3a7c019810e800f33847448421083e001a050c00300663a7400480bb017204e407892451d42105475382711d3d00ce6708e890012105c21284231d4250d4003cea701423a92001c033000e3a440548ce11d12002406880b91b9e471c12d91a51d1e099474a80f101da172c7508e8d1d3a04cc00140a98152094c37c876519c23a240d98e8b0066001c748821d015a3a541918e931e22083482a40a98066001c748821d001203446e7805701ea4732003cdcf01523a3c105800901a200cc003821b0df246fc3b2820f1d2a4154749825119c23a2410e832320a606cc74540a9800e0024068820f1d2a02a41a990590437001c00480d11b9e01941298001043502a61078e95000e00cc6708e890012373c10e821b037606b47528e8d286a094c37c91bf01523a746788eed1d4d02a60048ce11d1206b4746943503763a940d98e8b000e)) (q (ReplayFast.packedGroup 6 0x2d619883231db60d6202ac63729a9004e357910480230044009831b0022004c46387b10a2e01541a38fb080c70dcc2ac40618caa19749e6405f84060da2009c0131185008628b87c68027247c00980210a1613ec286805f12fe22b400f899280bf250c7418894804300440318055037e031c061853f21a9007e22e811b2921004e031805f0026008400f80b504823a6c25d806102b502d600f8063037e015425d83df0022031c061805f01690f7e00881bf00aa19ec0a58642816b05549ee83612a59018600883630c8e193435f86630db2015200fc06312a60f7c00f81bf00aa01841e980b50a0a12144c98e8312e11216242897f095f046cacb4485890a47b41188978890b141474140b580220d4c456889b113e1a0c350845d090a212c42487e10fd63b84257803713290186008851721a9007ea8d80b500c6004400f81bf00aa018435c84d706be4d2c36c406180c21b0c35f8ca9196222fe12f8cac8d870044030805f0d7e0d7c65a8cad061e328a26bd52f0021007e05a83df00be007c0099562816b02d40a880611966546c9928b60816b018c1ef80c300be135ca8d89891c52382405a44d780be007c00984d687bf00440fa806300aa248c361814f117e0f7c0d346c392661b0c35f40b5816a3932499c061002600841208cc11ab6098469f492380c2004c01089230d7e09046968cb304c2351a491d5ed0021240e8bd8294918f130c46348e7914a4792463c01100be080c0ad48bf8022203e1a3923080c7004410180628d87192c36144b38a1245ea146c50b27ad03162648408816b0184132825f1c6d018e259828c8023031400880b5127a004c010824100c61a9c00888bf00c21744499893704621c361258ff0813f027c03344d7825e0552146c4c108a21b0a062d28b00c502d64e4806380c6240c062828d016a25c46f5884b0f0e017c26b92cb02a5135e0ea89711bd621543d5806106ba0b6c8f68227118d02d648f80c3016a017c25d870d02b604a4103428d928e031448f84c10e1a044c7a840c5818a259a0c2c4ff09ad018e48f80c51206017c0c28113051a254c0df815303aa0154407851700c61a1434e88550f5644ac1ac40639206031448f8185051a017c089895302a60754407899300c6145c02a81bf0d221b6c198871d1eae1e22407c0612ab2201c40787870f560d7416d8485060e089c5b088e6890b1a149f1428d82261304386406380c6017c6f984a71ca5061648180c5123e121423c83d300be007c0ad8159131207540c2817703ee254c2818e591b1a3bac146884e890b1214a1d85030982254a242c9930982565c4a9421184223dd2062c903018a030c2eb848506a2174449183372631248e0088061126e502c45f463f8d2a1aa2242d1170bae19e406180b500be004c01084bd0986254c3d8851713de191c31f8627090a054c103824124320ab45b74485822625644918503090a1f9440b801125ca4bdc4994e9b80c22d8274cc50f0ad93a5e1328e369cf339e47bc44b38a1e12ca74ac27d0659069602881a49d27183c9e593ce9d230c9433b4e8f9ff21a9c8004e8d8a26127a745ce8b02fa05ec7904e8b800605e47604e8985063b1273fce7f08913a1603880771d6513a627484331da1376e2a68dda9cff48440444e79a186129c85d41238246126a72ec67708eb11d472e4e7783ee14440d04e5d88e600c2725c6d90a8d392620d844a8f6f1b6c2b787b70ad910d60878435273d38fe02582409c7b08040794dff88ae194a6f8c55723ee32126f7cdf11bfe06b46f74df584f248b26f6c50702364caa454c4351151379603e8e769bbb01cc8eb4ddb882a038c057926e9ba715e411885a29b9f56a463e4ba38a3614645d14dc38b22164c0914db5868e0c9a6c3c11919c135b63559106824304840cf4d4997a2141c50e4c998876194a643c6d91e261b6a642c03701b60192639c07505624782630cbfd0c162bc262cc5cd0b9d315e31386d6988b1a1c28d91728e3b1c741ac4157863a055a258c4b11de1309613185c8981301e41524ba1805a006c09749898026007c4c449c98d360c724c7c053255d262609781589197450467d47f181a64bba3f6c1d522e91b7e06a80888d9b08fc5c546038c0e30222f2c1db0bc3046c89e44ad92361272220c10924650dfe18184bb224e0f3466d8603096e12ec25e91351b0e1b342f284410d060dfc21b80cd13524b9c1d984ad0bc23b1c13f44ad8c0612dc25d84bd00c644d406081231b0e1b342f2844108c61a0c1bf86af0cea11e41d986df068212741cb88cb0c0e15ec7e9444186fe110433f8be0888326a49738ec717b22b946128a7e86ff0f342d4837f188a2e8462c898f132213f428d844086ff0f342d483b30d06118c1bf8c870a4e38f21bfc4630d061abc28c84ad0fda1fc43fa883d10e643c41bf8c09231626246a145e5879a16a489a8413076617944e68c571392321464c846309fa146434484ad0fda1fc43f787f510e6202490a86cb1a864f842a782c3036a038ca4d45e597ea2f7c348851908c61abc1d984ad0fda20f42bd8bfc8bc3118c3578519095a1fb43fa883d21e217842f2906c8d9b0ecc3668c611a9231cc5f084fd2aa62f626a4c3b317ba31ce34184630a3238f2630cbdf0a32302c2318689095a2d543f88c4190e63bc2366cbf507661b346438c450dbf) (q (ReplayFast.packedGroup 6 0x2336008914e819f00440674031802200c2463c01121e5227e3138279113d230e02a9206915b189c9cf82790ce619ac98e832d04a61b5a09ac4ff170e2e048b7805508ba2e349718deb0bda19744248627026a4e7c5c4857720f51796aa286d889ff13fc2e885e5115a14c4461845d08be2e6a461c05514de15645c448ad8022130c4f78fb10c8a0d3c2b9820112424d4a44ac23114dd179627f85e50d2601545058da10ba229dc5cf8bb72aee1a4422e824b0f0a478c3c88581062a4e5c5dc45e58cf2226c00885110d26253449a84c31e9a14dc10744ff89fe2e1c02a85e5112a1f748a995771405227e20886d6912b17b432e88778c4e127413c939f082219ac36b44ff970e2e340089471112a13fc28881f700aa226c334866315ea253498680cf2876044c664865d25c621da44dc511114a45ec0f5489580221444298888d16b223e227fc4ff170520562e8865d15ae1f7440a8b891c3a1724a804877abea2b6204ccde714be0262359d1270b9d19763058ad68bdb181c5c545e58a0e280a2ced2e3173d1566118857920f6433a290c4c30bd913a62ce91ec89cb182c3038ae0890b0044986937d248d11fe07481a288234c7429084a083af18342c58cdb1dca4444204802f0bd504863368ed109d24c7a02ac0550d562e3a030c27926ae043a02ac6ad090a018420880550cf211fc5a18b9702423ec428b8531176621440eb8a0c82431ab4242847f16860cc40908bb300c2015433c8851141a10442f28b968243015434980610a62154c00886ad08fe24ec02a869300c21424090447f80aa1a4c2088061090a189c3068339272a154c4f783310a2e11fc2728b39140a2e5453881db04621e22272ca0303ae2cda23fc47f1725075e359865d0236075a23fc6b30d622ec450492eb1f86508cabb40558d5a01545e08411172e1acc32e86a110961f8423f8bb90d5a43e202ac4110ab2131c02a8113074e3694272886b973226f45dd40558ab2104403086ad0d5e21ac1d3805509c2131c6dc8da506ea189c66d931d1b964bfc12e84211b5e3574201926d1cdd01564358055082201841d386bd0ab21abc31386d7265e131c33593ef09ce33d46d28dc71b9612846d78d0f084e09741b980f9036e3574737927302c921ae2ac8411098e32748bd465b8cc645ea2acc061093b1424313860d2092154a208c06108da142c208849d0cb60eac030846d0a16104424e85590cb60e14313821c8cb7018420893dd097a2e34030846d0a16104424e804d0ab22d5c16686b30d62196c3e0cadd2b9e54fa32dc061082211b4285849d072e1ac432d94dd0d411ec68bb925d0c6f0cc428b92968ab3104403093dd097a1ab45dc8bc100c2142c33d86b30d620ec4afa8ae088230184285846d022618dc25e8497072e156435986ad0d620c243c59153102e10445dc455980221a4c25e850b08da522c33d8dc32b4e19dc3d884f6896b1a4c28584b50ab11b3e00892a68cab0044285846d0a6212dc466855919c215b45b4866b0caa1f0231bc1130d9e18da3d8c32127291b3e030850b0cf645ea32ac27d094118de35986ad0d6227dc5e04559802214c4a4b87b70aa504d631b81348aa714c436b41d7890245e492e40b5840e37a2030c6af0d5a2eac306855903ae2e942428b3d0d661ec43d388090d9e0b6c329843f00c20cc41aa8553252d01863d887a70d5e1ab45d5860d0ab2075c5d28485167a0d640ed8a071e3e01848b484c71b2d018600886af0d5a2eac3068f1f172215643d887a70d9e0b6c329843f03ae2e942428b3d0d6619541a6834f10d62eb4030914b0226145c36b932f0cd647542fe80eb016921ae357834d0d5a2eac3068f1f172217445d38a7304b62ea41d388fb0496353a3d8c6af0ab2195442687950d3a2eb48b485d1066229cc8b58ba88d9f1abc3568bab0c1a15640eb8485167a0d5c19886c3a72a4a5c337866b0652094c2fd45598d5e1ab43138baa83af1abc3568bab0c4e156433786af0d5a2eac0eb834d04f60c9a0ebc0110d861abc49686cf0dba14dc06780d10ab21a5c1e786ad175619ac5d486630a92121459e892b124e183457384a126fa37fc503825d288a29cc1258d631aa634546a58d59084a075c161929e8d9f004436186af0d5a2eac2ac8485167a1a4c5d6892d0caa0cc41a780cf08ae18348d986528d871abc3568bab0ab219ac9cf848501760c0443345598d5e1ab45d586430ab214d498f4643869a18ec36c455980221abc2ac8bad090a2cf43568bab125a1954313860d272a17445398331069e2ea4067824b1bfe0c5416d93228ab300443578485167a1ab45d5892d0caa189c306939506620d3c06791b31bfd14862c88876890b1ab43578347090a14842988bab272a004424285210a621abc3568bab0a6a14dc1a393750cde36d413d80cf040a4542290c6af0a421ab45d584850ab219bc33586cf2276094ca1f45598d5e1484356939b17551486242834726ea14e429d85210022453c313860d06d621ac32945218022121429d85390a2e0d1c9ba86b30d5a19545d984d717823f248a344d780220d1c9ba831b1e4512161a3848524b605c400883470dba4dd49a982ff03fe0daa242c6ad0d5e4a5c5d543dfa1aa198c33683470dba397c92d85090a4213c20dfc60f0d7d048626187b6818f05a409040c380223aa49e2827708e9) (ReplayFast.packedGroup 6 0xe5c2cd8b4282df0f341c68496804b00940b74ce181ca39220f1c0e303c514862888520962f00b458b4ccf80e63a1246cc0ff11b1332635693a6998f015c8e6487d8d5621f2402d375100932d63038cce892303742484c918a061a7a085c1cf02151ce615b8738932701e44c944cf8192133a2fcc2db0bf1321e0708ed6801306c40044c798c1e456a0f1c1b103c531663038cc692cf4dd44b34b578d42212c3c388130d5a15ec5ab92f695b319b456c4c218c221dea23dc57b249a11ec3774bc193f614045b24927869e0d3449340c38a1a54ec9ea81d50122154428b80c294ef29dc53e410182b604049194bbf8982482a5cacb95142d2ef64eb85011501271e4e38a189777080c0ae4acb8d562b2a57ac45d15e928fea7d8a3e82030574080815a8f370d543cd4bb9856622425dbc1ed24612b6e85c8ada9767013c0cf4bb183a2073c36d493786b631e214dc9210536492a0b7c02d002e259c49b827502de033a5d6c11909e92b5656a8bca974f2e9c5e54a738daa29ca1d0c3a117dd2eae5a3850713e52ea6541850513ad2e9e2838a168e33109c38c47c7a31a1f1c6104ba585f6219a59dcb3b054d2e7e283811b2b012e764ac863c9733039c1544b958a022f925c9c22d23d92e463c2879122892e3e308924b054e0aa433488a5257d2e16025804f034d2b2e3568aca968314045f34b3f9e123ed40bd8fea967b41e48c24b3ba57e0aa259cc51919052c2e05d80cb040d2bd608d93ba95bf4ffc585900f022604c4aa84add989631dc7708c2695b7373c62e4299896e080c14c4a939ed22a4a53cc67109e129de2818a8294eb02dcac34a6391a6141458e4a0b8cf619da4eac44d08aa033a49dc383135124d62a281cd09ed230e1538e3f0551230601190188bdb17b45c348959c66126242bc67f09fa146c8a5484d828e15c2054c201015120562838fde824b049401847ed8d561ab464847c7a31a141c51b47c18d5a2b0237bd22b0fda1bda378c4b70a1e15ba2d0c6070b411ace588851b0a4e2e7232ac12b171d167628d89ce896b07f4a4a88570f8d00860108868826b1acc9b1412b826a04ac8ca84b489cb0aa48948e3e896b04ac09a84e50cf6142c1d884b5120611b425e93dd02262b5c59c8b3f14ee282c5de8bb089cb04ac09a859d0de2240c3e0865509ca213440a850500aa572a32ac59d026a1bc4481812b0f82015459f8add14ee19545058bb117720b8c0ed86091d011bc60958135097a1a4c2878681263624d449d91ab1181167609581350ba219ec02a861111ca0ec43bd84fb0b3a1f045c386f116762cf453184ad16811bc630885d100aa205442691f110760cc48b486130c8e16843788bbe909b29d48d58bb2902b27548d58a0c8f83183440a46f18bda15e444a95d68d871a4c313939513de074c308862726364e5420882cf090912b6231855887bf189c30686c282572e3409581350b3a0d1c3cc88c307be12b44818b8500aa1f74426918f14f112b6095813511860f7c4818b850b3a1f021efc34726ea19ec28783df22f6436c56d86f123ea43d40ba83c109592b6e1a385371e5a1b749a5836a918704d433d83b109f616744614a7980aa41ac56f412b971a04ac59b490391ca240a340cb9b173d04ae2ce812a8cbb19745c3459d8c0a04d43bd8b870cba22b42f6412b8256167409a8b9117261a0432b8a790a0a29d253cc65700aa2b6c8f883310f3229e256dc05520d62b6a340c0550d0252f457a4b93826a2e444818b98972319ec1d884fb11851676095813500aa2ec42ce8903172a282a481c67b0a26240a2cec1350cf601541d884fb0b3904ae09a8b930cf6143c1d88b690256195c4ea8b9111852e4e09a867b0a1e0ec40958ba716d2282c2808b92973f25341074b9b8a6e48a25ccc65713a92e56282859c9047536c26d48119022208c9ad4655826a282c2828501176212d45d3412ba13a04ac32a4b9380aa16723dbc7b70dad2e462808b82970b280c2828b8496f702e488a4b698252144c0fb84b7034e15d470b8e8c96af0e5c5a1cfd513592ce624c849702262b5c1cb957c96331a4c3db89ee95eb563456d4ad98ce219d462c4a7b86362722539c5370de24a544a34a718a721b72378c2ff0de1297e3cc85d890cf0d1c9ba836b20fa219c0f4888d1413251c36c4867868e4dd41b5907d03d2251c2f294ab0dba19ac21688671fb91bc646689470de117961a385e521a90f7e29883de826b04d45bf4763845e38741718762902b1a4c4a68627263622b49ca89ef069e282227fc5d1171104d627f8135170e45bc02a881500aa22b42f6870114dd282629f80bb1ff61c5a008c0111bc9281e0088e5c88eb004423a47b780221eda091c011024528160088c8693ef004453d49c980223c8a4cdc0111335215e00888568dcb00443724271802209c24dec01129cd26560089150841f004410742bf80220afa003c011000d02a600880a88e2f004438b49938022465a4c4c011211525fe0088b7a92f3004475b49718022348a4b3c01129390bce00882f292b30044958495380222c624a3c01126a5201600888049287004489841e78022079a3d7c0110f5d11f6008847c927b0044978493780224e62499c011298d24b6008944492570044a134927802250e2491c0111e7d24860089268923f00449b848fb8022448247cc0112521)))) (q (q (ReplayFast.packedGroup 6 0x298671083d7200d27b657d957713d9090e1218a612b1a2b12121ca85048629426f3d20110961e1c5a1920110961e1c7dc8aea9bcb503c9f04dd783ea0daa6e5c16d27a254ac28b8669278e21a26e3d0e310bd26364c68bee9aa7354c5424dc38d3617626dcc02b02e936be067820102a9048609085fa91ff470c47f84f2993315149a48c989b4b092c61847b5889e1ed26cbc34707bd08168058e5904ca41d20f8c1f10409363606c8e7e9b0f31e402682cc9ac7073406741c383de080415f415982ba05640e1813c9abb0a2477d4d5984ba2d826a9c60b14a12be60dd8af89a9f07bc9148d4b83a2055269ec08f24c934de322823e8d3301e43e38ec90d31348e217842d0db929c6466934b14e1345631386970ba604d62c581349927189c32989d50bb120469c789ba8da72044a9044858c221b4c36a8484913f09e4649889e8c7744a49a146398c7618e406745038a062b8a619c62d0ba630ca687c60d28d533d630880b905ea0b3c59d4cab943a14045f54b578ce217ea4e5c3490696275476349c5a02e481a10fc259121e087c25048c7918e4d7a435c27916ad1cb65a9886a8007272c4e28002822b095c3968114992719ac2504095812a0edc2ba4c918bfa17fc2c8840898eb31e402482cc8b8300e42e04c6d9a6e015469e83d91955318e15f85fc8b6b15e42da4c538c162ba2627c82f0c2a4ecc4364c4da9fe301a61fc51b10f530ae35586af18e92fa63058ace97bb0c9c925835097833e046fe83d71f0d2c4658890b6976b324c6f44475a96611d42794bab819a4a3a1cac66d0cd60e5205ac0bb019602d25add157054d2d4e5a98c2b073e2ff25a9c39f17a12c4e5f0833716912c4673283d72175298e9098c6c867b318c19e8c3f0a32316a4c6c39f179125d6327857492c7144c1d349519c8a173a3dac9590f6922064408e2c91134684a348366910340c41ec9034895739c42558e7a904b0bdc1af827f064d095612a91c906d51f1e3e3951d1c52098c80047c7a0563a5c7f8479f9c52407c1ec901a8ed301441d64205840a251a359c3a7047d0bc615982f08cbf401c1ec90088c130d2438b459b8b3638da178c0dd04c60bc4917806482030d8c08045e382020da22e6c5c70b99177e9ac82630b3741141eb904a8b2f1acc5888ba3176912a601b80350005120e06d81e488f738ec73985e31cd50dde4ba83771dd2395a235d0b12152178c831439da5fe51044f74377931a0f5472843339c2a387a16ac9df0a022ab20c2c265198d045616a86d88187045434280c30d3a212c3c38aef1f72045454440c3822a030c19986850d3a212c3c381848667308406181150d0a1a744258787030a0ccc08a86850d3a214c40580c314362fcc5ee81db24ba222428b8d8717d1061650d9577179d04a632f84828187045406186850d3a212c3c392cb1cee05b45f487f50fc22fec28881f70d3604a45e784a9030a43e428b84c10add0cd6286816d1101030e19a86850d3a212c3f0811517e62fec5ee85032286030c358859723e5030e342869d10961f845f98ee102262fcc28189630d0a1a74429880b187a030c5f44335822a23945e74333822a2d4a137c07d00f20aaa0c5c611294d055ea458950822b11ec0c5833508ce045434286ad174e1a7a08ac6850d3a212c3c3830923da010c424879111ea209435686070af649349ed8157189e08ac235869f135a0454280818106ee11949d786e706661da43e5826f26b656dc95143358d360cd4342869d10961e1c18481130a2207dc0d0941527050cd619a847b073a1ab434287c70d3e119e8b194fb29f90e76342869d1096055c8758c90866b0cd423d86850d3a214c405884b0fea1e1c42491ed044e0e7414a86b50612044c3568685240a458c1ad8bd908ba030c3778be50bbe43c21cec33508f61a1435683a10d3d0cd60bb81578d0a313492680470d3a212c41293db0af6181c42487910f0e1ab4184822b0d3e26b423588f5073a119423392c6825304a40ab879e826f0cd409b831688f71a6c18e86850d3a212c3c3847b25962f0223dc47b0d0a062c34e88531016212c14a859b23da2c74469860924ba2c2428b85191b0e2c4a2cdc6ad0d0a181c6268a63240d11ee33d847b0a1e0ec223dc18b11ca11ec80b86850d5a1a7c5ec86850d3a214c40594fd06b6497428b85191b0e2f9223dc6850d3a212c3c386ad0c0e166c926418b831611ec342869d10961e1c5d589fb2aee2d6a5d5c6070d5a2eac9034bc1896e375c0ae815908e207bc09e418b98a611ec342869d1096143c25b8f350226427424f8397249a2f040c546098d5a18220c5c6ad031620b2648c6ad2785314e23d8c530d5a1a145a786070d3d2d5e196924b078111ee23d8b572b561a6c0ab86850d3a212c4098b4f1ea62cda23dcb570d0a56ac34d815719221a7442588130f0e11ea648cb470f3f07dc28881a701221e7c25b94d31d19055e28881f70982055ca0a81a09773005c09e4b57969a2d5c3428b4f0d5a181c6488b4696af2d3c2898b56968708c4183476b9c1e22c432946e99c1e096c4588fe4899b098c5dc447b88f6299c7dc8ad088f744b4a90446b8c0e1a8442486ad0d0a11ec34f439daa9a0dde02393db0af61ab43428309045626b447a837701f61bac374876b08d613341ce92a3057a09ba304c60921f9166e90384fb23da) (q (ReplayFast.packedGroup 6 0x10e41e1826f1242033c168882e8787175c524896b03862ff49bf8c0680d73a6418b85d3075e4eac1fc400f86ea163c5908086800b10942d8806b012e003c0028fbf0785382603a93168c5723ec03c862a9653132429e4995932a07e40674a4994922b0c1168b289c0f074c4954df3862e1022598c68b062a2cc441b46e584963ee41718f328433183413c82fb19d637d44618e0d062e012c10c913f0dca10d4a8b45dd862e1772507c279141d12a625480669bd320bc9184dcb80ba01dc20e91e09b271c3c5ecc7db17b13456896921b045a2b4257dd44d15f5324e12180c298df395472d84d11c0d2b6e637824b1565298e5318adb18a131e631285d898e33b0c2a3410fa79e19cc0874c6982da54ac631c669065930b678a94189853170ca204c09882a21825ecc3d50331003639291bd094e108c0068310975300ec0338f8d01b63f025d3d5892251298e56d8a62973707140e38fb09733390483483d720c925e690290d08c9319244bc4b95a26e32025c7c90f1c1e0a925a2d4f508112cb605c9314960308fc3528390956b241c458916894c34bfca2086d69387298480248d98006270c1ea8e8b1f2a3a2c75a8f168957247c156440f8956103a41ac51b11b112ae25583d907b6431a417cb9916751de628f87788137006404d47798d1220bc41a877895131a1ca094a7394e6290a53ccac513c22adc5518d93152929ce08d8c2c8de7084c37949f19602046c4f84a718c16546252fc12b168928fe118937e834b1aaca0d412d8a2604b40d28e109397182c4e549ed88ba489a4e5c23526f5271622e868d295d264e34383bb0a3e322a470c45d0a3e460a281c50315d1219e1cd912f1f1e08d459648318c1a318a409c2772a1d1bce63894690ca51b9e03d807d00f23ae4155467f873e2d1a301c07d181105a60b4832c824f049c0184593a26a4b9c21b8e4684f709ec6d64317805e416a124c6f30f5d091e4708942848718dc34d824312ce0bec3018866848718dc4b382fb0b2600846eb82270662090c33f9201107221a44258849084e204c3c387912a422a2451f950b061a566c87f85a711ea0c5c1248247008a03dc2be861d1062258437345938c6e259c0c582fb0d3600846eb8593132617644e286290f5d27160c58ec7089a1eba4c9c61104f21bca4b3c23d0041256613c8bdc91c309f44b342d585aa1414aad48d98a3e289a40ac6ab0d5e2ad231bc4b3044e47b22c9c2c9047912ce2c98021169e285c2598bef229a2ffc06181db202e2f644708637275d12ce259859311b22ffc01080c3102a1274aff8be4902b164c0108a1717fe030c5ec88151796181479a811326be4274313812091b3164c50b8f910c0a2f6440a877b1795089618182248967164c5ca8ba72b564272090c6710241119e3a98467004612ca233c46718f219cc00d85dc8a5f14241d84467859a31e49e7939d0ea6119c00b81cb02ea3aac21a852f080a29e2411c5a90bb11f0616d87528b27164c342918916851ed630689bf121e34522c9c6850042275c061869d10961e1cac6957714a224dc53e42258b26089223ac50d08e91bde35586f683af18940eb420f9736083a38cc05911b11a7e05b8b8e8caf140441142c385861c622bbc0e32571119e074899284f70f5c6d14021804209ec34d84670c220beca4f90431bae0d2c1a489470e2e272c34b85d888cf119c13d829508ce365c0104467804209eca4a8467292a29cc2bb4467868e119a2bbd49503fa391c22b87b484f7008413d8ce30aee33aa301d49f0c0618b453981f12a6e1762301d49f05f618447638dff089e11444ac8a5e8aef0d1c13a92311e5a247c3198d231d8d09ee13d857700420d1c1ef84770cae2ea4ac68a55216a2972233c6dd0a6a14dc46684668aef09ec0108347202e0f7c23b90db0d0a1a7c30185770f82271234fc68518d21a7a301c67b068e4dd40b8850b14e20d9c1b5814b02a24f722bbc69d10961e1c7dc89ec84f7008413d834721b615dc17b82ff1ec2165e32386dc8aef0d1c233c20306d509ee010869b0c1a189c98d8347093a4a5cadf84110a6a14dc13d88cd1925090e1218a8c804337cc0108a8d17fe090e3018656827319ec6f440219852090c67584670c22410c01082fb0ea609dc13a89030c22372c617949f05f648044258787102619fc34d81f5246228fc198834510d220e4309865313aa4b642ec8e090aee17ac09c90c9298a165a704d28d0b92167a63accc11af6099469f4c2988ce090c01086111b9607d4918833115b621a249bc27918f2361c63a801700360a342ee867327224f3a2eec10f086a1022233c24305f63824900884b0f0e19fc355875308ce19ec1d884fb1852090c70482fb0ea6119c33d83b109f606a4900884921ee19fc355869f0c220bec9048ceb121e24dc5428bfb17ca398428d92410c26177419886531c4a48c4886904e9bfb37f49184467a402212c3c3867f0d563f6c2338c298d3e28fe3038b431511119e7ed867f0d561a7c2338a3f18513826121949f05f618441019231066220e430986531bfe113c3d74deb8cf637aa6f9cdf304851516761854490af3984aba88569bfb07b44ea4df385f61d4a6f5c60f27f5008628881fd19d648c4aa5833106464e840104de98a2645ea5c9c7871685090e5c982429bcf5284a8f4b939bce53a46f38b931655) (ReplayFast.packedGroup 6 0x50b449f45cd9a1e4a6a10ececb1c5a00d40789035082e2dfc06883710e121f2c3ea84450a9244dc26480d1016e32ec0438cfd1acd00261d2800916fe03447168577205e087403380371e560fd45cb421d81e240d400483a5206215dc817841716fe034437c87030fb6112c2a4804d01ce3eec074902701e240d420b805d16fe034405d80b701660fd42dd902d0b9a40ec4a9821d13a240ca10ec2b7237a01741fd896d26e608742d481d923f2297a2e6c6d514e916ee1988355190e0db448045779c5a40c45bf80d10076019c37c87030dfa1f6c078903501ce3eec0749027082e01745bf80d11a8e221422590330a92094c7cf80730356321c0508c73205a40ec2dd90248a4b2f6438143a5801202ec6a383a48817221481943a587de173497f40098176351c0049037074a40c41f78c29079e2b6489943a5a0720e9481980b7017202ec07890350a9a3eec48f8ecb00e238b402b80ed204e10645bf840b05020a241428fed204a260c9c9903b0bb60adc39c88650a4a4b243ec440b816e02e405d80f1206a15347dd891f1d9638b420c8b7f01a24c3c41f43a581e240d42a68fbb01da409c05b80b90176247c7658e2d08322dfc1bc83a5107e1c2438291dd0f5a16ac28c83fe874b03c481a8b7f01a202e41408289050a3fb481293930bb633e2004d03900123774765413f827e3d8a1b8cb7f0dfa24fa004c0092062017481c8b7f01e240d407480e7204e3eec1b8903300ee0e9481d82b70aed0e96819837901ce3eec07490271c5a0174078903520722dfc30983a5081640ba1d2c419007630247c187d50fa6376c13287b30f920ac41d286d32395102e819807701ce3eec074902700ba03c481a8b7f08161b34812440b809a03a40789035081648842e0ce2d16c217047f6440b8e061f6c205437181e240d420c8b7f01a20dc4225440b96fe03c481a84190ed90dc60738fbb1c5a03c481a8b7f01a21f548ee800101d2409c71680f1206a02ec6a382b5056e0ac4816903b204a17dc205837129ea210436885a90791002681c80090fa240cc1c58ded1d9603a44544deda07237766ee8e2c9153409c15b82b1207622a48124ddd81e240d420c8b7f01a24c9c5bf893e8fa303c481a841916fe1f443ea87d30dfa1f246ee902701d238547654ddd81e240d415a82b7056240b481d90251bba0bac8174ddd936213441918f9e8fa32dfc07890350edb0344222400981e240d481c84191bba3b2c07480e7204e1db47168fbb01e240d45bf80d10003015c3ea87d10dfa002400080668edb2dfc078876d206937760789035207210645bf80d100e237747b180590376444a6eec07101e240d481c841901a202ec05c80b31c4a3eec8e78e2d00ae38746ee80ad1f3e40b47168035204e2dfc068893f0df61c1c6f64e2580e203c481a9039083238740048e1f80ae38b270ecb7f01e240d4068926e96ff2dfc81b4d679e5602ac8194b7f96fe02ec6b3936f205d359e0789035185f0f6c7164b7f81e222022ddc5f7063e359c2dd950481e303c4081c645207502ae0bb817b1f3e040c0554a77801a211e0a18f6281e338b40758ecb006a034453b88472982019c4239031084a2dfc81c80f1204e0adc716805701d63b2c03880ef1f76034437c8c2f101a06ac7cf4847a06e2dfc81c855f01e2409c15b80bb016e0fac97f9135108e449c53a85a906e2132481986c108420ffc3e6d2570f992dfe0778fbb036203ac7658e2d084e03440789027056e29dc81780571ece1bf470a94c116fe39149b082812335385649f8e2c985f1bec38386f901e2409c716805701d63b2c01a807101de3eec0688c2f190e40b46f6c089050a0c8c8124c2f884a108481894f3206529de81b83e5206210940789027056e38b402b80eb1d9601c40778fbb01a20fc453b87130e0e2dfc02983ab23360a047978f2b172f124c1d34b7f80e238b401a8b61198d29de0778fbb035606b4281cf9f074350547b142938a0629dc116850307422e5c53b82e3185e3f6c35a8fb925c21e2c198877502da0a4c19543a1874213ec5bf92d11fe92dfe306850305020a547ed450396fe140c27d93eb1fea0e8612183a096ff30bc5bf8ff50a063f6c27d80c31b4305b47494b97a1ae2d325bfc503164313ec9f54a0d925600447254a0388be046c8f148b18a1e3ab2250c67307be0c7c250482784ea0aa2012c025019e05d413a832a85f313f417c41298fce04a2366c2b10aed1ace35588268b1f036c96743c38d6604aa0e1c56d0a2213ec74c806b03860f0c5bf8e831405070e035856d0a221af474c85730c26163c11388b10c8e51fc11e882f04da1b346d086d3141a070c5cb4a0d8236070c50646cd80d63a6445886cd16fd22c61d38b208d9b15cc2b686bd00d6163c45885111d321b341d38b87164330a469b46cd844e1b341cf8055140637b411e85ed0c8e09e441746cd874e17441138f971dea51fc18b81c32a0e1b32458ce990ada14445908e9917a215b42848beb0b1e22c43f4956e96432f4408d8a1c9163089c798458f8b1e2ff474c806b0b1e1cb41d38a8b046240522c7c06b0c8e0f0c2e888b10f8e29ba1e1c06b18523a64359406b8ae615b428883c31402080c03586bd1d32191c25982ad2526175c67d8a491e524004545844705c627c21e1c573247215b4288806b09f61af41fc82010966))) (q (ReplayFast.packedGroup 6 0xfdc81b40fd81fa40da0ccc43b019d064e071893f0df61c1ca19406d9c5a000642f81b101c61f543eb80010dfa1d3c49f806d1366120c76582e11fda474481341619f1a1c0c3ed886081fb02b407e83ef206103f605683f501f9053600380a1056a40ec47d902c81fb05347dd90351c5a038c05683d3205e3e3438187db033102b681b80ad029a3eea056c161000e40dc07e80ad1742050c7b1819325ce40c4a608b81094e320481c41939c5a03f48179035185e40bc81a8f8d0e061f6c06d81992062449c20541619c5a058407e902f02ee06bc81a81931e1a3b2a0c9c1d5000e064c0de41af83aa05840038e2d01b606bc0db81bd833a0cbc96841b781fa40bc716803b02ee001c76580870e121bf449f92d9298106be6a3819525ad058681b80ad098d04365c8830881fb0e9c056c0ad206d03c68939032815b12ec249902f015a40d423c80f12062449c716903307b600ec7c68375074503c6249902f015a40d423c83d506e638b401d83a31f1902b600380ad27ea4b646409031207240dca608b81094e211a056c493206d02ae1408289047a3fb2044c3e5206102160a38f62800f02147658e2d01d2409c003903901123eec078903516fe02b40559024815b015c03a86cc815702147658e2d00ae03a48138007207202247dd81b101e240d42a68419074a19cc337867501a2351c748831f1f3e40b4039835512f90216003903901123eec0d880f1206a153420c8b7f01a211143eb874f03c202ac79580891f76021405b817702f617da055c0f1206a001c81c80891f76153420c8b7f01a200f40bf8c47010d02260039039017602dc05c891f01da3b2c81380891e5602ac39a80ad0e723e7c0db817d01f20582056c0ab0e1202dc05c80bb123e3b2c41f8e2c815702dc05c80bb123e3b2c1b88e2c81130e9405587d9016e02e405d891f1d9638b401a80ed204e2dfc0688b611fda307c14486fb0e0e0222055c0ed204e02dc05c80bb123e3b2c7168b7f01e240d4027805116c23fb48178c1f0512485c9a84085800e0e9433a84c9010a02ac7cf84f30d7a02b4765817b02fa3eec79580ed204e03f40278b611fda0ab41448a5081fb0e94264808501563e7c0568ecb02fa3cac0828007077e4b32056c007074a132405583bf1f3e02140bb80e71f7605e479581050dc102ae0789035000e40e420c83a5064240b419281bd204a02ac76580e901ce38b48138fbb1a3e15341aa874f090502ae1d28321205a0c948128007207206f4078903508320344716805706e20aea042c0f1206a001c81c841916fe03440558ecb015a3eec0768e2d204e40dc07e81471ec602144d0810d1f3d021601a805700e21cd439b86fd0e1602c460f82dd0109043607690271c5a2dfc39c884e81fb001c81c81b70376140a056c007207206c407890350a9a03440f08007207203c481a8b7f1b8d02ae0789035000e40e420c83a516fe034407480e71c5a409c7dd80570a9a02ac220902d06da0d5415a81e30e9216ec0569355122502ae0789035000e40e40738fbb0a9a03a48138e2d16fe034405d8f630cc21d343a487510dfa00343ed8ba92062338481792c50b8640ea003c3a516fe03c481a80d10da23eec0d78007205e38b45d4803b0df21bec37f87310e0e1d3c0868f9f01563d1c8f581e11d9615240749137204e13241aa8163205a03f410e40ab800e40bc5bf80f10da238b45d487030fb61bfc3a783a51f7606bc81a80d101563b2c0749027044244dc2a48ce103ca40ec1aa8711205908860558ecb0da23eec0868f9f02f23cac1d28105000e40bc2bb8b7f01e238b45d486f90f5a088481a84c9136240cc1c586e106fe45f2086c007205e2dfc07886d11c5a2ea437c87ad04420e9481a80b7021a05d477c876c8157001c8178b7f01e21b447168ba90df21eb41108fbb074a40d405b817b01563e7c819810d02ea13244d8422184423e7c0bb8007205e0e943688fbb035e2dfc078903501a238b45d4803b1e1a1be437f91eb1d961cc43a780e903c2409c2a48355226e40b4264844102c603f47b1422182ee001c81783a50da23eec0d786730cde19d45bf80f1206a03446a38e2d00ae2ea478686fd1d9603a42bb90271d2253cc8129033082a31ca003c0071c5906be0d781ad205a08762208f62800f1b443d9800702b502ae0bf80aa800f1b447dd87b31ec606b402b83a501e240d40688e6d2062105c10e80e9009a409c2e086fd18e6409411087d100ee01cc8198f9f021a001a3e8c3a50da23eec7369031043a03a481380570f663d8c0d680f1206a105c068804d0b821bf463990250fa20c7c81645c1874a03c481a85c10fb3085c12047d18da23eec7369031043a03a481380f1206a105c3d98f63035a015c5bf8355190e1d2424183f50a9204ac53a47b3874a02dc084813c8da31ecc81780b3017602e44969027016e247c3688eca8f6702cc05d80b9125a409c05b891f1d9638b41d2866f0cea2dfc07890351a8e1ecc7cf8f0d1d6205f414082891e563fb402792bc8f6702dc05c80bb123e3b2c059892d204e38b45bf87391d611db6264876c8e730e94339866f0cea351c14287388edb26c481947399d2240921d2c3a5206d1b467168b7f1d620a0414482851fda4094029921e815702ac79545f787823e7a1d2c0091d960e948188e2d01e240d420b8b7f01a2) (q (ReplayFast.packedGroup 6 0x6c7a792d915ce4702044c6510c8a02aa006c1d5001e054c00683d31a8e02247cf80f90992467c4b192d681f3003471680891f3e036c02b80f9000240cc005841f036201dc1f2903102060eec09f858f23fa147c40086450c4240ea081c0891f3e04fc000903306f238b406d80570016107c0d880771b961c4c38d91dd0f92200c1e384030a5a1854081413f839201ec00382af019e10bc81d82b70325022671680db001e3cac02b80f9000240cc005841f036201dc2688df10aae1cdc39880b10e92077c1708192801b03e409f8f9f00f600340e48e2d000240cc005841f0362003c795800700ae00dc06d80670df21bfc8de87ad015e1d3c15781e1019e10bc215903b20620de42d5896d0a32185c201400d8016003c7958f631c5a00dc06d80670df20034044413f80160004819800f1e5613440d940f9801e3cac0bb817f19ae3b2a005d0372072002c09f8881207203e40038554827f40e407c80070aaa003c79590391c5a00dc06d80670df21cc437e813f001640c401e8ecb009a06ac7b181ad029a07340bc41aba07204fc01e8ecb009a002c818800f1e5638b401b80db00ce1be437e81d1029a06aca0a8f9e829b01e40009033083a017403b8007101a0abc0a680cf204e10ec81d8e09289e409201ec00f1e5605fc01e418d81b638b209fc007027e10b407c818d08b104fe000903301f240bc0c6813f0fa640d40718884831b40bc00090330a92157c81a8161815a38b209fc0012066001c07e8c81206903f63e489b1099204ac29e40f987ea0fdc817800b206240d40718e2d00db14947c6400b83aa000481980071cda40bc005903501c601b41e98e2d1f1a03c638187db110901b6003800f001639b421b9135071a01b486580f080db4bfc2e8806c810b24d429e406d886e44d41c6801b000e003c0058e6d098e0a34708853f2382073476587670079002e21b855f248500060078f2b206e02147dd80011d9605fc01e886300023b2c0428fbb001e3cac0bf803d01f240da000c0851f76002c817813f206a038c0008431086640c481c818d07aa06c42a681e102ee01b2000c001027e40d40428fbb001e3cac0b080fd20624444a7984c91f3e06ce2f88e2c81fb38b409f9035001640bc00080851f76003c7958f8d0df21cc407e854904a605e69548f9e81fb04fc81a800b205e3e3437f874f082e017400080851f76038c03f800f1e56001c07e80cf055e05e47cf84ed234e151c8f4801b072618e49cf91e482f301cc0d581790b1d00060428fbb027e40d4071800b205e40e40d8854d031a07840bb8e2d07b600020c6c00b205e1d3437e8f8d1c590586005902f07a60f548939030827f02147dd903710c603e2042d037027e40dc81a8161206e021420b9037031a002c8178e2d1f1a1be439286fd01be015c00383112072158412982711f3e0abc03981b323c106360078f2b01ee02120b0d03107de449a005d037001e3cac0db8ecb031a40c40b09035007a03640bf817d1f763e7c716888109521be40a38f63001a002c81c4161a06e063421483f102c106de81b83f513a106be22c81638a1e0e9a01ed037001e3cac01e8e2d02c606da0c6c3e7224d058e81a8e2d1e1a40bc06c8d4707a62204139838318ca50cc38787db089215248ce85c70b7a17441c184c7090e0dfc33b416181f21d647dd413f88520fdc3ac40f99c5a03e4818800f1e56036c09f86f90dfe1d3c0b0817702fe3b2c28e8cd709da530481c800d07410586214800702c20fdc22c41618a92157c0f081b1207104fe06d800f1e5600dc642806729820e142a084ef1efa06ba07cc00f1e563e7c07c8179035638b401b80db02c21d343a586fd0e66019c0b1813f2981058671680db001e3cac01b8f9f035605e4214800703c2152422c83d300ce1bf40078f2b0e6a4aa209fc4c90a8103c681a80f107060fa48939033226a10dc81c8077135240ec209919d0b5238b406f800f1e5600dc02b8549131e0b0c88d902d0faa1f4c37e870700ca2d8409f8ecb009a0eb209fc00f1e56363465d828126663eea07ec00f1e5607440e381cd1ec63eec7cf81790cc103c681b902f0a9240d471680ad2066130489340ad9f1a48ec6044041a7f22e82007d03702c204fc0079235205d003e0568e2d031a3b2c01a80d300e2015c2a480f1206a15ac2b2855f1f7640e40d880fd2066107c1ba800f1f3e078c24180410f961f3c37e870f037a1c6a020d0330082351c1ff84c90782072c81683550c9e409a0f1c0d3006a06c402b874d0e961d2437e870728a206f63f886df05ba064e3289026801f05ec00740fd82c204fc89340f1827e058471680fd082a03c20c6c00700824c420b0ce2d2062058481a8881082e03f481780df008202b42a4800726da3b2c993893e82c304fc0208161205e124c4654161815a15ac7dd855f207238b406d903107ae00ec0338a770df104fe26080ac81fb02b42a481608083351c05680411d96001c02488e6808302b40bb8041205e38b407e8fbb031a40d409f8192831b0104817903709260fc41d3413f8a2215d4a648e6d110103f60bb818d1f3e04fc07e8e2d01a61c14a1940fd8e6250ba055d03b056e409a020c0ad206e03f47b1804102ee15247168f0d206a15ac7dd81ad1ee219440559026836f24fc06992ec835f19445b040fd828640da056c0fd015a) (ReplayFast.packedGroup 6 0x323409f860b1a5e45b225dca7117f112e627d8497052505e61b486a90cfa18fc88b817915722b1c52d8aa5061b147c9f5954b04a213ec0ea8331282505e61b4805f0c7e12ec118830d0f16205ca908179135e2c7c63f83c584320f120bcc4bb0462017c186878b102e54843c687e7096a1aa4337866d0c7e445c2778ee102f22cbc64b8c31270a126c8be886a82f312ec118805f1e6e21b4186878d0fce13bc77084b506d218fc35486cb1a860cc4128823d15fa12e40bc44ef8c7e2f6a25dc4b506d2017c354863f222e31dc6258c8d0a3e42cc891917d291e2b7225cd17d224512d631f84b5047a12e45928a5b0462402a25cc39700be18fc25c84b5047a08b480544b9aafa2afa25ac4b50bae0e9a25ac5d727d611e648d849502b1110662a8c31148a1174283949086d3080c5da82030ae619441b7405f86d2110431f805f1799110602f863f0236124c50c41ab948a046c618415d835628e202fc6a90cde18fc23c805f06d2057454743698226110202fc113088211e4354866f0c7e445c02f8a9d02bb092c25a800080bf11e4354866f0cd618fc25a80010496017c30986150b622a642eb860d0bf6449c851405f88f2057402f836905262f240ea851f2806350a0aec47902260cc40ae81d504060a4c5e4851f151112d612e84a9920e0c9a23cc11b08f2445c24e849313d1127631f848784960004222c907088911e623c8113177511e608d8479090e124c51544878c7e121424989da890b092c11880011bf6402a23cc5d708ba1aac23c8a6f0ab22e1a23cc11b08ba11e41498485090e124e0fa85e2890f1aac51b855913bd121628f887f11c221cc3f786cb10120cc49c08550888b383c1b344418d5219b42eb849b12360562218c8171ba510ae4918a04882b08b4584435b86b62fca205c00b1c0a097c70144018b864bcc4f743ffaad6395a1f3c75f21dd0f9630880b926ca0bd431a86530ab6175c64043c1abd60cdcaa0825f16610e963538b608747184411e43a18d7a419a1c9d3591c990e368bf8308871715e44e5437f852620ea1bac579168608c4a5141618ace0582094c231061a0cec094878c86e3365c14a436d9736081a1b1c66715b10cbe6fd8b8e862346dc41842dd8d0638e215dc0a90d850036077800c82af055c149418580720612157c07d0d310a3629b848484e7142447f41378d2204da138c31b098612d2135c645172a1b5a122c3031185088610e88a512b233d49ce421d84f219a47c5895883cb0bec6ac8cea83c7320c19b8b6c83c30944483800083bf123c1d341d18cbe38820e4c2f5104d06ae08d8bc8815314245ac81c90152497ca4b81aa815307240e894970c6602a20e4c49d0a6214240e4855283a3127429885090db60726336811909e106f631989470a7625fa0dbc691140506ce36d84410ced06ae22b8946832749849318652831b092c5454179a00640320b0c5690aba070c329414d8ace15740e1413fab462b141168b2a8207291c52091ab13cd03f65248d2c81f3234c58e81db1a2903de5be8c8903b6292a078c61102da14341d8888d0cd2008c44193d10b72249c7768d3d0ca5038e1548323034503566488bab2745034e30986d2815f092c00040ad80a60eac25c83ae8157046c51b409f81220aa2044cb11048a2bdc1eb90df0d8a4382033c50d1b4101161f4919c801f1444259400b9c023e641318f9a800f369454e4001a06e002c1e98e2d000e000481983eb07ce40d4033902e8017003c81a800700163eec5919036801f0004819800f205e38b41ed8f8d015a1be437d85490f5a03f409589b1174640e2007d037000e0e0c89a89a9233a002c7dd8147000e10dc81c8e2d07ca40d406f903b082616a40078f2b006e015c000903300ee3d8c0dd8089008a409c15b82c3198e40b45b0832300a64cc2044ce2d01be40ec000903300ee4094a5f82bd0f4653da022d03b000e10dc81c8e2d01be16a402b800b1f7600048198077008a0b0c816404586c6535c5d5400780163eec0038147206d00f621d86d50c79001e7b19031000240cc0078f2b1c5a00dc0228007007a16aa003c045001e3cac71680371ec603dc000903320620de420e805d00ee0f4c44086452076001c81c81bb06224b6c393872f04121f243df8401078e176ca5f86170f72037406990271d960a7486e400780163eec003800c808b38b47b18001206640c420e800b1f76129c81c9037038e158402288810776447c9a484c90d8219140448cfd0f9a40ea022c00f1e5600dc000903320621074022903501be4f9a033cf8d01be03c2022c00b1f76001c1fb800c807b1eec3df872b0e06027c7c4400d8ac63202005ce1f0016003481a854d01c60004819841f036201dc94f800d007a3b2c022902f00ce002c81a854d01c60004819841f036202ac057893b20760adc15e9027204a187c0bb826a815f003444086fd001a40d4071800f1e5639a471640ab801a002c81a854d01c6000481987d52235019e022902f07ea40da022c0012066002c00690350a9a0582006c00b03620004819800f1e5600348178045011240dc05583d307d638b481880db00ce1bf46e540ab8112002c0009033001e3cac0558ecb01aa32ec3828e1f015d02ae00680ab20625304044800f1e5600348178045001606c40009033031a372c37e80671c5902ae0038d4725ce))))) (q (q (q (ReplayFast.packedGroup 6 0x26420cbc96900ee01d40cb896081ab01bc2ab87f91052035445593db114d03562ab87fb01a9155e1ee806f0aae228a06ac06f0c1e038c44783dd10e61b2413c861301a9155e039807709ba22822a6c54101c60f74039807700e215344d3891d03b6195c23189968a9b01cc03b84eb27121cec8b08f0f0a0b253c1eec0e300e601c42a083dd0a9a2424270cd11023627fa1eec5410a0a38d44b483dd0cf2038c03980772712076c39f874322a61ea4183835d06b2089c16d83311f621afc15684e309c23d147c9450587ba02a44aa43dd8a8214144b480e3123a0f742ab89b887bb4e2439f9153061255dc08983dd1309155e4b48e3520a1153671a94e48a5f0c1c450845d2bde1664453450589d614bc28289690a824e2439d90f70c1e19e413c83b105922574343854d0ce64f3c9ce84e706623c6c2ff454da73e184c364454180de225a297c5050c1e25a48288954832f17bc0cb450589d625844b486790a0a14bc4aa450580de14143558541112e4e243a286b68a83181c4ad44eb81c62412117c50f125212dc458935f19ae15042b784eb199d01be4b480e3045e15844a7806f1c6a3c7c4a2807300ee4de43fb915311e23ee446245439f6e3e842d88fb287cb10a407585d708b1065e2e8895c80df065c03880770a8601d476c8ccf0646059c2ab806f2b9a14f2037d3eb0a8601dc03881971e0201d476c8ccf06463ec4777819112de01bc1f28ebe8a87155c2a182790ac9150e2ab8197124a059c2a685430acb56f408c454d864215349e08baa8a9b19e48f48b451bea1a4c59a4543859a4e8c2fa85dc87cb01dc03886c51e0610bc77f854d12a901be0cb807100ee333c03a8ed906463bbc0b3855700de150c78093eb124225bc0c88ee31d7e0d54488851b1225065e0cb85650d261b0404782810cf20274051806f00e601dc03a80f10c224fac1f2889f27fa48647d18f93053a3e9438b834f0f363eb22b2c07300ee184419c896f12aa24144a78f0f0a361fec6204197832e4faa23eced31e1616c477e422f9c6a2c6a071c56501c605ce261805e81c7270471a80e3139a15949ed882b045e1dec4c040e39c6a05cc47e847d01c622bc2b2807300ee01c435f948d0a1e268c124898088fb01c403a867b130227041178777183505ce07188af0aca01c403a8deb0c1e260413c847d291a318c66881730dc2046c674447d915e01cc03b8071134609269bc87fd0e8a3442117c0e3115e01cc03887431a2108b630782790491038e117822d0aca14440fe834506860ec430882fb0cd2038c23e808f299218ac329422f91fa08bc4e689c100e201d49ed876f183508be47488fd0aca27041168511045e01cc03a917b047a34a41918d0a845b15940fe92310aca47d416d807100ea23f4474820d845a08322b2c5650ace25a44a7894900de0c6c02f84bd0aee27243fa8807052601cc2cf89851bca40722cfc51908c601bc18d805f098a12f42bb87fd13921d143fb87ef052601cc0388d110ba225748c1889312824d7483f457780e601dc9bc90f112e5159e2b289b51332159c71a92d08acf01bc53d89b9131613ec02f807300ee13743fb87e3098a12f44988bc91ffa26aa2b2c96912aa19e42b28e352a56225a2b2ce3529ca251403980710236344439f87e31dc22522282c505112d158633c8e352a55155e28693ea89d3090c27485572b1a1a844258561159e1fd464986370486019c2aa8b4a8ac313a41218b4c8aab57142aa90f08aaf090c5a484e989d218dc289867b22f6324a274c4e90d42212c3c3958d0aae2d0c5284557915a324a274c6a1109243dc42587e10526324c31b958d0aae019c2b08bf717a62f845f6914309d230f22b0c6a12b1a212487b85570d4221543d591ed1926089c3a982db0b11155e5798ae9146a2b922aac15f07f6043a2a9c1770965154624989948a630d2c17d86110c1114b650e8b5503b62fd2272c4e5054d149691282ac8a3b0cdc99d4503863a300c0578a8a89df184417d8de8897700c449e8f18895329b44f38acd15761aac8f8449d90260a52249c1e906d506660e38198890b1a2c3488c5a842f085c10a9391227d105635784ac86d30da497943c588da498a1b4c5d50e8d0d9e6f3954c867708c41168aea861b293c156430b84ba3c1425441e18462105202fc31b00bd05e64d493371d8d017e02f8a85093a05e202fc6a90cda0cec1b484b902f2017c33e863f222e0784a5c8485078a0c344fc8a590616182c569430d951a176c53884bb151a0c3452841e1a22e124c5468493222e18fc354805f02f2175c1b4866d067612e40f083670cfa2a0c53884ef05f60c3455386070c2a168473144ef94aa1de452e44938c7e12140bc41e194de124c5e1824b14e20784570449384623e5ca9043678d5219b419d83690972124c2eb81790c7e445c3028e310c2219343068367088a0cc4277823d16c21724565886689df02bc53c433b82f218fc88b833b0bae46745c383690926246c0ac8cfb092a4fac11e84ef0c96193430684450f3e2d8458e813f15461de456044ef8bae246c0ac849319f61254968433b82f215e41cb805f06120cec3c588170b3e168c113863f0bae29bc8ce957b1aa64facaa58ce312c603bc9b644bb94aa0f1455344b5a1c2434c1eb8e8682f31aa43368369096a12e402f863f222e05e4140823d0976) (q (ReplayFast.packedGroup 6 0x4a5c051911e82030d7c08040a7814e06f40f4834b2462259a0dec1bd12cd07c68a486a0837b06f4053834703ea348c165836a837b0d1c053880f03f24dd40c6c9471d8d029e4b383e7037a12cc2cf834726ea0bec7639231031a18cc0f880a68b3f0d1c69182fb08aa063401240a7a23a179470680a724b516661a388052a5e06344b843e79b860bce1a3879885970b2c17941bd92ce0d1c9ba80a321aa14ec29c86d905e60dac0ff81bc84370b8c1f3821a82f7382c0bd8dd48b2f06ec26c458f9852194a2bbca15106a287a2b3cd871c4d0ff63648ef1084e0cdc3d5878f0dea0d5c1ac8307228a03840d883fc88833ee4a089170835706ac22045658af21a3c5c98793103a45aca998f5480e70c7403945038186140a2b0c36102a9155e01d8ef28aab08f4259454d87821e74251855880df01bc96d454180de163a0c2c06f030914c603792ce8a5f01bc85f42c380de0b0a0dcc06f037112460378490814301bc050450580de331a280c06f23fd13ae037871889c301bc8dd42df80de0b7a1fec06f07f90ed603783b489bb01bca7b44d980de1ee226bc06f0e3502c603780b0896301bc38943dd80de47821bec06f23f90db603786ea863301bc8d442ef88761b5409942d78a6a2832039c07318050b2ea3f86e6850b2eac0994269897a017a0cbc197047a1744ad882690d82135c0cb90d10c92061c14281d10c921a9c3cf42858d82061c1e9839c84d31b040c383d30ba2065cad88269050a0e7411e84d71d1e0b5c165901a85af065c360823d2b623a3c0c383d30ba209a4142839d09ae1a9c80382cb87762a7c1718b5e850b065c52b95b1047a09a42e88ab5015e092c3538ff084d3174426b819716ce2c5411a823d15620b8c74742498c165762117c2d729ad087e5cd834b246108363538376832f087c3608197030e0f4c33c84c307621744287839d078506fe5cd85370d4e15ca0cbc20d032e2a0444f823120ae06fa106c20d263623448d5899e841b1b040c383d30ba20e74ae6821f0d2619e412480bb0a6208341d886a7078623941b68a1304d208bc9b6823e84d3125411f422f87a609a448d822e84d3236487a849a84931b040c383d30ba20e7410f892104921a9c10642498c2214fc9b295cd07a619e402f9117076208fc1e1891b185a125491982ad123e00ca04ac3d3012a41e429b8222812b0f4c04a8b95044719144f740958d2619e498684c32962088c45284570ca219148b489ef125600342ad8249054a02548e08bb9006509267068ddf045f48cc0aa421f8d8218440c383d30cf219144f7910b172908361be86c1030e0f4c1d385d1073a2f545e3952317cd06fe165940917cd061e5f681870256175c5f5419785de535a0c6cf2d2a5d061e0c3818984862f920c3c1871706030c34d860d0ba608f418e821f09660624ad884e91a5a2b9a0c4cc67015e2aba0c3c89f0185060e0c18287051235920c1cd29050a34aa071ced50bf20a1c7fc40d58ce22542053c17501474dd4051836b0b2e029629c853b1199028e33783290d2602740ff81ed0d2e4dd44a386dd02a2198c27183b1047a00846018a4906161c34545409d8d2e1114000869304a208f4010818d180501de63b824b156d01d66018adb15fe1464039c0af155101c62168d62804b4dd4012406f80e2212c350806e80e301d404e80710c1e539404e807100de183c3fa8949129e15543bd895480e3251403a807700e61fd49bc873d013a01c44a78d1100ce225a03ac95b0ee201c403a8c1b11e102764b0895b00de3f2c9ed406f89d601bc06a8969013a029c05180a511ee174445b895d168608c4125868f0af21e2c3c288170ec220843c88fbd1ba609a42db83190d620f5c38a84a50ab101be2a0807100ea038c0c181d503b6235403787410eea306c46d406f8a8201cc038806f1a222322037c96909861504037807300e2143c2b78517030e233c11785012ac1061e9f880a9022612c4477418381c615044b4807300e206249c481870306235428085070226233c9f888c883131cfc8a980e32a9a236a071c07100ea0b8c10640d580de225c06a8969032e06241ee80e3037e2664488938903b61cfc3a191530f520c241ac8113066212f47d893e52b9a44746a541bf81c6062403b81bf1226243487887f722a622ec5a18914837f0354280818912d201cc03b81bf1316118c26d87f722a623545a189aa837f140403980772712076c39d874322c21ea49d284d8832f065c0c483dd01c606fc4bb8bc9121215dc3f99388837f01cc03884e0832f062414983dd00de01cc03b88a3113a1abc9bc87f70ff6454c2978842831325a459089690cf238d49fd807300ee062439f873b22a645840cb83dd00de228cabb897683130f74037807300e206244518d1112ed0626037807300ee062444e888b26f21fdc8a98b43114d062603980770312065e9bc84db08c625ca0c4c7f722a606244648b4312f5062603980711a2103561ee806f00e601dc03880d5134e22cc0c48249130906262a680d5137201bc45983dd134e1404039807700e2265c23184db0cae1ff40ea87450312044c11740d58a9a2554282819701aa13743fe874500e601c468881be89bb01cc03b84dd129106fe4b48679037e143c4a2419781aa0f7403b8075032e20ac3fd85570a0a14047d7895a8aaf01cc03b899d09ba) (ReplayFast.packedGroup 6 0x35d465c8d51013210641598263063101ae00286b90ca6184c33c867b01b201ac04085c504ba04ec15380df149207e409f8443094e35d41328cb881bf35042538d3480d719e454580df0cf2176433d81f9000a1ae4329861300d62a0c3b98a8c80d7001435c8653098201aa06fc0050d72194c30986790cf61894316862f0ba618c402a80df11ba2b0c54a8ac50ee653ec55b89bd13c1037e33c867b19262a6c4758ac913da0a4c28389bd13cd036600286b90ca619e433d80d90c4a18b42e985c500aa02045518aa9151e2a9c555839f1b31036653f80050cf2176402c86b90ca6020412e813b054e03641fa81e1195234ec6a08d2b1a5234d469990890376106463991dd19e103660028c748133001484480e51961021e0d88482810302040438ca904c6349a043c265117d02060028cb11a5609846a24063800a060c6698ccd05063342023c0ef126500fe65b8cb91952018c6564023807e32dc0238ca880430c5c89a40058c8e001433c85d9000a198c35c8023010204d401040818ca2172c040800500aa19ec65f8cb907aa3d92040c0050102449c33c85d90046336c010c021000a015433c867b15c62bc45758aef05ba2b92040c00500aa19ec3288081074e559a040c651000a015433d83d919350086140823d004100fe01d80391a65008614080210ca200fc00286790c8e17643328663193e32a452480810b9e0b1c4b3921c81030a0433d80051ef632dc19d85c8807f001402a867b007e337c1ed92fc807f001433c86470bb219ec01f8d3b0102172c7bd8d571b3e09842e44081800a015433d8ca4807f03a400280550cca198c33c867b07b20f6c01f95670b9e36b4049804d058e131c0fb83ad243a00bc12a403f81d2001433c867b0d723dec6d191e50132131c00d92f32b650086328802101020a0404380df007e3622043c28100420b1435d86790cf6362ca2c85750526327469f828f240e292201fc0d9000a19e432382810042020433d84c70a92037c07e8d2d1b2200fc20d84490fa61c1c2a9808681bf001433c867b058a1aeca2c814f034e0e9c2598a490e5a34ca010c0050cf60e9c01080050cca19e433d86b90e5a040425980df224e180400286790cf61cb4140847703f2199c350884b16661fb4903864115a90406002805507ae32bc1438ca881bf34d41438d6a804334cc1438d68800b001422285d304b5001619f80df07de008c11e864707a6008465980011b0a364469682610009008619f80df004608f41af8149004208f433c8a491a4e34c41878cf681bf008c32886470cc6040436c80de888b0bdc19f44358cf20cf21dac6691d86363a19ec33d09d2298a1b2c7bf09ad03f633c823d01f90cfe01188c10cf20c7433d823d1a5a292468a81f9166a04fc19b8d8081db03b410340df847a36fc6c58d3f1ab633046e480df08360d7c130813f00720b04282833f1b2904de28d843482570cdc3c987a510da451409b83571de21b2416080e10a5214c202ac0550ba204aa170c82d0d6e21b41fe405597122e1c1b282e114de01542f68700874b07d4aa543038b52121a170c65502560b8418183b5293e086496842e1874a0b8459b43a594de11141da85a9166e04ac02f82fb19d609741d2444594de2e045c3805504621532170ca6f170e0154113824b283a2c3405183c10f3a153408682e105d2186407d8596886b117c43e43b586ca2e1c02a8a6f0cba1c021bdc2310d0e028c125833706f61e74a0e854d0e3a186c30c80ff07690dee19b86870af2512c586886d10de21d411b822b0f0e20f43ca881f0f5616cc18480fb1d9e0d641bd84a5035a01ba1f3c6b70f1e20b443687930d0e15e488086c906120cdc7678ef124561acc07d861b0c32128c1da436589f60c0c968812a86072e1c32a8365166e04ac3068b8b0606185427f430386062b5c11a8b0c86cb04ac2e8812b0d7a4fac11e8a6f063611143268b60860704ac35e93ea82572e34095830300aa1a8442585ed10590c0e5c68365170d087689389f70b1624e2095cb8702562e34306824306060874ac68ad686cb46445374361914a1994011875300ce1772116c22d0b1610d2181cb8709d22b9c31b42cb86063a520fcc0a703f213a4165818d0c4e1b5c28b939506620a4c342869d10a6202c5f7854f087e343c16d8399169d07ee033889e83f307e40c6930d0a2202a41658627272a183436b8c910a6e0c8c50681fb08fe37fa11cc5850b0608e41b641f9896608f4054818d05964e54986931b0c4e1b5c29b828d082202e4495418d83f206321a5c4c107f10b2e05380c283f307a405380c30c6e144432d41e9831a029c0f4867d0d3a212c3c384e9060e089c60887f51792030c33584b30c4e18342fd83fb21e2223460b41e98526063427481e90cfa1a74425878717ca2234a7184b283d3117c05380c30cfa1a7442587e10fea12045f7860d08be046c33586270bf60fec26d84d521e2145c79c92c3252d06f604e91b8833315e42c08c8e831b06343498bfc831b1a4c54586930d2e300c051818d08ba2f420c6c69317bd028e2ac86b106e902761a38f2d26ea07fc504834701460d1c9ba81ff03ea080c796809d033219bc6da913b181e05d4067802b1a46063413f4199868e4dd486a86d9099e0662071ced501c63a2476e409d837a0d1c04e9394837b0d841b293951a1e))) (q (ReplayFast.packedGroup 6 0x19ec94d81f902a203f2043c03f010a015c038803500c600e4040802307a6001484480690e061f6c03682810042073435c865300220b4422980871a1e29d2043c27f052a026a042c05700e200840e68663010900e602b8071006a00840e6866300720216216845508a219144cd86d9269100e6911806b00ae008400286b90ca60fe421d801101e617340108057000a1ae4329843b00c6174c33c84d3013a140a01ac67b207a018c040839700e209b402b85d30042001433d86b907e6194c309843b006a021c0fc84d2806b001435c805707e6194c309803f00c6020403583d30042145c01a8d751aa234d4159803911220a040424035800a015c1f98d0f0bb600840e680710d72194c008803f211202c4031808100ae0f4c01080d1006a0de406b4035806a00e466640d7883a01a437c87ad230e132420140d180c6020402b83d3000a35dc6aa8d3919ba0acc01c8289112102c6002805707e6343c01081cd00e21ae4329801107ea1aec02689f50aea29d201fc0710042073403d806b00ae0f4c33286b9197232f420e8379007e176c2fd82bf01a2115467c8cbe807f018c13680570ba60084002867b0d7200fc1cb83f30ca6184c21d84d303f2021c81e8080810f19e456489bb158500fe02b867900d6018c2e983d3004219ec65b8087010200fc662843b09a607e4545408780ae01ac65c80051962488c11e8c9f0502035c9a78d93197e0fdc66040718042015c33285d30cd21ae43008071007a0c9a038c021039a01ec02b806b00c6174c1e980050cf219ec35c865307e6115403882d9010e07e41a48c9526d20c7401d80fd1ae2000414084cc810f015c00286b90ca611449a4802080c719ec02b808708a21154010842d000a198c33c86b9016207e4619811504ba006410982a7247e018c57840b1810e015c2288021085a19a42a2408780ae1ae42e9876a810b19e433d8a4903f20212035c06b00ae0fbc660406b80ae0fb40354085888604fa036c05707a600140368d73099a3532036c0052112015c1e980df099a35544428d5680d7015c00283e907de174c84486b90ca60f4c06c813b12160c5c011808100d21c0c3ed805707a636fc4428db680af01ac66080210cf619e40428cb900aa4b4c65b83d500ae32fa035c02100d601b404292f51b45021601080050d720e042af858e80db01ac01080050cf219ec042806d00ae35ea036c06b00da021600286b90b1d01b633d867900aa2d4c0fc802100d6021c21b86bb0cce449c2af808480d7015401085170cf219ec1d3827b00d60f6c1eb8b531b56157c14981f1131901ae02a867b074e09ec010867901ca015e2af84c6804319ec036810700aa008402b83a704f5015e02b8021020e01b403580878cf60e9c6d19249184a356a02bc021000a35ea010c1070cf60e9c0358101020e0544074806d022204d40108055000a345c1eb8d1d0cf219ec2ec85c90b96344a010c64500aa0f5c33c867b16a6021c0d880db089e115c2a48057004236cc15b8427029e06142a08cef1a6a05dc0bf92bf19b1008633c80550cf62d4c01d8021084e107c6de8291184a3582010c1b10922008415b82b11ac205046b740218362152402b854102ee008425940878362036c2a48057000a19e46ba86451afe109c0a480b10e9e021c2ec83990b520b0a0a4c0051afe3f1415e8d451aca05062e5825c826b041c1c041118cf219ec2638111026a109c20f8da910ba367209ac1511a36044422781350c8a36a209ac1b1000a35cc06e82b7030a0084699411182a2346c0d880051ae6015c6cd8645084636a40508729029233fc253814f1f1233b2074c107020201b403580e91a0e05246e240e99b8a00146be86790222098c2ec8d5f0b9603a46d8411182a234940d680051afa19146e682b701ba01549698da700760f5c2828db10842449c6dd410780d60fdc331810700d611441e9806d00ae001408886450dae37146bd8dad1b92109c06e82b7026a341425381bb06ca4c1a09ac6bb0cce50542798434822301ac1f98da2820f0fb4035410180d604041fb8d8a820300146b8806d00d619ec02a83a71b060f5c6c29249184a0002074c67b00aa0f5c1d38da680db33046618101194606ec035806d07a60fac1f88cb9196e129c21193070f761cac7c49347194101b665186790cf6131c0748cb9094e01b2074c67b0cf20e9c65b872d00aa10fc1d986a126260f82036ccb9084601740028cb10cf219ec228856b074e329c65b81b106e6191466280a123ba208c1e3406b80d600140748107211204446818d0507de0fd4680806d19fd044608380e907a604441fa8149028e360c6c78d891a3246c47c64111800a041c84480e907a636fc6c58dc5083205140a08d2119e6112c91d8e68820f01ac651810182223302074c06b000a1ae432986bb0cf219ec61480e91946330442684c681d3015435d86790cf6041c2638571028e340c1ec8d0081cb366c6cf83d9196d037e0028d7919620a846bb40998b861762035c0050d72194c035823d01323ddc30980050cd219ec0fc80df18223144a7d883914560cc49ce8dd70185037e309867b03f2037c41c8be081bf19ec0fc82431625026600286b90ca601ac18b80d9047a0a0494480991b82330c6be8db11abe0acc1ec841704c617ca04cc0590376129c04c40d988724b7204cc0051b56) (q (ReplayFast.packedGroup 6 0x74c05c84c31c1a04f418b83690152036488f8651234a1b0489281f10bae01541c98065009e0552032cdd100aa166c25a82c11c1a0a042a48241041208540bf817502f6098c176877f0dfa1d5c03287f1012e155a0bdcdd1058237dc6f781f9047e0df4298880124b205ea11fc421084a39d20fcce131c360b9470c41f187e6474a084c64501b3042405c831706d203644f741098172130c082823b07a630b2082c23f07f2015205cc0b90d26130c88b8651037e17442eb930d124246bc530823f00a902e6349860301720a9410c8105020e130c3db4107815214dc16b410588ae38f405cc4c3222e017c12186bd054e180c12a81bf017209c429a81c28173130c02f91170c06090c12a81bf0a2202a405c80e7020e04148cf813d02120ca2082c6030486144428784c30ba2017c88b825501ce02340828154820f0a342b941058ae6445c0df86930dc22e84082874703f2015408381f084e3033c49595d284ab1444349856901d60edc2ad86db13de4ab40194253897e015400d92f30419090e261817f0c0602a43498b190a6e14d4267891f019e03ac2ba423b8bae015210cc6bd0559070e0e189ee82c7058c2ba421388de163409d404193de14d41ce84010b964b541b1804083f3017c1fc9293027a07de67d8032800b001427241b3800a06ca0f8c005160107b60028ba6836b001431d41a7800a0e420cbc0052265064e002948c83130014a954187800a25d20c1c00510a105fe00288a4829f00145034149800a45ea0a0c0052695042e002810a8277001478e4139800a269209ac005243104ce0028b6e822b00143634111800a2b9a083c0052671040600283b881fb001499f40e9800a0a8a072c00525ad037e00291da81b7001488740d7800a1afa068c0050ced00960ff81ed0f5e0092061d53b003d02c611d836c80af015c05880c3027218da058c057169e1a84424885521ee1e440fc8bff1e6a47b4021868511ea1eac35592fb12be0cdc4348e7d07fa16248a28427056e06c42d6824d01c20f7427589ac814f109c298408781c20c62035c4b71a9d015e4b38637048601ac0439201109243dc121805717dd021e00288a50c6d01ae0538bfe80af001417d861110ae54ac00fc01f010e2d2a00fc06b003e09c402b409b86ee015202bc0b1052601ac04d805517c62f1c5f28197073e2fb45ea899300ad02c60359193003d026e2eb806a810f2f94035819717da021c355894b06f62a02043c05700d500d63558034810b4e1433a84bd0a2607dc7a68c7b18e10206010954c80e30cdc3c4406b800a007c0388bed17d607e4289806b22f6030a038c00500d601c400f8beb01862d9419b860d15ce31748428c3a80e300145f5806b0186183400f8ae709d101ae0c48bea80d3001410c83b0807f001444d4021866e1e143c390f70f4a43a4778401f804218dc0358c6b155e130c2e88c670496007c5f681870d262ad498683d3079e3c9c61d401f804218dc0358c6b09861744633868f155e092c518801f007e01a419b810d0a1e1c740c086f680d7007c01f863700d62acc0cb85d117da20545588bbd07cd01ae01f863700d601c41ba8c0280e301ac1188b4322a618dc01f806d1ada1f745f687b521d901b631b8caa80d7007c01f81970ba22fb4355806b14662d04170406b86ea00fe31b8beb000a008400f86050d7e143c358803f15021744034894b06f62f9a034ca31182e319c08d80638496043202bc5d117cd00fe5f6819717c900e61cf8054804700141d8402197ca00840cb8bed0d56007c01c87850f1e1e1c87b87910f4a00fc35b82d51de245142bb824b0046174462f403f80721e1c3d287850f2243dc010819717da1aac00f86070c160cdc3458ef10d923b3c8a2835906ae23d421381bb05820384008831906f6187201cc021032e2fb400f8b4313ba2ab4609887a806b0f9c1704023832e2d8c5f6401f803e2d2a010c63717d5007e31b8beb00be130c00f8021004630ec2578a30804709a460b402184d20c6c01085d118320c0c5484021803e065c5f682690526175c02a839f173e289c4c985d11465007e1348293145e2f2400f8c3880231e8440084d709ba016c189400981c206c418c40058cd20044194802100ae00242288ce508aa10b400880050d76199433186790cf61ae433381d302661824495853f062207e427b93ed005e0c7446180fc8013004401080050d761ae43338653001213dc01140098042001435c8653087601fc01a80390c6a1b5429d80cf0012247c002801100c601ac33c81ff26d20c746c48d711b0234340008d8519aa0ad40da8263082e1d92004c00500ae00e435c865300421b5403f843b006a14ec31a80cf00c601ac334867901e60dac21e83f926d20c746c18d711b02002468c803b06aa0bc201cc07f000a1ae43298057004200e4177845311f500e601c8021000a1ae4329843b0a2e19e494c8c9906d60c741da403980ae114c01080350a66001435c865300ae01ac03f80110cce0afc139834a806b008400286b90ca6008e21d80570d76008c29e929d1035008e01080050d72194c00886690daa0ca2008c021002213b421981cd00ae001435c82530326114468791e8802300840e6806300d6015c1e980050d7201c401f80350072020401180850ca642241fc801100d21c0c3ed806d0502021c07980210876) (ReplayFast.packedGroup 6 0x2482007c331000618440e2800f166a008c06980db184205342ae818d0dad034e01184fb05b6075400180ed01e207ec15181f7208209ea04fd30d1842063204cd10904f5012e0258231040101a630881930222283c7068466809707dc883403d8096145c23a833c801f000c18e803d001e07140018611294a01a45bd82071616039c0bd82a91bea089c136808983d6184417580d30ca501a600781c503e60094198890304fe0a1c1398adf047d012e30885d305aa313c51f8254807b0714001800f01de081c308803d059e0724476809f031e4cc201ec1c5001e03bc001820706a20096a528611069a23940f48716801f18440b080228007000c17d8611001e48c40b080d6801f003c01282c7000605fc308819305f600f40348ceb0552012c1208e0d042d01a617d86110ca6184c00782eb04da26ec63c81ea807b000ca4f844f08ae1eba001c003001e0bec6eb8025058e02e400f805505d6527c2ec803d045a07aa01ed2f710321f9caee82868007003c01282fb0c220e9c00184c70079000e00785d905e6009400782c705d601a40f592f710321f14322843f074e015417d80032462094427781ff001a054496c890f01120f8c2ef82548007191400785d9004a184406b851505f6000c59d8c8122ce243c19184f90cda11cc06a4003804a003c16383a705f6184407580ef0552338c292832326d6000c131403d8ca602640824025984206a400782fb0c22009401e86530bb218b42e180231bc60d1402a833d081e123c0cd403d804a0cc40d4801f05f6184421f817500460d14139812301d603bc67185251c1a4dac172813d007a0552091c2fb001e18440d488e5004a01a40ba802304e607ac2068343068a10fc198801f293e116496c8b3b085e176413b82e5007a066c091866d0ce217aa0cdc495123604f42b081588247048c1ca821282eb06a40078b9529ae176201ec2f9068100965db8251246223940d4800f00aa527c17d809d09de09dc48785d903fe0094a4181510c5e3b1c64092d9067a00f418b8e0d03e205d41de8122807b338c9b6859b16220c3c5e0400f801e01a40f5400f801e0bec763844d08aa527c3d7803d1bae13ba01ec455089a527c3d782751bf9003e17d828d0bb6174c007952f1845003e2ed85d303360a34168803d26aa0bec19882eb0c26184416a93b3103a1684438949f173a18cc34785b505b2003c05c801f188a08fa007c2eb05f6184459d826d001e1b4a146c2eb0c2618442e982d505f64ecc40e81f5040607fc59d826d0d1e1b4c2da82d9001f0a3400742d1a46207fc12892310c220bec2ed85d30336184c17582d1087207d459d826d02a22042168d231293e0bec30883110aa204d406b82d11ccd0c4659d809d09a5066ea4f82fb0c22113422a8b9d2462066c41782750b32134a0cdc0d70926066c4b88e66851f28fc100428d85d615ec2a4828d0d5a0c4400f81a9051e09fc57a828686231524147828d0d5a571c13f430386a607ac175860712060696148823f05ba09cc0d2827e85df08c412a400f801e411a175c00f17f90666007819880e7003c0394075801e01d2172c00f09090b8600784a885bb003c29642d9801e2bfa16bc00f13e1040e007810281ef003c07b42d5801e300a169c00f14910b1e007872c8587003c60e42c1801e30aa15ec00f1a910aee0078c60856b003c22342af801e17a2152c00f2ae50a8e00790ec8543003c51d4297801e37e2148c00f28910a3e00793bc851b003ca7f4289801e25aa143c00f17a10a0e0078af084ff003c5ef427b801e2d52139c00f17e909c6007896484c7003c50e4255801e2b32121c00f16f908fe0078c0a8447003c62d4215801e3222107c00f186d08260078a4a8403003c54541f9801e29b20fbc00f189907ae0078c0682d705ac00f41c388da007a053c0e1056e029a034d49f00d106fe515811b1821015e57d811b11a5003e02b800f192613a41b08636836713c400f400f8aaa08f40d9800f09d106ce0a481ea82f7071449184aa82c70aa4191819e82133f9c8724107897e017a074c6af08c6479c346915881b30d1c04e9230817318440c440978c1a04441ef4079891a1da2032d09b212a13447d3404189861a4c02f9117008201940168387071201e404b80b90a22143c2ad8cfb036600ca05cc06500521a4c3404097812e01e6032802900f21a4c0e1855d0d0101e6032802d222e017c02081bf027a148449481f680cb01042eb80d902c602e406c81c300ca01042909117037e188c32380790d2608043e38093020e3b2445c894681b3191405cc5d700820e9c02085d1156a0154aa4806500be2da44f7853710f245a419880b900f202a400f86af02aa07542b193330f3e1f1c68a8d53177a48aa05cc04105d60e0c1b489ee8083175c02080b90c8a45a205cc0b90d26174453040b98172088c02040b98082194403c80b90d26156c10780550082194403c80b901b2019416987c714a103661c98079222e017c34980d901d6095458c810701d22e64141901481d303a41eb8b990506406a074ce290506390206cc39301b238a41448dd881b30a5c1eb8d5d203502e601391c9055d025e2b182228083445c0df81c30a42041429a8369185200a40169169008204f41a68dae80f308f4032c0b90986017c88b80d900ca01e412a80e880cb0aec08489ef22d2)))) (q (q (ReplayFast.packedGroup 6 0x2ddc2188a6a80cf08f42eb8055008e00f4012830b06e20a544818d150c4e0e9c1ce807316a1011e03e807500ce011c01e8b4f17f21b94575407d80fa01d40338047007a176404780890aca2d42047c56515d9022603a803d0462009459982e30eba1e944038267049646ac5f88a190f62300203ec04700ce00f401285d7057608f416a829105d60b4c18e85791a5e4dea03cc249050501d603a8047150a15e41248a5080eb00f4543407393861a9c25a859b0b62406a033c047004a365c1a390db037a0274a9786470c9a035c36c86dd09c619bc0e68db91049011e02380251159011e308803d004a011c33781e90d26003c16a80030332008c194832729ca13ec0af825d003e01cc18e800100ea03a2023c94d0316008c012807d0a2a220c06c804700ce1b6436d86450c8e14ec27180cf065203cc182808d027a04bc019815280cf008c012807d0a2a220c0c58611007a0d3c00789210bae01541ce83a700f2220c0c5834f1242253406780230c2200f432280eb0dae521c15684df063e0c5c0da40478046009403e8515110600f44a6818b0c2210ac4178067001e05ec02385d7062e0ebc1ce8055041a0f0a033c6110046009403e85151106062c215882f04da036401e86d90db619147a282ad044e0c5c1d7808907a2019c11d407d8c220094a72807d011e087c2f2408f804a1844a72807d0bae09ac02a803d073a008c047864705fa1b641a7820700d2246c0ef8495027a027a047c0250c22539403e85d704d6015401e839d0046194c04780b72b9a019c04880a5063e230a052c48901be1654505408f804a1844a7285d704d6194c319802300aa00f41ce894d0316023c06781c71762019c0ef8495013f00cc354407d8c22539401184fb007a009400785d90db21b6c323807d226e09b459d40999f9e1a9c7f140918bae3c52047c6d70db60d3c4a3407d8c2600f42eb82d503d606640fb8cc880f3019c3294069841a0412033c20d1a6d00f63cc8347007a17440078798807b174c92785d105a608f401e879929ae18b4033800d00aa1a5c1008b610b7e172c09d89c3070e01e4085815280cf01542e881d10402172c5b0403d8ba608bca6b803d00ce029429c89210ba21ed415d8799066200940f586ad030601a2033c64d003e535c02a85d105d6019c77281eb03ee023c97b88190fce577400f86af0f320cc434b822f004a01f4143408f803e1abc3cc83310d2e08bc01282c700fb240c2f2806880cf00f42e88025052e1e6400f86af05b60cc41178921119a0aec04c403d8ba20a22012c0a9003e010413f8463007a0a0c175802503d615ec35785a4809700fc175403d80820bac01281eb0af602a400f86af02fe098c13f8c21036e0a1a012c8770c1a1dec0c68c5701520104161801f0d5e0bac15d827f050608d4321869103ae476416a400f8662000c025800f004a07ac35682eb0c0e008c47284fb00790096025800f115a000c2f38285004a240c95f8936804b012c00788ad00062eac012861103920b345ee867306424be41df8df2801f00940258003001e26fc16a82eb115a019c358827b04e208fc1bd820080cf003c175804b0662000c03386ab05de0242033c04b000600940338611054e0b6c14983310131003e00780030c22009403382a705ea012c03e8bdd050a19d4190811909f101f600781eb05d615ec35681f700960b0c14982e52201003e308802500ce0a9c155826f0096003c0018023069e07a418e89211106145404f819d027a054a033c0250096003c198800300ce0d3c0f488ad03d607dc356808f0006184404f8c69027a07b4120831d009e054a033c02500960cc403e8003137e0b54175857904e608fc143868701a6019c09b801e81a709ec16e85e104c5024635582c104861e2403380f680fb000c198804b054a07dc04780250c2231a4048832100f90246001833100960a940fb808f004a003c19687d901222eca04fc30502d1023e149803c80fb007c0fb82a500960a4c012832d02be0cf4157885a804b003c012829d064601f413c81a300060cc40f584fb03ee0b6c356809880fb09e40fb81eb0d5a012c198800300d1009613c81eb0d5a012c198800303ee0094034c2910079009603e801f004a0c8c007850d00d2068a03ec2790096132414b82eb051e07aa034c279063e09dc19182cf00fa012c001833501e2143458b808f0122240c5d684bb029e0e9c0e98989086610dc1ca403d84f60b74915402584ee003c3088069004a0a7c120804f02c50096034827904ee0c8c0258611055a023c012890305261844156809105d600f40f54025869e0092034c5d304ba09e417582cf00fa09b4025833100060a4404f834f13aa02241138068813f07ac30386ad0e020b82034c1eb05d6181c3568331063a040c0008b6105b247c40fc404b8c2204440c982eb00da007c0348279009501a6034809f0c22008c15382451c1a2eba04fc0690c22064c1758c210222032c1a7869f04da09e418f809f08a20b1c0f5806d0735027e0f582eb0ca6184c1e489bb0ba60b1a034c6110326007c6108111001e000c03480cb039e072c0e9831d013e034c06a8065252633ec0a940d5a6aa0b1a069c611032604448f48409062e119a04fc10102b501a604f8611022233d43088193003e044403682eb000601a4025c6af0095027e1a7809f0316) (q (ReplayFast.packedGroup 6 0x314c4db8be9187e27aa029c0030a26017c04286af0a1e13ec0479106809b174400140178006174401286bd0096005c9b68cd70acd005e001801500961af45ad80850a1e0094594849509f60e5c02f82ad0d4a175c32883ab070a037c18f83250e4202940488017146d012e24b849b2a1a0054026804a80a327845338ab729962b12026c3b70d7a1944186404b80064fe4a86804b0bae000c35486950099012e001804b09361a9409c404b80060124a8693f900961a54352804d8006017c08280b5079d012e02481050096065c0d3404b8006012424d84970d5204146149127002a543435e8b5b010a1abc08993f90972017c33985fb02960c7c19291691652194c88c804b014a45b400b835a80971abc0258003020a30a48b48b29009a146c59f404d965257c459f40498bae000a00ac0030bae000c44a801b002a126c02485d10799005644a804d00a6086432880030ba2005200bc109204213447ce40158006014c44a804d0432005400b801b09f6143c2898085092a0b6c02886a90d7a0aac162839700be467470780250c8e2ca403d8033161605ec054807f018a034c28d809c81ab21ec5a440d380062ca402f80d3169240fca0e40d38006017c73c852703c6150c23e817d1eb103160628c8318922af420a8c7c818b2ca4af8809d9eb23ed40be8f0880ff000c02f8b29013a01fc50f409d9692274c4fd841513f901fe50883371cf101ee00180251652017c09881450eaa04f4a0a80cb0e420314052809114861e744fd405180061a940ac404980a2013c02481050ca20862033c48920f20412009c07b00fd000e0098003004a019c04e40c19cb2426406890a2813b034c17540978386039a007c0c92301000e0128003001d025603280c718dd02360748c6f019e022e8528fa909a2427a035cbdb0a4e2ce2030c0e51e75003e030806b05d6003c0f5860701d60692035c07d00450186175800f03d6181c15280eb00ce01ac030860722d901ae175800f03d615ec3038c2101da0c0c5a4406180ce0ad401a806a801f003c075827900c24e8c1958629012a0234045809c811b4e8c3149375057e24840468df4812b18a413c92b3059a0bf40a080952382006c062408d84f20c9c182832b00c202dc0468987012e24f2035c06b041d02fe345871c817b4234068908e8167552424b40a98382261a052c025209a029451b851d13f5029611889d681230e6c0878a1a811f345458e813f01f21672025c35b22d900c684b8e5701a24282009c04b011e0bac04880eb052a0094481860d05ca00c415780d70d5e182c00983fb19b652d416a408f811e0a4a03fc07f0149023e075829501aa055c047409f8ade31ec054409181d60a0a047c091038604b42898091011e0b2c092927880630244018401d92ae0072018c025011200c403f80b3017a02fc060801f02222622018c11101120094075829501de00c404f801f014a10ec5ab40ef8e460cb4195867321f500c604480eb052a023c16581e70afe250c49e8031065a05ac53a8e06811f023c04b80a481db035435695c681d700940bf82eb01da07ac2bd80eb011202440fb800f0652239433a8293014a0fec96040ed81d6024407740eb81d603b4077c279001e0caa076c0d5047e0bac0fb8003006a09ea075c15f047e09cc28d80eb03ee240c07a828681d7146c00782c900c24e8c16a83fb0c261a3c92a8f0e81d303a4854401f8122022400f40698af201a41c540e59bc2034479e406b8236082201fc0e5020e01ac143811b007e0394083826281cb01ac01f817300060bac16982d70c160b1c82b85a681170c5c062403f8a220394288814902fe044c8da81fd034203ac01f836f23ea525403580ed003601345c2808b064655a447d916503d62efc163859305a6404c23d80cf202103b608991b502fe07f428881a101d6479405d81cd004a1b8a01fc2f703fa14440d088f9108a0bfc0bf91b5269a479401f825305d503ae0fe851101ca15c2035c113004a1df414c935f00d60f12074d0af09a23eaa073c0850365036e0e180850931036621480c481af0a8410a85190445035627e827281a70a0c11f86ab20d501561f0805481a30f5c02a40cf87b20152063c3db00a902e61dd8054815313242a3401f89ea007a052c4f7003d027e202801e813b05c400f4097880e007a04ac4e7003d02460b6801e811f11cc00f40898a1a007a042c50b003d01f6284801e80f34174042406b8a1e01aa037c05900dd01d606e818480db064c00f406780ce01b415e829109f612dc84e811306121e1487b8075004209ea03ac4b704061df428b88370662061c1b54073866e1e94095835880d31ad42c34067852201b4054823e808f2f6c52a838b154500f65a48337155500960238025120601cc2eb805500ea019c1a980f1012a011c03980251206175c1d3803d00aa0e74034407580e61a4c4a68047007a2ad40338353004a08f414a860d0c4e4c6c04b8c570942089419c812101a210442c8832300ea343c90e915f018e049c0cf407580e61a4c2eb802504d501ce02380251206063403986110172003c0fd82eb05461b640f581f70c26191c2d0837e80e700f416a82eb0af201e2033c06704f6011c012800306e1019e023802500ce2e940338611008e062400f88e50bae015401e8025168e2d3c33f889f169a117caee8c590fca) (ReplayFast.packedGroup 6 0x2894355837a80c7018cacb8091015d018e03180ab18a1018e02a806317b502f6149807d004a024400340b9816a01340408293022602f400080c100fa019608d89db1232278c4f08691017200e40328c8a81830004012824b17b605740d5851f078203d205ec08104b6048c0a940b581660112057d5951885020601f804480f702f47274045809201ec05a80450ca2013460a80c7010202e411e80c11e2a09643e38a86810302bc02a80b5008a19440268c15089e115c11e80c11c2e06bc0678a5501022a8a063c045009a30548514045809a00c40248044816b012402680450062305406086510c22191403d8dff089e06bc01140af815e034c08080c6815f02bc08080d2815f044405780b5151a3234069807b0cde46ac64b907505c604ac59740af82222a340578111151a37ec10240cf80aa04445b0825d120e0cbc0719091066e2c3a03dc04d00f5031e0248651008a00c203dc049008a00c460a80c10c9604443748b2d074e41e400a885901ce0842022c0c700f6011485140c7a132031c72c407b819e3962013d0c11cca033c85d4019805e009c00c807a81eb03bc08d80f4805700ac01380190d9e09f42fe4003825e033c0014051803a288a003c00700a1023e003808e8133001c5a740038132000a01ec007007904be199800281f3001c07c407980f2000a096c3e5000504ae00382208067001c01940ad815a000a094c0071669049e0038978824b001c5d54123800e2dea090ce8f000504660038d148223445c001410f800e457a085c0071ff5042600393f6820f001c3aa41058d4a000a081c6a30005040634a800281ef001c5b840f5800e27f2079c00714cd03c600388bc81df001c5a340ed800e245a075c00713e503a60038b5081cf001c1a840e5800e29aa06fc0070601035e0038a6881ab1a9c00140d38d52000a068c00715a103160038a4c8177001c5ba40b5800e2de2059c4c500050296628851b1885027602083a681170074510407d803a276203dc247093901b6003828480ab001c5a4403b802a070c05980da8063000c2eb803b0062428201dc007000642b4893806d0002015425e807d0176104c21b8439215e395c4c79097007601ec24890730dda193423585ff179e43e45fd407ba15a06ec0d8807a8063000c02a90ad097a0ecc9f4803080fb000c02a90ad097a4fa418b9135013501ee7b981471fa101b600180550ba20e8c37940658a3e017e0128a8c80ab402402a8003215a12f419d808a80ab402402f90731cae099402a405f8006174417a8003215a12f402a83ff0002095c01783a900cd015600190ad097a022a020c4bd000500fe2618002806f00548ce816e803b2f1400e8037000e2f244718b46806f00940038b47003a2f240ed8a9d08822c0c3088bcb168608c43c3878923561e941988c3506ba4e7413c82db048900760018041003a2a740018041003a2f142e88bcb18620dd4051860508c601b200ecbc5003a2a540038003168e0f04293807d0a2e0cdc34484c30ada00842b7843f060e0754853871d0f4e092c13087950f86309c76785d5094e015200ecbc514fa001c0018b4707822d0c293807d09860082003c0030636001c53f8003000e01940b98293009a009401b801d152e2a74355803e803b000c01b800700ca05cc14985d7003a029400180370d22001c2eb804d004a00743ef87e90fd61e3cabb89e913c6147c05c9466806f000c003806502e60a4c05a8036807f2a5403d838b14a500deaca8bc8800f000c00385d7009a0074032803701a200fc02f8397233a45048038cfb1e4a031405c8a3d0b5e309a02fc003006e01342eb805700bd00fe001817300ca2c740f08afb007e565a02bc09d200900fe0328056806f000c026806502e60a4c2eb8025003a08f470693e9062e377c0bc8061018a00fc03d8a72800f000c2eb804d003a01941a98231000e034c11e8e0d27d20bec6ef8f3b1ca22224837803705e20002069c0030462175c0038065074e4012003c0030bae013402f8039000e02761cb8e21013a031c606900881a301340f24007800605cc0328bc9009a0a4c012823d11120004003807b178902ae01c8128807f00fc03280ab1791031603281be816b00fc00e8065152502968a18fff0072278204ed007200a0344710409180725602045c3a70b92425a042c3cb013500761d2800300ca01241d3802502e641fc0fa836f05fe1934328801d052a0d1410e809a80ff14642938bf680f7552c12881d50662501203bc5270a3628a2032c2690005005e00b806480cf0f3404d405384b60964064802b0279012e125806a802f31bc068808a802b000c2eb800300a60054354866d08f2012a00ac003010a143c0128b290ba21af4374807700a6144c02f86a500ce005402583ab092a011461680df16b6005c18f83251402051403f80c500f6035445a8e7880cf000c2e885130a1e017c33a84890916069c0828067167a024203bc50f00ee0212048d4f102a901de001805f004a174403b809d01222adc6e783c118f90246357809108c62f5a04ec06b19060f0455c40918ab22a0a03bc6af16922dac53284ad16d9014e029800300ee021428780251652144c02f823d00f6023c810407b8a3657c203bc003010a143c0128b290d7a17443748077047a2c746e78ff280a7009400180850a26143c02f80530c16))) (q (ReplayFast.packedGroup 6 0x31b41aa8007022a1f1a003c113000e031403480d6803f560c04b401b847a014c02680251652023c810807f00d60154052801b0a362a8410d8b06803701545468763161d0036009890300a60054011823d009a00dc01280db093e00c4594808f204201fc035801b02aa216405b80930e42003200dc053009a0094091825b021e012c00d86452046000400f401b8f8e00f40134013804a01e4009804f03de4d7c01886750211004e02980150046009411e804d12521bc43288645003600ec04f80c91a96096c0898012803724a43228651009a00bc014801b118e09640898053002a008c012823d00270c24009801f8f8e2a32009c23d0016008408c9022801308c40048b0c80170134005800117f1002e0008a87000203a4004c33700022d0c11883c10f0a01c4a0e84270f2206c415b80e1002246ac30e400581ae296c30582352a9a00d403895eb09f6152c0168ab88003186430d86870d5600042bc800b000a0cdc02c805b04960022002c0010026028c00586150d82184c07280c501e20012009c05300021854309845b003e03bc00a80550932125c2318113072e004ca6885790d82374c2d18119000a0392019c2b9060d00260048ecf00c600fc3d2883d09460182015c0390af211744e286b51fa5007e22e8054801700cc000c6150c26000400580f70c1a0a042d48053047a0464079830704961e2c3b08e4305b600ac12c87c680170cdc00086190c361a1c355800b00b616b4126801f1d9e01748a98833060e0c2411980652a820d5c3d2873d094606ec07f84eb1f12136403787350e4e118423481650e3e047c57c80831a11019600086870c361864005805d22a60c1c119805b0b5a093400f8ecf0d5620cc07f830905ce01944e781bb09461362032c1ad09d6028202ec6870c361864000805b0b5a093400f8ecf066e1aac3d3886f06b20d5c77881b105ce01743ee828b060e1e1437784a301fe136202ec1b10a96017418487850dde128c265850080bb0604298401f866e1aac3c986f50f2a1e1c41e88750f4e0c1c18480fb1de20d641ab823303620b9c14582df09c220b43ff846508d2152c295400b866e2d74355838d228a02fc59887930f2a06c43c387a7060e0d5c173828b105a06042a588d70a61000630a86190c3616a43608613003e092c02e833707822c1408680bf0f261e5408981d503621e1c3d3830706ae089c11482db05d201d4005830b0c220a9c13a8001020e38ba005c2db164e23cc30684b10eb61ccc954802b04b238bc71583230015017636080ed01ee0344002c60d27464e7c13c805d024a19c4339866b0536001202ec75327464e7c13c81290ce6492a00fc0f3003e2a8a01fc35900ba0d5a00fc3370c32186c34386ab11ae00248a28ecf0b5a018c28f852709462adc41e803f00e6478c08980db003d018e4e7805d2a81018630c80550066186c02c824b14fd01760d6808680131bd43ca88750f4e45cc1ac800906ad01662bc83370d0e02fc18a8b3103621e4c3cb87950f0e20843d38b430b6e0d5c02e8086806715e412440018066000202bc1050001014e06a8000809f052c000400b80160994205404b838a039a001c0031fd1011e2bc83370d1608dc11a822b044e234c02395411de22cc43c1887d139e21b412781ad01c21e1c18484eb1c45011e4438579066e1a2c025835706b2011c0d880e10c0e18547f780351996107c2a582b10a61012e34586ab0f4a1e9c41e87951d9e128c4ed40478f822792020c0eb13ae010403895eb060e1e74586941d03b207742a585230f0a016415b84d71ada1e443d094fd160a1872022c9d70462285a020c0712bd61e74586941d0362016405340318082005424c847101b650540548154805b00fc010401780722ffa000c04501660002006c07714590006026800d008a014c0a38143007e010401680310002005c06180c0802f0e9c030400180620134006804500a60004a0a8147028600fc020802d004a2ca400b819f0182012c7a04031808e00c40068045028e050c0614047809a00340228053000200fc020829300fa019405e4031808a009401f8b29001a50540a3814300820134016819f002f005c018809a802f04b41d3801680632744046402d879a0f3c01680cb0279007e08d801c80330224011400d809a01140598063010200940068a8d0d56006400f8d530062240c14985c9105a40144368b1d023228d40234031813a011200fc177050218444728023074e17247288031033a007a018ce5102ee24bc0a981351dcd0066006808100c602140008177008a08f418b82810c22239401180ad0b9202247288f6f00324c2400fc92f1dcd0066728802520de0acc06e82ed0f0200645969079266e0364073807b2126425420e81b8801b02040318045003e08f418b8611004602b4018800d0033026ca838652801b022402280ad28fe00940408b2d20f24cdc06c80e70032250c0278153001a064400b40318112011405682fd00ce4cdc8b38c81002e06440ca8152803f011404e808100c602145b086510062011408186470c9a049c000809b003e042c01183cd0112011497f93ef01fa015c1308c6f064a0e8200fd2ff27de0f2c1c7801f0bf604cc49081670129021612d8259019a2cb40178f150109018e022804101020a4c02680b5017202f4012806301de007404588991446) (q (ReplayFast.packedGroup 4 0x2c001801300121aac00088df001a1a2c32c86c9161a4f4c002811d022e0acc4368019000e117c2be883c8007004c0008011004a003c0268003003e046c0558014803f00044f180091489000e00189c6803b000c613401b80062a5a00bc0031861003e001801d0036003a008c0030116004c00880252aee2e7c3c2801721ee002c36440118022006e0228040802b000c0008051151a278c08d800c8027000402680e88003000400a80988023009452140018002004400a802517fd000600f80150036017c46b80f300020a043648b0d10da1e1cabb830913c2010c08b80190472117c009401f803e017c00a802516561b9405d401f802a2a14000801504964f4c04c401b80062a5400ac003002a03bc00d80110006005453e401b802a000c0128bd2802b01242bc803906ce005400d8001003e015452a8013161a117c00680190236011a00fcb93103a1ef200dc0390af20094546823100650056347845d0056028c355805e802700046738b728023000412593d2801f000c00e8a24801b0cdc184810d0f0a1e1c87b87910f4a1b247788ecf06ae0d640008427056e06ec070852f002232d430e4007841602c2001c04900a6005402b8025009a008c01b823d0026240c006804f0036070c24b801f00da47ec53a800f0006009c06f80f90242) (ReplayFast.packedGroup 1 0x12402680130002000c00e8025002e002400d4003804a000460280130002002c0018abf0cb22c3412f93d28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39489 : (runProg 6 (evenMask 217) (s39489,get4 s39489 0) p39489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h94 h102 h107 h114 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39489 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7518 u44 44),(R u1 Z4 1)⟩,⟨(R u76 Z802 76),Z4989,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1894 u38 38),(R (R Z5743 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2770 u125 125),(R Z6765 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z247,(R Z3939 u107 107),Z7713,Z247⟩,⟨Z1076,(R (R (R Z5140 u38 38) u84 84) u102 102),Z1076,Z1076⟩,⟨(R (R Z2159 u44 44) u58 58),Z5845,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u57 Z3020 57),(R Z6875 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4423,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z5275,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2358 62),Z6206,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3357,Z7024,Z3357,Z3357⟩⟩,⟨⟨Z665,Z4583,Z665,Z665⟩,⟨Z1680,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1680,Z1680⟩,⟨(R u57 Z2518 57),(R Z6534 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z7269,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R Z7561 u44 44),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5015 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z5768 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2850 u56 56),(R (R Z6796 u28 28) u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4087 u107 107),(R Z7749 u28 28),(R u7 Z306 7)⟩,⟨Z1114,(R (R Z5158 u84 84) u107 107),Z1114,Z1114⟩,⟨Z2200,(R Z5958 u68 68),Z2200,Z2200⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6896,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4472 u38 38) u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u93 Z1485 93),Z5294,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2408,(R Z6334 u44 44),Z2408,Z2408⟩,⟨Z3415,Z7077,Z3415,Z3415⟩⟩,⟨⟨(R Z701 u94 94),Z4642,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1732,(R Z5676 u107 107),Z1732,Z1732⟩,⟨(R (R Z2582 u52 52) u58 58),Z6611,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,Z7605,(R u1 Z42 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5045 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2035,(R Z5795 u107 107),Z2035,Z2035⟩,⟨(R u120 Z2907 120),(R (R Z6825 u44 44) u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4144 u84 84),(R Z7787 u44 44),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),(R (R Z5179 u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2286 76),(R (R Z6014 u44 44) u68 68),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3211,Z6941,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z575 76),Z4511,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1577 u29 29),Z5593,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2450 u107 107),Z6390,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3455,(R Z7134 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z733 71),(R Z4687 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,Z5703,Z1787,Z1787⟩,⟨(R u116 Z2644 116),Z6678,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3653,Z7418,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R Z7645 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5072 u84 84),Z973,Z973⟩,⟨(R u57 Z2091 57),Z5819,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6849 u68 68),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),(R Z7829 u44 44),(R u7 Z342 7)⟩,⟨Z1187,Z5254,Z1187,Z1187⟩,⟨Z2323,Z6090,Z2323,Z2323⟩,⟨Z3317,Z6985,Z3317,Z3317⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4539 u38 38) u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,(R (R Z5619 u107 107) u114 114),Z1638,Z1638⟩,⟨Z2487,Z6446,Z2487,Z2487⟩,⟨Z3512,(R Z7211 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4915 u84 84) u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5724 u38 38) u102 102) u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2731,(R (R Z6738 u28 28) u68 68),Z2731,Z2731⟩,⟨Z3708,Z7469,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z7526 u28 28),(R u1 Z13 1)⟩,⟨Z811,Z4995,Z811,Z811⟩,⟨(R Z1919 u102 102),(R (R Z5749 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6771 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4050 u84 84),Z7724,(R Z270 u38 38)⟩,⟨Z1088,(R (R (R Z5144 u38 38) u84 84) u102 102),Z1088,Z1088⟩,⟨Z2167,Z5852,Z2167,Z2167⟩,⟨(R u57 Z3030 57),Z6884,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4431,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5279 u107 107) u114 114),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z6230,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7031 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R Z677 u30 30),(R Z4594 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R (R Z5658 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2525 57),(R Z6550 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3566,(R Z7283 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7583,(R u65 Z30 65)⟩,⟨(R u26 Z866 26),(R Z5022 u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u71 Z2007 71),(R Z5775 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2854 120),(R (R Z6802 u44 44) u68 68),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4102,(R Z7754 u28 28),(R u7 Z312 7)⟩,⟨(R Z1126 u94 94),(R (R Z5163 u84 84) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2208,(R Z5974 u68 68),Z2208,Z2208⟩,⟨(R Z3120 u128 128),Z6910,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z479 76),Z4482,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5301 u114 114),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2418,Z6354,Z2418,Z2418⟩,⟨Z3425,(R Z7091 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4650 u114 114),Z705,Z705⟩,⟨(R Z1760 u102 102),Z5682,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,Z6626,Z2613,Z2613⟩,⟨Z3618,(R Z7355 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,Z7613,(R u65 Z66 65)⟩,⟨(R u27 Z922 27),Z5053,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5801 u107 107),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 Z2914 120),(R Z6833 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4151 u84 84),Z7803,(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),(R Z5188 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z6955 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1588,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1588,Z1588⟩,⟨Z2454,(R Z6411 u28 28),Z2454,Z2454⟩,⟨Z3469,(R Z7148 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),Z4713,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),(R (R Z5710 u38 38) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2648 116),(R Z6698 u44 44),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3663,(R Z7434 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,Z3880,(R Z7669 u44 44),Z164⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5122 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2100 57),(R Z5824 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2953 121),(R Z6856 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4183 u84 84),(R Z7843 u44 44),(R u71 Z363 71)⟩,⟨Z1199,(R (R Z5261 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2332,Z6122,Z2332,Z2332⟩,⟨Z3323,(R Z6994 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4547 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5628,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2495,Z6462,Z2495,Z2495⟩,⟨Z3521,Z7224,Z3521,Z3521⟩⟩,⟨⟨Z787,(R Z4920 u84 84),Z787,Z787⟩,⟨(R u116 Z1847 116),(R (R Z5728 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2741,(R Z6743 u68 68),Z2741,Z2741⟩,⟨Z3715,(R Z7479 u44 44),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7539,(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1923,(R (R Z5755 u107 107) u114 114),Z1923,Z1923⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6780 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z290,Z4074,(R (R Z7737 u28 28) u44 44),Z290⟩,⟨(R Z1097 u30 30),(R Z5149 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2175,(R Z5859 u114 114),Z2175,Z2175⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6888,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z436,Z4439,Z436,Z436⟩,⟨(R u27 Z1361 27),Z5285,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u126 Z2390 126),Z6294,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R Z7058 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z682,(R Z4607 u107 107),Z682,Z682⟩,⟨(R u65 Z1703 65),Z5664,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),(R Z6566 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,Z7300,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨(R u26 Z879 26),(R Z5030 u114 114),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2016 71),Z5782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2858 120),(R Z6810 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4118,(R Z7762 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5167 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),(R Z5986 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3181 62),Z6925,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z493,Z4487,Z493,Z493⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨Z2430,Z6366,Z2430,Z2430⟩,⟨Z3441,(R Z7103 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z714 7),Z4658,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z5687 u114 114),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2632,Z6642,Z2632,Z2632⟩,⟨Z3633,Z7378,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R Z7623 u44 44),(R u65 Z70 65)⟩,⟨Z940,(R (R (R Z5062 u38 38) u84 84) u102 102),Z940,Z940⟩,⟨(R u120 Z2073 120),(R (R Z5806 u107 107) u114 114),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6840 u28 28) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z334,(R Z4160 u84 84),(R Z7812 u44 44),Z334⟩,⟨(R u71 Z1171 71),(R Z5241 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6054,Z2310,Z2310⟩,⟨Z3255,Z6966,Z3255,Z3255⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4524 u38 38) u102 102),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1604 u91 91),(R (R Z5603 u38 38) u102 102),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6422,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3475,Z7155,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z749 71),(R Z4904 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R (R Z5715 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6716 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3689,(R Z7448 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,(R Z7690 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5128 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z5833,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2961 121),(R Z6860 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4211 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1207 u56 56),(R (R Z5266 u38 38) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2342 u125 125),Z6150,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3328,Z7004,Z3328,Z3328⟩⟩,⟨⟨(R u93 Z641 93),(R Z4554 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1659,(R Z5639 u114 114),Z1659,Z1659⟩,⟨(R Z2504 u128 128),(R Z6494 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3528,(R Z7250 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z794,Z4935,Z794,Z794⟩,⟨Z1855,(R (R Z5733 u38 38) u102 102),Z1855,Z1855⟩,⟨Z2749,(R Z6749 u68 68),Z2749,Z2749⟩,⟨Z3722,(R Z7497 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3782,Z7547,(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z5007 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),Z5763,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,(R Z6786 u68 68),Z2842,Z2842⟩⟩,⟨⟨(R Z297 u102 102),Z4081,(R (R Z7744 u28 28) u44 44),(R Z297 u102 102)⟩,⟨(R Z1102 u30 30),(R Z5153 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2185,Z5871,Z2185,Z2185⟩,⟨(R (R Z3069 u91 91) u107 107),Z6892,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u26 Z457 26),Z4462,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),Z5290,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2402,(R Z6310 u28 28),Z2402,Z2402⟩,⟨Z3388,(R Z7064 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z689,Z4623,Z689,Z689⟩,⟨Z1714,Z5670,Z1714,Z1714⟩,⟨Z2567,Z6598,Z2567,Z2567⟩,⟨Z3579,Z7307,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7594 u28 28),(R u1 Z38 1)⟩,⟨Z887,Z5037,Z887,Z887⟩,⟨(R u71 Z2022 71),(R Z5789 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2865,(R Z6815 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z321 71),(R Z4124 u84 84),Z7777,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5173 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2282,(R Z6002 u68 68),Z2282,Z2282⟩,⟨(R u126 Z3204 126),(R Z6936 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4498,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1562,Z5588,Z1562,Z1562⟩,⟨Z2441,Z6378,Z2441,Z2441⟩,⟨Z3449,(R Z7124 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z722 7),Z4671,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1770,(R Z5694 u114 114),Z1770,Z1770⟩,⟨(R Z2638 u52 52),(R Z6659 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3645,Z7404,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7633 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5066 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z2078 u102 102),(R Z5813 u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2940 57),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4166 u84 84) u114 114),(R Z7823 u44 44),(R u7 Z338 7)⟩,⟨Z1177,(R Z5249 u107 107),Z1177,Z1177⟩,⟨Z2319,Z6074,Z2319,Z2319⟩,⟨(R (R Z3259 u125 125) u128 128),Z6976,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z4530 u38 38) u102 102) u114 114),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5610,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z6431,Z2481,Z2481⟩,⟨Z3505,(R Z7167 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z768,(R Z4911 u84 84),Z768,Z768⟩,⟨Z1825,(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),Z1825,Z1825⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R Z6727 u44 44) u68 68),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3694,Z7461,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),Z7705,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R Z5133 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2136,(R Z5839 u114 114),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6865 u44 44) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4237,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5270,Z1222,Z1222⟩,⟨(R Z2347 u125 125),Z6182,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z7017,Z3351,Z3351⟩⟩,⟨⟨Z653,(R Z4566 u114 114),Z653,Z653⟩,⟨(R u1 Z1672 1),Z5646,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6514,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7261 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z798,Z4984,Z798,Z798⟩,⟨(R Z1866 u68 68),(R (R (R Z5738 u38 38) u102 102) u114 114),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2764,(R Z6759 u68 68),Z2764,Z2764⟩,⟨Z3738,(R Z7512 u28 28),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R Z7522 u28 28),(R u1 Z5 1)⟩,⟨(R u76 Z803 76),(R (R Z4991 u38 38) u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1897,(R (R Z5745 u38 38) u102 102),Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R Z6766 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z261,Z3947,(R Z7714 u44 44),Z261⟩,⟨Z1077,(R (R (R Z5141 u38 38) u84 84) u102 102),Z1077,Z1077⟩,⟨(R Z2161 u58 58),Z5846,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3021 57),(R Z6877 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4426 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5276,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 Z2360 62),Z6214,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3359,Z7026,Z3359,Z3359⟩⟩,⟨⟨(R Z673 u30 30),Z4586,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1689 65),(R (R Z5655 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),(R Z6538 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3551,Z7273,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,(R Z7563 u44 44),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5016,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z5770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2851,(R Z6799 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z308 7),Z4091,(R (R Z7750 u28 28) u44 44),(R u7 Z308 7)⟩,⟨Z1121,(R (R (R Z5159 u84 84) u107 107) u114 114),Z1121,Z1121⟩,⟨Z2202,(R Z5962 u68 68),Z2202,Z2202⟩,⟨(R u116 Z3105 116),(R Z6897 u44 44),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z470 76),Z4474,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u93 Z1487 93),Z5296,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2409,(R Z6335 u44 44),Z2409,Z2409⟩,⟨Z3417,(R Z7078 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R Z702 u94 94),Z4643,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1734 u38 38),(R Z5679 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6614 u44 44),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3614,Z7337,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3840,Z7607,(R u1 Z43 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5046 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2048,(R (R Z5796 u107 107) u114 114),Z2048,Z2048⟩,⟨(R u120 Z2908 120),(R (R Z6829 u28 28) u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R Z7791 u44 44),(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),(R (R Z5181 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),(R Z6018 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3228,(R Z6942 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4514 u38 38) u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1581 93),Z5594,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2451,Z6398,Z2451,Z2451⟩,⟨Z3456,Z7140,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z736 71),(R Z4690 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,Z5704,Z1788,Z1788⟩,⟨(R u116 Z2645 116),Z6686,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3654,(R Z7419 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R Z7647 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,(R Z5115 u84 84),Z976,Z976⟩,⟨(R u57 Z2095 57),Z5821,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),(R Z6851 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4172 u84 84),Z7831,(R u7 Z343 7)⟩,⟨Z1193,(R (R Z5258 u38 38) u102 102),Z1193,Z1193⟩,⟨Z2325,Z6098,Z2325,Z2325⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨Z621,(R (R Z4540 u38 38) u102 102),Z621,Z621⟩,⟨Z1640,(R Z5621 u107 107),Z1640,Z1640⟩,⟨Z2489,Z6447,Z2489,Z2489⟩,⟨Z3515,(R Z7217 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z782,(R Z4916 u84 84),Z782,Z782⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5725 u38 38) u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2735,(R Z6739 u68 68),Z2735,Z2735⟩,⟨Z3710,(R Z7470 u44 44),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R (R Z7527 u28 28) u44 44),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4996 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u102 102),(R (R Z5752 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u62 Z2790 62),(R Z6772 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z284,(R Z4051 u84 84),(R Z7727 u44 44),Z284⟩,⟨Z1089,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1089,Z1089⟩,⟨Z2169,(R Z5855 u114 114),Z2169,Z2169⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6885,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4434 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5281 u107 107),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u126 Z2380 126),Z6238,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,Z7035,Z3376,Z3376⟩⟩,⟨⟨(R Z678 u30 30),(R Z4595 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1698 65),(R (R Z5659 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,(R Z7287 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3808,(R Z7584 u44 44),(R u65 Z31 65)⟩,⟨(R u26 Z873 26),(R (R Z5023 u107 107) u114 114),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2010 71),(R Z5777 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2855 120),(R Z6806 u68 68),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4107,(R Z7758 u28 28),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R (R Z5164 u84 84) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2209,(R Z5975 u68 68),Z2209,Z2209⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6920,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4483,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5302 u114 114),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2423,Z6358,Z2423,Z2423⟩,⟨Z3427,(R Z7097 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z4651 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1761 u102 102) u114 114),Z5683,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2625,Z6634,Z2625,Z2625⟩,⟨Z3619,(R Z7357 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7614 u44 44),(R u65 Z67 65)⟩,⟨(R u27 Z926 27),Z5056,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R Z2055 u56 56),(R (R Z5802 u107 107) u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6834 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4154 u84 84) u107 107),(R Z7808 u44 44),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),(R Z5189 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2296,Z6042,Z2296,Z2296⟩,⟨(R Z3234 u64 64),(R Z6961 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4521 u38 38) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1589,(R (R Z5600 u38 38) u102 102),Z1589,Z1589⟩,⟨Z2458,Z6415,Z2458,Z2458⟩,⟨Z3470,Z7149,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),Z4714,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R (R (R Z5711 u38 38) u102 102) u114 114),Z1814,Z1814⟩,⟨(R u116 Z2649 116),(R Z6699 u44 44),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3665,Z7436,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,Z7672,(R Z165 u12 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5123 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2105,(R Z5826 u114 114),Z2105,Z2105⟩,⟨(R u121 Z2955 121),(R Z6857 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4184 u84 84),(R Z7845 u44 44),(R u71 Z364 71)⟩,⟨Z1203,(R (R (R Z5262 u38 38) u102 102) u114 114),Z1203,Z1203⟩,⟨Z2334,(R Z6130 u28 28),Z2334,Z2334⟩,⟨Z3325,(R (R Z6997 u28 28) u44 44),Z3325,Z3325⟩⟩,⟨⟨Z632,(R (R Z4548 u38 38) u102 102),Z632,Z632⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5632 u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2498,Z6466,Z2498,Z2498⟩,⟨Z3524,Z7241,Z3524,Z3524⟩⟩,⟨⟨Z788,(R (R Z4926 u38 38) u102 102),Z788,Z788⟩,⟨Z1849,(R (R Z5730 u38 38) u102 102),Z1849,Z1849⟩,⟨Z2743,(R (R Z6744 u44 44) u68 68),Z2743,Z2743⟩,⟨Z3716,(R Z7483 u44 44),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3776,Z7541,(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R (R Z5004 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z5759 u107 107),Z1977,Z1977⟩,⟨Z2825,(R Z6781 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z294,Z4075,(R Z7741 u28 28),Z294⟩,⟨(R Z1098 u30 30),(R Z5150 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2177,(R Z5862 u114 114),Z2177,Z2177⟩,⟨(R u121 Z3045 121),Z6889,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z440,Z4443,Z440,Z440⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R Z5286 u114 114),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R u126 Z2393 126),Z6298,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨Z683,(R Z4614 u107 107),Z683,Z683⟩,⟨(R u65 Z1704 65),Z5665,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z6574,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,Z7301,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7591 u28 28),Z35⟩,⟨(R u26 Z881 26),Z5031,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u71 Z2018 71),Z5784,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),(R Z6811 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4119,(R (R Z7763 u28 28) u44 44),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5170 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2279,(R (R Z5990 u28 28) u68 68),Z2279,Z2279⟩,⟨(R u62 Z3182 62),Z6926,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z506,(R Z4490 u114 114),Z506,Z506⟩,⟨(R u27 Z1558 27),Z5309,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2431,Z6370,Z2431,Z2431⟩,⟨Z3443,Z7104,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z716 7),Z4666,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6650,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3635,Z7380,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,Z7624,(R u65 Z71 65)⟩,⟨Z956,(R Z5063 u84 84),Z956,Z956⟩,⟨Z2074,(R Z5807 u107 107),Z2074,Z2074⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z6841 u28 28) u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4162 u84 84),(R Z7814 u44 44),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5243,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,Z6058,Z2313,Z2313⟩,⟨Z3256,Z6968,Z3256,Z3256⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4526 u38 38) u102 102),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1606,(R (R Z5604 u38 38) u102 102),Z1606,Z1606⟩,⟨(R Z2478 u64 64),Z6423,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3495,(R Z7163 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z751 71),(R Z4908 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R (R Z5716 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6723 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3690,Z7453,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5130 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2126 121),Z5834,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2962 121),(R Z6862 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4229 u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1210,(R (R Z5267 u38 38) u102 102),Z1210,Z1210⟩,⟨(R Z2344 u125 125),(R Z6154 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3333,Z7009,Z3333,Z3333⟩⟩,⟨⟨(R u93 Z644 93),(R Z4555 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),(R Z5641 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u128 128),Z6502,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3530,(R Z7252 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z4980 u38 38) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u116 Z1856 116),(R (R Z5734 u38 38) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2755,(R (R Z6754 u28 28) u68 68),Z2755,Z2755⟩,⟨Z3733,Z7498,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R Z7548 u44 44),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5008 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1987 7),Z5764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,(R Z6787 u68 68),Z2843,Z2843⟩⟩,⟨⟨(R Z298 u102 102),Z4082,(R Z7745 u28 28),(R Z298 u102 102)⟩,⟨Z1103,(R Z5155 u84 84),Z1103,Z1103⟩,⟨Z2186,(R Z5915 u28 28),Z2186,Z2186⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z459 26),Z4466,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u76 Z1439 76),Z5291,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2404,Z6318,Z2404,Z2404⟩,⟨Z3390,(R Z7072 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z693,Z4630,Z693,Z693⟩,⟨Z1715,(R Z5672 u107 107),Z1715,Z1715⟩,⟨Z2570,Z6602,Z2570,Z2570⟩,⟨Z3606,Z7309,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R Z7596 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5040,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),(R (R Z5790 u107 107) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2866,(R Z6821 u68 68),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),(R Z7778 u44 44),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2283 76),(R Z6003 u68 68),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3205 126),Z6938,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z520 76),Z4500,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1563,(R Z5589 u107 107),Z1563,Z1563⟩,⟨Z2443,Z6382,Z2443,Z2443⟩,⟨Z3451,(R Z7129 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z723 7),(R Z4674 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1773,(R Z5696 u114 114),Z1773,Z1773⟩,⟨(R u116 Z2640 116),Z6662,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,(R Z7413 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,Z7636,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5068 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2083,(R Z5816 u107 107),Z2083,Z2083⟩,⟨(R u57 Z2942 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4167 u84 84) u114 114),Z7824,(R u7 Z339 7)⟩,⟨Z1182,Z5251,Z1182,Z1182⟩,⟨Z2320,Z6075,Z2320,Z2320⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6978 u44 44),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R (R Z4531 u38 38) u102 102) u114 114),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5611 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2482,(R Z6434 u44 44),Z2482,Z2482⟩,⟨Z3506,Z7195,Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R Z4912 u84 84) u107 107),Z774,Z774⟩,⟨Z1831,(R (R (R Z5720 u38 38) u102 102) u107 107),Z1831,Z1831⟩,⟨Z2719,(R Z6731 u68 68),Z2719,Z2719⟩,⟨Z3696,Z7463,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3923,Z7707,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5134 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2141,(R Z5841 u114 114),Z2141,Z2141⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6866 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4239,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),(R Z5271 u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2348,Z6190,Z2348,Z2348⟩,⟨Z3352,(R Z7018 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z654,(R Z4567 u114 114),Z654,Z654⟩,⟨(R u1 Z1674 1),Z5648,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),(R Z6518 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,Z7262,Z3545,Z3545⟩⟩,⟨⟨Z799,(R Z4985 u114 114),Z799,Z799⟩,⟨Z1871,(R (R (R Z5739 u38 38) u102 102) u114 114),Z1871,Z1871⟩,⟨(R Z2766 u125 125),(R (R Z6760 u44 44) u68 68),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3739,Z7514,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,(R Z7523 u28 28),(R u1 Z6 1)⟩,⟨Z804,Z4992,Z804,Z804⟩,⟨Z1911,(R (R Z5746 u38 38) u102 102),Z1911,Z1911⟩,⟨Z2772,(R Z6768 u68 68),Z2772,Z2772⟩⟩,⟨⟨Z268,Z3967,Z7715,Z268⟩,⟨Z1079,(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),Z1079,Z1079⟩,⟨(R (R Z2162 u44 44) u58 58),Z5848,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R Z6878 u44 44) u68 68),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4427 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5277 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 Z2364 62),(R Z6218 u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z7028,Z3372,Z3372⟩⟩,⟨⟨(R Z675 u30 30),Z4587,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1692 65),(R (R Z5656 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R Z6542 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3563,(R Z7274 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,(R Z7568 u28 28),(R u65 Z28 65)⟩,⟨Z859,Z5020,Z859,Z859⟩,⟨(R u7 Z1996 7),Z5772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2852 120),(R Z6800 u68 68),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4094,(R Z7751 u28 28),(R u7 Z309 7)⟩,⟨(R Z1123 u94 94),(R (R Z5160 u84 84) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2204,(R Z5963 u68 68),Z2204,Z2204⟩,⟨(R u116 Z3106 116),Z6898,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z473,(R Z4478 u107 107),Z473,Z473⟩,⟨(R u93 Z1490 93),(R Z5298 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2411,Z6338,Z2411,Z2411⟩,⟨Z3422,(R Z7085 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),Z4646,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1735 u38 38),Z5680,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2585 u58 58),(R Z6615 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,Z7347,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R Z7608 u44 44),(R u1 Z44 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5050,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z2052 u38 38),(R Z5798 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6831 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4147 u38 38) u84 84) u102 102),(R Z7799 u44 44),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R (R Z5182 u84 84) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2288 76),(R Z6026 u68 68),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3231,(R Z6949 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4515 u38 38) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1582 93),Z5597,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2452 u107 107),Z6406,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3458,Z7145,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1790,Z1790⟩,⟨(R u116 Z2646 116),(R Z6690 u44 44),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3658,Z7420,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3878,(R Z7663 u44 44),(R Z162 u12 12)⟩,⟨Z982,(R Z5120 u84 84),Z982,Z982⟩,⟨(R u57 Z2097 57),Z5822,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2951 121),(R (R Z6852 u44 44) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4176 u84 84),(R Z7833 u44 44),(R u7 Z344 7)⟩,⟨Z1194,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1194,Z1194⟩,⟨Z2326,Z6114,Z2326,Z2326⟩,⟨Z3319,(R Z6988 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4545 u38 38) u102 102),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,(R Z5626 u114 114),Z1649,Z1649⟩,⟨Z2491,Z6450,Z2491,Z2491⟩,⟨Z3517,Z7220,Z3517,Z3517⟩⟩,⟨⟨(R Z783 u12 12),(R Z4917 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1845,(R (R (R Z5726 u38 38) u102 102) u114 114),Z1845,Z1845⟩,⟨Z2738,(R Z6740 u68 68),Z2738,Z2738⟩,⟨Z3712,Z7471,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R Z7528 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4998,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u102 102),(R Z5753 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6774 u68 68),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z285,Z4070,(R Z7733 u28 28),Z285⟩,⟨Z1092,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1092,Z1092⟩,⟨Z2171,(R Z5856 u114 114),Z2171,Z2171⟩,⟨(R u57 Z3032 57),Z6886,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4435 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5283 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),(R Z6254 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3378,Z7048,Z3378,Z3378⟩⟩,⟨⟨Z679,(R Z4602 u107 107),Z679,Z679⟩,⟨(R u65 Z1700 65),(R (R Z5661 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7297 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3818,(R Z7588 u28 28),(R u65 Z32 65)⟩,⟨(R u26 Z875 26),(R Z5028 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2012 71),(R Z5778 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2856 120),(R (R Z6808 u28 28) u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4114,(R (R Z7759 u28 28) u44 44),(R u7 Z315 7)⟩,⟨(R Z1128 u94 94),(R Z5165 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2210 u44 44),(R Z5978 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6922 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z484,Z4484,Z484,Z484⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5303,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2427,(R Z6362 u28 28),Z2427,Z2427⟩,⟨Z3428,Z7100,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),Z4654,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1762 u114 114),Z5685,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2626,(R Z6638 u44 44),Z2626,Z2626⟩,⟨Z3620,Z7364,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,Z7615,(R u65 Z68 65)⟩,⟨(R u27 Z932 27),(R Z5060 u84 84),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u120 Z2062 120),(R (R Z5803 u107 107) u114 114),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6835 u44 44) u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4158 u84 84),Z7809,(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R Z5192 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2300,Z6046,Z2300,Z2300⟩,⟨(R Z3235 u64 64),Z6963,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4522 u38 38) u102 102),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u93 Z1594 93),(R (R Z5601 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2463,Z6418,Z2463,Z2463⟩,⟨Z3471,Z7153,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),Z4715,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R (R Z5712 u38 38) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2658,Z6706,Z2658,Z2658⟩,⟨Z3668,Z7437,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3882,Z7686,(R Z166 u12 12)⟩,⟨Z1023,(R Z5125 u84 84),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z5827 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2956 121),(R Z6858 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4186 u84 84),Z7847,(R u71 Z368 71)⟩,⟨(R Z1205 u56 56),(R (R Z5263 u38 38) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3326,Z7002,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4550 u38 38) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1657 u128 128),Z5633,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2501 u128 128),Z6474,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3525,(R Z7244 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z790 76),(R Z4931 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u116 Z1850 116),(R (R Z5731 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2744,(R Z6745 u68 68),Z2744,Z2744⟩,⟨Z3718,(R Z7491 u28 28),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3778,(R Z7542 u44 44),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R (R Z5005 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),Z5761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,(R (R Z6783 u28 28) u68 68),Z2836,Z2836⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4078 u38 38) u102 102),(R Z7742 u28 28),(R Z295 u102 102)⟩,⟨(R Z1100 u30 30),(R (R Z5151 u84 84) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2180,Z5864,Z2180,Z2180⟩,⟨(R u121 Z3046 121),Z6890,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4447 u114 114),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z5287,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨(R Z2396 u102 102),Z6299,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨Z685,(R Z4618 u107 107),Z685,Z685⟩,⟨Z1706,(R Z5666 u114 114),Z1706,Z1706⟩,⟨(R Z2556 u114 114),(R Z6586 u44 44),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3575,Z7302,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7592 u28 28),(R u1 Z36 1)⟩,⟨(R u26 Z882 26),Z5034,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2019 71),Z5785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z6813 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4122 u84 84),Z7769,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5171 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2280,(R Z5994 u68 68),Z2280,Z2280⟩,⟨(R u62 Z3191 62),Z6927,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u27 Z509 27),(R Z4492 u114 114),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u27 Z1559 27),Z5312,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,Z6374,Z2435,Z2435⟩,⟨Z3445,Z7121,Z3445,Z3445⟩⟩,⟨⟨(R u7 Z719 7),Z4667,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1767,Z5692,Z1767,Z1767⟩,⟨(R Z2635 u52 52),Z6654,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,(R Z7392 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3864,(R Z7627 u44 44),Z88⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5064 u84 84) u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u120 Z2075 120),(R Z5810 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2938 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4163 u84 84),Z7816,(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5245,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2316,(R Z6062 u28 28),Z2316,Z2316⟩,⟨Z3257,(R Z6972 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z4527 u38 38) u102 102),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1614,(R (R Z5606 u38 38) u102 102),Z1614,Z1614⟩,⟨(R (R Z2479 u44 44) u64 64),Z6426,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3498,Z7164,Z3498,Z3498⟩⟩,⟨⟨Z758,(R Z4909 u84 84),Z758,Z758⟩,⟨Z1819,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1819,Z1819⟩,⟨(R u116 Z2700 116),(R Z6724 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3691,Z7454,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R (R Z7693 u28 28) u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5131 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2128 121),Z5837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2963 121),(R Z6863 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R Z4230 u114 114),Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5268 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2345 u125 125),(R Z6155 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3339,Z7011,Z3339,Z3339⟩⟩,⟨⟨Z647,Z4558,Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5642 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u128 128),Z6506,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3531,(R (R Z7253 u28 28) u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z796 76),(R Z4982 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u116 Z1858 116),(R (R Z5736 u38 38) u102 102),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2757,(R Z6756 u68 68),Z2757,Z2757⟩,⟨Z3735,(R Z7502 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,Z7549,(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R (R Z5010 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1990 7),Z5766,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u56 56),(R Z6788 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4083,(R Z7747 u28 28),(R u7 Z302 7)⟩,⟨Z1105,(R Z5156 u84 84),Z1105,Z1105⟩,⟨Z2187,(R Z5939 u44 44),Z2187,Z2187⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6894,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),Z4467,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5292 u114 114),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2406,Z6322,Z2406,Z2406⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩,⟨⟨Z696,Z4635,Z696,Z696⟩,⟨Z1720,(R Z5673 u107 107),Z1720,Z1720⟩,⟨Z2579,Z6606,Z2579,Z2579⟩,⟨Z3609,(R Z7316 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R Z7601 u44 44),(R u1 Z40 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5042 u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z2024,(R Z5792 u107 107),Z2024,Z2024⟩,⟨Z2877,(R Z6822 u68 68),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z324 71),(R Z4140 u84 84),Z7779,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z5177 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2284 76),(R Z6006 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3207 126),Z6939,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4506,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u27 Z1571 27),Z5590,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2448 u107 107),Z6383,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3452,(R Z7130 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z725 7),(R Z4685 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1779,(R Z5697 u114 114),Z1779,Z1779⟩,⟨(R u116 Z2642 116),Z6670,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,Z7415,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R Z7639 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R Z5069 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2086 57),(R Z5817 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2943 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4168 u84 84) u114 114),Z7826,(R u7 Z340 7)⟩,⟨Z1183,(R Z5252 u114 114),Z1183,Z1183⟩,⟨Z2321,Z6078,Z2321,Z2321⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6982 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4535 u38 38) u102 102),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5615,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2484,(R Z6435 u44 44),Z2484,Z2484⟩,⟨Z3509,(R Z7198 u44 44),Z3509,Z3509⟩⟩,⟨⟨Z778,(R Z4913 u84 84),Z778,Z778⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R (R Z5721 u38 38) u102 102) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2722,(R Z6733 u68 68),Z2722,Z2722⟩,⟨Z3703,Z7465,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3927,(R Z7708 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1067 93),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2154,(R Z5842 u114 114),Z2154,Z2154⟩,⟨Z3018,(R Z6868 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),Z5272,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2351 62),(R Z6194 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,Z7019,Z3353,Z3353⟩⟩,⟨⟨Z657,Z4570,Z657,Z657⟩,⟨(R u1 Z1675 1),Z5652,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2515 57),Z6522,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7265,Z3546,Z3546⟩⟩,⟨⟨Z800,Z4986,Z800,Z800⟩,⟨Z1883,(R (R (R Z5741 u38 38) u102 102) u114 114),Z1883,Z1883⟩,⟨(R Z2767 u125 125),(R Z6761 u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3741,Z7516,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R Z7524 u28 28),(R u1 Z7 1)⟩,⟨Z808,Z4994,Z808,Z808⟩,⟨Z1914,(R (R Z5748 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u62 Z2777 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4049 u84 84),(R Z7723 u44 44),(R Z269 u38 38)⟩,⟨Z1082,(R (R (R Z5143 u38 38) u84 84) u102 102),Z1082,Z1082⟩,⟨Z2164,Z5849,Z2164,Z2164⟩,⟨(R u57 Z3029 57),(R (R Z6880 u44 44) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4430,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z5278 u107 107),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),Z6222,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z7030,Z3373,Z3373⟩⟩,⟨⟨(R Z676 u30 30),(R Z4590 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),(R (R (R Z5657 u38 38) u102 102) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2524 57),(R Z6546 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3564,Z7275,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,(R Z7578 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R Z5021 u107 107),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z5774 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2853 120),(R Z6801 u68 68),(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4099 u114 114),(R Z7753 u28 28),(R u7 Z310 7)⟩,⟨(R Z1124 u94 94),(R (R Z5161 u84 84) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,(R Z5970 u68 68),Z2207,Z2207⟩,⟨(R u116 Z3117 116),Z6900,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z477 76),Z4481,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5299 u114 114),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2413,Z6350,Z2413,Z2413⟩,⟨Z3424,Z7090,Z3424,Z3424⟩⟩,⟨⟨(R Z704 u94 94),Z4647,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5681 u114 114),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6618,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3616,(R Z7354 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7609,(R u1 Z45 1)⟩,⟨(R u27 Z919 27),Z5052,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5800 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6832 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4150 u84 84),Z7800,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),(R Z5186 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2289 u107 107),Z6030,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3232 u64 64),Z6954,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u93 Z1583 93),(R (R Z5598 u38 38) u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2453 u107 107),(R Z6410 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3465,Z7147,Z3465,Z3465⟩⟩,⟨⟨(R u71 Z740 71),Z4706,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R (R Z5709 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u116 Z2647 116),(R Z6691 u44 44),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3661,Z7427,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3879,Z7668,(R Z163 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5121 u84 84) u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2099 57),(R Z5823 u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2952 121),(R Z6853 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4182 u84 84),(R Z7837 u44 44),(R u71 Z362 71)⟩,⟨Z1196,(R (R Z5260 u38 38) u102 102),Z1196,Z1196⟩,⟨Z2330,Z6115,Z2330,Z2330⟩,⟨Z3321,(R Z6993 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4546 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5627,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2493,(R Z6454 u28 28),Z2493,Z2493⟩,⟨Z3519,(R Z7223 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z785 76),(R Z4919 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1846,(R (R Z5727 u38 38) u102 102),Z1846,Z1846⟩,⟨Z2740,(R Z6741 u68 68),Z2740,Z2740⟩,⟨Z3713,(R Z7475 u44 44),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3764,Z7532,(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R (R Z5002 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u102 102),(R Z5754 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u126 Z2807 126),(R (R Z6775 u44 44) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z287,Z4071,(R Z7734 u28 28),Z287⟩,⟨Z1095,(R (R Z5148 u84 84) u107 107),Z1095,Z1095⟩,⟨Z2173,(R Z5858 u114 114),Z2173,Z2173⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6887,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4438,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1358 27),(R Z5284 u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2386 126),(R Z6279 u44 44),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,(R Z7049 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z680,(R Z4605 u107 107),Z680,Z680⟩,⟨(R u65 Z1701 65),(R (R Z5662 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),(R Z6558 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z7299,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3820,(R Z7589 u28 28),(R u65 Z33 65)⟩,⟨Z877,Z5029,Z877,Z877⟩,⟨(R u71 Z2013 71),Z5779,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2857 120),(R Z6809 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4115,(R Z7760 u28 28),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5166 u84 84) u114 114),Z1129,Z1129⟩,⟨(R Z2212 u44 44),(R Z5982 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6924,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z491 u90 90),Z4486,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5306,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2429,(R Z6363 u28 28),Z2429,Z2429⟩,⟨Z3430,Z7102,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z713 7),Z4656,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5686,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2629,(R Z6639 u44 44),Z2629,Z2629⟩,⟨Z3627,Z7372,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7620,(R u65 Z69 65)⟩,⟨(R u27 Z935 27),(R Z5061 u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u120 Z2064 120),(R (R Z5805 u107 107) u114 114),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 Z2920 120),(R (R Z6839 u28 28) u68 68),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4159 u84 84),Z7811,(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),(R (R Z5236 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2304,Z6050,Z2304,Z2304⟩,⟨Z3254,Z6964,Z3254,Z3254⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4523 u38 38) u102 102),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1595 93),(R (R (R Z5602 u38 38) u102 102) u114 114),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6419,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3472,(R Z7154 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),Z4730,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),(R (R Z5713 u38 38) u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2665,(R Z6713 u68 68),Z2665,Z2665⟩,⟨Z3670,(R Z7446 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,Z3883,(R Z7689 u28 28),Z194⟩,⟨(R Z1044 u29 29),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2117 121),Z5830,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2957 121),(R (R Z6859 u44 44) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4187 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1206 u56 56),(R (R Z5264 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2339,Z6142,Z2339,Z2339⟩,⟨Z3327,Z7003,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4551 u38 38) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5634,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2503 u128 128),Z6490,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3527,(R Z7249 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z791 76),Z4933,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u116 Z1852 116),(R (R (R Z5732 u38 38) u102 102) u114 114),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2745,(R Z6748 u68 68),Z2745,Z2745⟩,⟨Z3719,Z7496,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,Z7543,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5006 u38 38) u102 102) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z5762 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z6785 u68 68),Z2838,Z2838⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4079 u38 38) u102 102),(R Z7743 u28 28),(R Z296 u102 102)⟩,⟨(R Z1101 u30 30),(R Z5152 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2183,Z5865,Z2183,Z2183⟩,⟨(R u121 Z3055 121),(R Z6891 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4448 u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5288,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,⟨Z3386,Z7063,Z3386,Z3386⟩⟩,⟨⟨Z687,(R Z4619 u107 107),Z687,Z687⟩,⟨Z1712,Z5668,Z1712,Z1712⟩,⟨Z2566,(R Z6587 u44 44),Z2566,Z2566⟩,⟨Z3577,(R Z7303 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R (R Z7593 u28 28) u44 44),(R u1 Z37 1)⟩,⟨(R u26 Z884 26),(R Z5036 u114 114),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2021 71),Z5788,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R (R Z6814 u44 44) u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z320 71),(R Z4123 u84 84),(R Z7772 u44 44),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R (R Z5172 u84 84) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2281 76),(R Z5998 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6928 u44 44),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u27 Z512 27),Z4494,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u27 Z1560 27),(R (R Z5587 u38 38) u102 102),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,Z6375,Z2437,Z2437⟩,⟨Z3446,Z7123,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z720 7),Z4670,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,(R Z5693 u114 114),Z1768,Z1768⟩,⟨(R Z2637 u52 52),(R Z6658 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,Z7396,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R Z7629 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R Z5065 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 Z2076 120),(R Z5812 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2939 57),(R (R Z6843 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4165 u84 84) u114 114),(R Z7819 u44 44),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5247 u38 38) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2318,Z6070,Z2318,Z2318⟩,⟨(R (R Z3258 u125 125) u128 128),Z6975,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4528 u38 38) u102 102),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6430,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3501,Z7166,Z3501,Z3501⟩⟩,⟨⟨Z761,(R (R (R Z4910 u38 38) u84 84) u102 102),Z761,Z761⟩,⟨Z1822,(R (R (R Z5718 u38 38) u102 102) u107 107),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6726 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3692,(R Z7457 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3899,Z7698,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5132 u84 84) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2131 u107 107),(R Z5838 u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6864 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4231 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),Z5269,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2346 u125 125),Z6178,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3341,(R Z7012 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z652,Z4559,Z652,Z652⟩,⟨(R u1 Z1668 1),Z5643,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,Z6510,Z2507,Z2507⟩,⟨Z3533,(R Z7254 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z797 76),Z4983,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u116 Z1861 116),(R (R Z5737 u38 38) u102 102),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2761,(R Z6757 u68 68),Z2761,Z2761⟩,⟨Z3737,(R Z7508 u44 44),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R Z7557 u44 44),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R (R Z5011 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z5767,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u56 56),(R (R Z6789 u44 44) u68 68),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4086 u107 107),(R Z7748 u28 28),(R u7 Z304 7)⟩,⟨Z1108,(R (R Z5157 u84 84) u107 107),Z1108,Z1108⟩,⟨Z2188,(R Z5954 u68 68),Z2188,Z2188⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6895,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4470 u38 38) u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1484 93),Z5293,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2407,Z6330,Z2407,Z2407⟩,⟨Z3413,Z7075,Z3413,Z3413⟩⟩,⟨⟨(R Z699 u94 94),Z4636,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1726,(R (R Z5674 u107 107) u114 114),Z1726,Z1726⟩,⟨(R (R Z2581 u52 52) u58 58),Z6610,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7602,(R u1 Z41 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5043 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z2030,(R Z5794 u107 107),Z2030,Z2030⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6824 u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4142 u84 84),Z7781,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),(R (R Z5178 u84 84) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2285,(R Z6010 u68 68),Z2285,Z2285⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6940,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4510,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u27 Z1572 27),(R Z5592 u114 114),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2449 u107 107),(R Z6386 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3454,(R Z7132 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z728,(R Z4686 u114 114),Z728,Z728⟩,⟨Z1782,Z5698,Z1782,Z1782⟩,⟨(R u116 Z2643 116),(R Z6674 u44 44),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z7416,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R Z7644 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,(R Z5071 u84 84),Z971,Z971⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),(R Z6848 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4169 u84 84),(R Z7827 u44 44),(R u7 Z341 7)⟩,⟨Z1184,Z5253,Z1184,Z1184⟩,⟨Z2322,Z6082,Z2322,Z2322⟩,⟨(R Z3263 u125 125),Z6984,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z599,(R (R Z4537 u38 38) u102 102),Z599,Z599⟩,⟨Z1637,(R Z5617 u107 107),Z1637,Z1637⟩,⟨Z2485,Z6438,Z2485,Z2485⟩,⟨Z3510,Z7199,Z3510,Z3510⟩⟩,⟨⟨(R Z779 u12 12),(R Z4914 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5723 u38 38) u102 102) u107 107),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2725,(R Z6735 u68 68),Z2725,Z2725⟩,⟨Z3707,Z7467,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3931 u38 38) u102 102),Z7709,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z1072,Z1072⟩,⟨(R (R Z2157 u44 44) u58 58),Z5843,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),(R (R Z6874 u44 44) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4422,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1228 120),Z5273,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2354 62),Z6202,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,Z7022,Z3355,Z3355⟩⟩,⟨⟨Z663,Z4582,Z663,Z663⟩,⟨(R u1 Z1678 1),(R (R Z5653 u38 38) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2516 57),Z6530,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7267,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z801 76),Z4987,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1893 u38 38),(R (R (R Z5742 u38 38) u102 102) u114 114),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2769 u125 125),(R Z6764 u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3754,Z7517,Z3754,Z3754⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39489 ok39489)
