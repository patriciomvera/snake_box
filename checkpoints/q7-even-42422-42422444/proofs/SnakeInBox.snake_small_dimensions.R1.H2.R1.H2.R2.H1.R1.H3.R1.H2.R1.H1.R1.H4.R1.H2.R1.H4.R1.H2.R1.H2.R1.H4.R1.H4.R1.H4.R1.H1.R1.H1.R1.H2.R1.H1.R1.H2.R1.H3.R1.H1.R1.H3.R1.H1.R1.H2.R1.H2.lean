import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s39462 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 7969849215037097885734) (lf 90117)) (node (lf 15369281669) (lf 954848888547180572) (lf 15369281669) (lf 15369281669)) (node (lf 14027399305) (lf 9150539935839179931724) (lf 14027399305) (lf 14027399305)) (node (lf 66527500509225) (lf 8191147077034557440008) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 221195) (lf 94560953106439) (lf 936859780147445834) (lf 221195)) (node (lf 1062946280693858444) (lf 954873077803057192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 1130514566271811592) (lf 14966972619) (lf 14966972619)) (node (lf 1126035161941164210) (lf 972865489838211084) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10403094675) (lf 7114276875) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 918828889097732140) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068439) (lf 12349341813) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 792721505414152214) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038557708) (lf 918844280247222296) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1613893) (lf 954873077803057216) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 1130525566756962392) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 909820593955225642) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3506553) (lf 7453340383171314171946) (lf 1597579)) (node (lf 1035927981531652258) (lf 8412634117704157593628) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 927853687049044106) (lf 8412679184486756958292) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 8191237149027105013768) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552835717) (lf 918828891312324652) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 1035944469373550632) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 101164465848332) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 954848888546885656) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228276251) (lf 1026915280154820652) (lf 4228276251) (lf 4228276251)) (node (lf 66526426865737) (lf 137999715991588) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195157) (lf 7969786155846221561878) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 116554273030168) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182403) (lf 1026937269984591936) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 6493920521460625080328) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 972881983854805054) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 936853188446388286) (lf 10000343173)) (node (lf 7181033515) (lf 1116978477548781596) (lf 7181033515) (lf 7181033515)) (node (lf 100344827939107644646129676) (lf 8486529212276024311894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960177) (lf 6124985642184786214924) (lf 16040960177) (lf 16040960177))) (node (node (lf 1433745) (lf 6040322059) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 1117019159478976552) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632852) (lf 1130525562193559572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905708208312) (lf 792721505279934484) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 118209782145171) (lf 126450682626072) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 7896107283534492270646) (lf 4362592311) (lf 4362592311)) (node (lf 136354006221000) (lf 1130517867088445482) (lf 136354006221000) (lf 136354006221000)) (node (lf 3490077) (lf 765699907918315546) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104918) (lf 126450951569432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172896167501956) (lf 126450951569472) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 107598678076771388835266596) (lf 747685508200841224) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424599) (lf 7010528450110397169700) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 136348770959384) (lf 8191264200311683235902) (lf 40133852274697)) (node (lf 59926672416805) (lf 963870381587218472) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707800064226900869260) (lf 137999045009434) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 7453160222693544607756) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 1026932874555457612) (lf 9731940489) (lf 9731940489)) (node (lf 11946721428) (lf 1026915279751872556) (lf 11946721428) (lf 11946721428)) (node (lf 1761367) (lf 1130494776270176282) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 792714905257377812) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 50029725442067) (lf 918834384642424856) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028284) (lf 954863183674900534) (lf 175926223028284) (lf 175926223028284)) (node (lf 761941) (lf 1130511271360757822) (lf 761941) (lf 761941)) (node (lf 3457325) (lf 7674728324857902694426) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 774704902110019612) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 963880278534307912) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911075) (lf 738665112659066888) (lf 16040911075) (lf 16040911075)) (node (lf 3375461) (lf 1071946878650482724) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 7969903258232626429990) (lf 155659)) (node (lf 56628540153895) (lf 85769021030428) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502109321) (lf 9150548943038434689100) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030211084363) (lf 882806691161735176) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1269899) (lf 100064886702120) (lf 999913473465630800) (lf 1269899)) (node (lf 4228259887) (lf 1035937872303685672) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 137997836943368) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 125353654567012) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 8412670155297269645356) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 138002266587210) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 972865490509299734) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1026930672914726936) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1035937872303685696) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609909481630) (lf 138004682096744) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522881) (lf 972874287273410608) (lf 3522881) (lf 3522881)))) (node (node (node (lf 873787397950750852) (lf 3375485) (lf 7969930282029413957674) (lf 873787397950750852)) (node (lf 26940786663433) (lf 954848888949997596) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1035944469373599828) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 909801898499457032) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 94567328989228) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1026938369496236072) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 1130522263121756172) (lf 6107586579) (lf 6107586579)) (node (lf 16577650871) (lf 7969903243938975268876) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295474325) (lf 1035913683047514136) (lf 14295474325) (lf 14295474325)) (node (lf 1414164371881738266) (lf 1116987273641803820) (lf 1414164371881738266) (lf 1414164371881738266)) (node (lf 5973286937) (lf 138001058676774) (lf 5973286937) (lf 5973286937)) (node (lf 3277079) (lf 101165136936982) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 1117009263874179096) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 117653784674368) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 720658412878348296) (lf 15504023779) (lf 15504023779)) (node (lf 3539277) (lf 999906880153960516) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 94567328481304) (lf 972885284000301124) (lf 11074117765)) (node (lf 783720904639398026) (lf 918828887084204072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 9150621006130030886998) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906513073) (lf 7010429357724455305228) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695883) (lf 7114063883) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 7527091331768779194412) (lf 1499315) (lf 1499315)) (node (lf 119311307530437) (lf 1130493676490096662) (lf 119311307530437) (lf 119311307530437)) (node (lf 761917) (lf 972865490375082004) (lf 761917) (lf 761917))) (node (node (lf 117659959222418) (lf 94562295316504) (lf 117659959222418) (lf 117659959222418)) (node (lf 516151) (lf 900819988146356278) (lf 516151) (lf 516151)) (node (lf 52232909840411) (lf 1130534359763107882) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 909815095994433562) (lf 3211559) (lf 3211559))) (node (node (lf 88521290514576) (lf 819740897712603164) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503843529) (lf 8412634141893413404744) (lf 15503843529) (lf 15503843529)) (node (lf 129757741858980) (lf 882793497022201864) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391835) (lf 7010555471708161441828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79791760605864921497911300) (lf 85766202163211) (lf 972881980096708670) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 100062672109608) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1130480481410842632) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 828747003226963980) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 963886877818667092) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 7527172396562072010796) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788950) (lf 1130507970409906202) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2105593) (lf 7969849205141493235732) (lf 2105593) (lf 2105593))) (node (node (lf 87421711769747) (lf 1026920777309929496) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 8486466144289054965814) (lf 5033730115) (lf 5033730115)) (node (lf 6241820701) (lf 1130525565012131902) (lf 6241820701) (lf 6241820701)) (node (lf 3309873) (lf 747687708834709540) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 774704903854850076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 109958277054536) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7010510420318724866056) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 7010555472807673069606) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 1071947978162110502) (lf 548899)) (node (lf 88859811120685952419553286) (lf 7896107269240841109532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 1117004865827717196) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355938164705535475786) (lf 7231979435594699227144) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 42333143965709) (lf 9328869416) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468971) (lf 112156226453544) (lf 7449468971) (lf 7449468971)) (node (lf 5436448785) (lf 1130485979237498892) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 7969759128750899150860) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1117019160754192486) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 963864884297777196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120901719) (lf 138003608764510) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 6493992586751244533782) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682637) (lf 954875276826345496) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 963882476215304256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122609909481630) (lf 6272523563778688778248) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260741) (lf 111063023747146) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2483101701) (lf 3473789) (lf 855785096081817648) (lf 2483101701)) (node (lf 57727649128485) (lf 963856088204754972) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551710789) (lf 1026937270387376212) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 8191327221019652587528) (lf 1957999) (lf 1957999))) (node (node (lf 647185) (lf 900819990360948790) (lf 647185) (lf 647185)) (node (lf 35737416622121) (lf 125351037190184) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134467) (lf 1130485979774369812) (lf 14430134467) (lf 14430134467)) (node (lf 1693419988264583256) (lf 972854492306014220) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238650343447) (lf 100059182333976) (lf 30238650343447) (lf 30238650343447)) (node (lf 499757) (lf 963870381587300406) (lf 499757) (lf 499757)) (node (lf 119311441764553) (lf 1130522264866586662) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522841) (lf 7674728322658879438870) (lf 3522841) (lf 3522841))) (node (node (lf 12819112095) (lf 117654858416152) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289221) (lf 1117010363385823296) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 7010438362724686807048) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 1071975469308297304) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 109960491499544) (lf 114361558171728) (lf 13221798021)) (node (lf 95668988559498) (lf 1026915279751708712) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301381) (lf 1117018059967332442) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723101360) (lf 7969660049559096819724) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 927837191354318986) (lf 963880280748900424) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388627) (lf 8486322023603420708908) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1130507970141470742) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 6494001592850987663380) (lf 2056413) (lf 2056413))) (node (node (lf 48929945346069) (lf 963864884028997656) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819284142) (lf 8412634131997808754742) (lf 12819284142) (lf 12819284142)) (node (lf 12765570287955624935450) (lf 972874284387729456) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326247) (lf 828753601236353050) (lf 3326247) (lf 3326247))) (node (node (lf 2617548835) (lf 954848888546983964) (lf 2617548835) (lf 2617548835)) (node (lf 15503909071) (lf 7896161336625625464904) (lf 15503909071) (lf 15503909071)) (node (lf 1892455) (lf 1071944681372106760) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 855785095276511268) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9664798852) (lf 954848892238331932) (lf 909834883848290372) (lf 9664798852)) (node (lf 130303739125901) (lf 116553870213160) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 137999447818248) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 8781343810401557757964) (lf 2023635) (lf 2023635))) (node (node (lf 14027071633) (lf 1035944469373550603) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 8486403088396713525292) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577667287) (lf 1130525562596212762) (lf 16577667287) (lf 16577667287)) (node (lf 3252619) (lf 7969876226739257507860) (lf 3252619) (lf 3252619))) (node (node (lf 85772310036618) (lf 112155286831128) (lf 85772310036618) (lf 85772310036618)) (node (lf 13624713411) (lf 100062672404534) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1130517869235929162) (lf 14832738461) (lf 14832738461)) (node (lf 3473719) (lf 999889287967916068) (lf 3473719) (lf 3473719))) (node (node (lf 10773348921001831055364) (lf 9150359765465805717532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333745161) (lf 9150611991234194735176) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 747672311913824264) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424615) (lf 855785095410728998) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 855785095679164458) (lf 1335429)) (node (lf 100067236438178) (lf 900805694495195164) (lf 100067236438178) (lf 100067236438178)) (node (lf 99740291179273090748661770) (lf 1035940071595622476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 855758702970912776) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 136347495235591) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1117004865827602472) (lf 11879702699) (lf 11879702699)) (node (lf 14027432137) (lf 1130493675819008012) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 792710507210866700) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182728842672787832836) (lf 819740897712504856) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16644513974) (lf 1035922479141044268) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882073) (lf 1130496975964553252) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 7969741119849947774998) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 1035940071326973976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111478853827) (lf 112157300195392) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585318752055656528) (lf 7674476113383164837896) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3457353) (lf 12349341800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 972874283515314224) (lf 4630618117)) (node (lf 1400875) (lf 1116978477548650524) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1026938369496268886) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 5534689831825006821388) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 1026920779927552054) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 1035953265466703912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995625029) (lf 1130496974890811412) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956054201) (lf 7010438369321756573716) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84023517546404981246148614) (lf 116553870016536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 100062672191542) (lf 4094009373) (lf 4094009373)) (node (lf 1117012018962530504) (lf 1130500274902138922) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326235) (lf 972859989864153110) (lf 3326235) (lf 3326235))) (node (node (lf 14966579355) (lf 7114276888) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 136347495645248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139018789) (lf 7231817306008113594376) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 7969741127546529169444) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 125353654517784) (lf 7674728344649111994430) (lf 319495)) (node (lf 24741897609229) (lf 100059853537320) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1035953265735155812) (lf 121509793800333) (lf 121509793800333)) (node (lf 974965) (lf 6051207673089068548108) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 954875276826345479) (lf 5435957261) (lf 5435957261)) (node (lf 12416491669) (lf 918828887084367916) (lf 12416491669) (lf 12416491669)) (node (lf 990910679573217428) (lf 137998776467478) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140754267504860) (lf 7969741118750436147220) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1261056275853262856) (lf 94565113888792) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015575691422) (lf 7896161326730020814902) (lf 105015575691422) (lf 105015575691422)) (node (lf 761947) (lf 138001461477438) (lf 761947) (lf 761947)) (node (lf 3326251) (lf 8781415875692177211418) (lf 3326251) (lf 3326251))) (node (node (lf 11476967587) (lf 1035913683047612444) (lf 11476967587) (lf 11476967587)) (node (lf 126458200178888) (lf 9150539933640156676168) (lf 126458200178888) (lf 126458200178888)) (node (lf 13208400242012188368994) (lf 828752500516749320) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3440993) (lf 7969903257133114802212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13422952585) (lf 1026906486276390940) (lf 8781587035567761784900) (lf 13422952585)) (node (lf 792728653582860428) (lf 126450682822696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712335) (lf 1130500272620437512) (lf 1712335) (lf 1712335)) (node (lf 2056371) (lf 101165808320524) (lf 2056371) (lf 2056371))) (node (node (lf 1543675923) (lf 1035945568885194763) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 7896125292435443646508) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631447) (lf 137999850668070) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 720660612841160726) (lf 3514795) (lf 3514795))) (node (node (lf 10478164980977407000588) (lf 125351036977176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1728707) (lf 9150611981338590085174) (lf 1728707) (lf 1728707)) (node (lf 778331) (lf 1130534361910591562) (lf 778331) (lf 778331)) (node (lf 3473723) (lf 855775199403425830) (lf 3473723) (lf 3473723))) (node (node (lf 15369281699) (lf 819740900128636956) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 954875277229064268) (lf 14027399365) (lf 14027399365)) (node (lf 57731273269289) (lf 8781415865796572561416) (lf 57731273269289) (lf 57731273269289)) (node (lf 3309929) (lf 972878685722574886) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 8191210143922015158310) (lf 155653)) (node (lf 1026915284114751620) (lf 963856087936139292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 963882476483821644) (lf 14564270217) (lf 14564270217)) (node (lf 13282128667113555558440) (lf 792708308187611144) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 352267) (lf 94560953106443) (lf 8191327257303536304202) (lf 352267)) (node (lf 1433647) (lf 963880277192015912) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1130517864806744072) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 7010501415318493364236) (lf 991349) (lf 991349))) (node (node (lf 12013707411) (lf 9329000538) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 9150503889449974857772) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 16845832352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 101165808402454) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397525) (lf 954873077803057176) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505150531) (lf 963880277192015936) (lf 55530505150531) (lf 55530505150531)) (node (lf 6376087631) (lf 138003205652568) (lf 6376087631) (lf 6376087631)) (node (lf 3408193) (lf 972870988738527274) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3539321) (lf 7969849217236121141290) (lf 1335443)) (node (lf 26940786663461) (lf 8486421093999130017820) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263389532298) (lf 8486466160781729382484) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315497005) (lf 882780300735184904) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552966797) (lf 954857688331354156) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 116555346772008) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1130507969470382092) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 7453340366678639755276) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408787) (lf 963856087935844376) (lf 14295408787) (lf 14295408787)) (node (lf 4228210715) (lf 9150611975841031946284) (lf 4228210715) (lf 4228210715)) (node (lf 48933972287513) (lf 1130534359360454692) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 792716004769005590) (lf 3162391) (lf 3162391))) (node (node (lf 4228112411) (lf 1026937269984591896) (lf 4228112411) (lf 4228112411)) (node (lf 117111747322053) (lf 1035944469373550656) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 828743704423596040) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 999903581619077182) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 972881985465417790) (lf 11074084997)) (node (lf 7181000739) (lf 819749693805658152) (lf 7181000739) (lf 7181000739)) (node (lf 100344827939109294114897932) (lf 1026938369899003990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936145) (lf 6272559594774731063308) (lf 17248936145) (lf 17248936145))) (node (node (lf 1695889) (lf 125351036977163) (lf 1695889) (lf 1695889)) (node (lf 97318457409680) (lf 136347495776296) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974726246480931749908) (lf 1130534358286712852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200232120) (lf 101165808386068) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 118209782210711) (lf 7113867288) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 900819987072614454) (lf 4362592303) (lf 4362592303)) (node (lf 136354006204616) (lf 1130522265135022122) (lf 136354006204616) (lf 136354006204616)) (node (lf 3522845) (lf 101165808435226) (lf 3522845) (lf 3522845))) (node (node (lf 88521290514576) (lf 1117019159478976536) (lf 88521290514576) (lf 88521290514576)) (node (lf 14430052547) (lf 1117019159478976576) (lf 14430052547) (lf 14430052547)) (node (lf 107598678076773038304034852) (lf 792721504474628104) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3490135) (lf 7969759141945038684196) (lf 3490135) (lf 3490135)))) (node (node (node (lf 40134926082057) (lf 85771235426332) (lf 8191291221909447508030) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 100061598367784) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132620) (lf 16845635701) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7674521151578461880332) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 1035940071326973963) (lf 10805715085) (lf 10805715085)) (node (lf 12349374612) (lf 1035922479140831276) (lf 12349374612) (lf 12349374612)) (node (lf 52232775720983) (lf 1130496975293464602) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652350) (lf 855785094202769428) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6107144219) (lf 954863182198259736) (lf 6107144219) (lf 6107144219)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 761933) (lf 1130514569895690302) (lf 761933) (lf 761933)) (node (lf 3522861) (lf 882790196339834906) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 9150548940839411433544) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 8781388844198808289288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 828755801064947750) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 936839988938145830) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1116978477548437532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 1026932871938129996) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930564976683) (lf 936849886690279432) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1400971) (lf 9328656424) (lf 1071971067906293840) (lf 1400971)) (node (lf 7449485359) (lf 109958276907048) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1130534357481406472) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 747674510937079820) (lf 991351) (lf 991351))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8486457131592242069548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 138002669240400) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 87970997403670) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 1035937872303685656) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 109958276907072) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967029918) (lf 5460866824533992112136) (lf 14967029918) (lf 14967029918)) (node (lf 3547567) (lf 96767761514544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3391869) (lf 936842187961401386) (lf 1089541)) (node (lf 57727649128487) (lf 8412670146501176623132) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140427) (lf 116555346821204) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 7969930263337716285448) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582794) (lf 1116987274916986924) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 1035945568885194792) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1130525561656688652) (lf 14430150867) (lf 14430150867)) (node (lf 2039929) (lf 8191264172823892541452) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 85769020735512) (lf 14295408773) (lf 14295408773)) (node (lf 1414164371881672730) (lf 900819985864589366) (lf 1414164371881672730) (lf 1414164371881672730)) (node (lf 8120901657) (lf 1130507971215212582) (lf 8120901657) (lf 8120901657)) (node (lf 3293463) (lf 7969849206241004863510) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 117653784674328) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853765) (lf 1026938369496236096) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789635) (lf 6124994647185017716744) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 114359947558992) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 100064886702104) (lf 107764488405060) (lf 13221601413)) (node (lf 783720904639398026) (lf 954857684640038952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 1117010363385987158) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248690353) (lf 7231790286609372577804) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433759) (lf 9329000512) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 7822239236948668891180) (lf 1466531) (lf 1466531)) (node (lf 119311307530389) (lf 1130494776001740822) (lf 119311307530389) (lf 119311307530389)) (node (lf 1711431637323710524) (lf 87970863185940) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 117659959279767) (lf 900814488306286616) (lf 117659959279767) (lf 117659959279767)) (node (lf 516127) (lf 9150485880549023481910) (lf 516127) (lf 516127)) (node (lf 50033349713947) (lf 1130507971886301232) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227943) (lf 972865490777735194) (lf 3227943) (lf 3227943))) (node (node (lf 10805821584) (lf 85766202261532) (lf 10805821584) (lf 10805821584)) (node (lf 15503909065) (lf 8486421118188385828936) (lf 15503909065) (lf 15503909065)) (node (lf 125909249589412) (lf 972865489569775624) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440987) (lf 7969786163542802956324) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605869319544422404) (lf 85771235622940) (lf 999903577860980798) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 1116992771199516712) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1130484879457419272) (lf 5436465227) (lf 5436465227)) (node (lf 13651122103079349665842) (lf 7010456379322219577356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456905) (lf 116554273030155) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 7822320301741961707564) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384979) (lf 1130514567479771162) (lf 14564384979) (lf 14564384979)) (node (lf 3187075) (lf 8191210134026410508308) (lf 3187075) (lf 3187075))) (node (node (lf 711654513434574986) (lf 1035927976698888216) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570650179) (lf 963870382929657910) (lf 5570650179) (lf 5570650179)) (node (lf 6241755165) (lf 138001460822078) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 792723705108496420) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 8412490002516081475612) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 1117002666804461640) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781927) (lf 7674593206973476683784) (lf 16577781927) (lf 16577781927)) (node (lf 3539301) (lf 7969786164642314584102) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 7010555475006696325162) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 900805693421453340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8486529206778466173004) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475754) (lf 7674701293364533772296) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 42334217805837) (lf 126450682626059) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 1026932871938015272) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 1130488178260787212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974951) (lf 765688909446594572) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 136348770959466) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8486466138791496826924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401625) (lf 16845635688) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 6494001593950499291158) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 963882476215304216) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 112156226453568) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376104025) (lf 6493884492663606050824) (lf 6376104025) (lf 6376104025)) (node (lf 3342661) (lf 114361558630480) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3506557) (lf 972878686393663536) (lf 4630585349)) (node (lf 57727112224777) (lf 8486466129995403804700) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 9150611997831264501844) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 972852293282758664) (lf 7449960551) (lf 7449960551))) (node (node (lf 253963) (lf 918834388870463542) (lf 253963) (lf 253963)) (node (lf 35737416605737) (lf 126450683035688) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 1130488178797658132) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988130267224) (lf 999876090070286348) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 47832447000599) (lf 4295295000) (lf 47832447000599) (lf 47832447000599)) (node (lf 499741) (lf 100061598449718) (lf 499741) (lf 499741)) (node (lf 136903762043093) (lf 1130525563401519142) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 7969876227838769135638) (lf 3195163) (lf 3195163))) (node (node (lf 14966595743) (lf 1117010363385823256) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 125351037190208) (lf 125907840311429) (lf 125907840311429)) (node (lf 1035953273856082082) (lf 7674521149379438624776) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375445) (lf 122056528953438) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7231862348606289805445) (lf 112159514787864) (lf 118759604682840) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 126450951569498) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153052362329948336) (lf 8191020978444014092300) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1187857) (lf 109960491647048) (lf 1187857) (lf 1187857)) (node (lf 12416606373) (lf 819749697295401004) (lf 12416606373) (lf 12416606373)) (node (lf 119311307415701) (lf 1130514567211335702) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105581) (lf 828753600833699860) (lf 2105581) (lf 2105581))) (node (node (lf 48929945346057) (lf 94564040146968) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819284126) (lf 8486421108292781178934) (lf 12819284126) (lf 12819284126)) (node (lf 12765561280206010400794) (lf 1130525564072607792) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3457321) (lf 828755800259641370) (lf 3457321) (lf 3457321))) (node (node (lf 2885984291) (lf 963856087935942684) (lf 2885984291) (lf 2885984291)) (node (lf 117661570236610) (lf 8412670170690432434248) (lf 117661570236610) (lf 117661570236610)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 101166076461092) (lf 3318163) (lf 3318163)))) (node (node (node (lf 109960827576452) (lf 963856091493089308) (lf 7969930296323065118788) (lf 109960827576452)) (node (lf 97318390243469) (lf 117653516058664) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1130493675550572552) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 738678309214519308) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 116557561544788) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 900814490588217388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384919) (lf 137999044902938) (lf 14564384919) (lf 14564384919)) (node (lf 3293443) (lf 7674755343157132083220) (lf 3293443) (lf 3293443))) (node (node (lf 86871821664394) (lf 116553870213144) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161584323) (lf 1116992771199811638) (lf 14161584323) (lf 14161584323)) (node (lf 121510263619740) (lf 1130522267282505802) (lf 121510263619740) (lf 121510263619740)) (node (lf 3522871) (lf 90170691747876) (lf 3522871) (lf 3522871))) (node (node (lf 10773348923201055662084) (lf 819740898383806492) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12101460473106039078920) (lf 1035937872572366920) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 57731273498665) (lf 8781397851398063046664) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457383) (lf 882806693175001126) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 909828291207708714) (lf 1597573)) (node (lf 126455515504802) (lf 9150485866255372320796) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291233317385855918090) (lf 9150621000632472748108) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 7453367386077380771848) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479126669) (lf 136348770959400) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 963886874261880872) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 1130494775330652172) (lf 14027432081) (lf 14027432081)) (node (lf 7986798647) (lf 855785093665898508) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980732527781374738436) (lf 85766202163224) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228358187) (lf 94565114265644) (lf 4228358187) (lf 4228358187)) (node (lf 5973385289) (lf 1130507971080994852) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 747680008495218710) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 112157300195352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 1117004865827602496) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520355475544) (lf 630578721601978376) (lf 193520355475544) (lf 193520355475544)) (node (lf 3490121) (lf 882809991307231294) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 1071953475720249392) (lf 4630683653)) (node (lf 58827026571307) (lf 1026906484061798428) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939109294114947140) (lf 1035945568885227606) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 5682263784414951669772) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 100064887128118) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 125351439925288) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 46734814781461) (lf 1130500273425743892) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477912) (lf 738678309751390228) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84023517546408279848181766) (lf 117653515862040) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 1116992771199598646) (lf 1564735) (lf 1564735)) (node (lf 119311374647496) (lf 855777395541000234) (lf 119311374647496) (lf 119311374647496)) (node (lf 3375389) (lf 999881587628425238) (lf 3375389) (lf 3375389))) (node (node (lf 12819095703) (lf 136347495645208) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 1035953265466703936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 7674539163777948139528) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 8191102056431446442020) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122313) (lf 126450682494987) (lf 7969876249829001691198) (lf 1122313)) (node (lf 59926403964965) (lf 900819985864507432) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 9150621013826612281444) (lf 130305886822541) (lf 130305886822541)) (node (lf 958563) (lf 6272568601973985820684) (lf 958563) (lf 958563))) (node (node (lf 3288473609) (lf 954875280517398604) (lf 3288473609) (lf 3288473609)) (node (lf 12349489316) (lf 954857684640202796) (lf 12349489316) (lf 12349489316)) (node (lf 972894631594852500) (lf 1130534358420930582) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7986864223) (lf 747678908983590932) (lf 7986864223) (lf 7986864223))) (node (node (lf 1261056275853246472) (lf 1116987273641295896) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356260913) (lf 954863182601158710) (lf 35738356260913) (lf 35738356260913)) (node (lf 6241869909) (lf 138003608961118) (lf 6241869909) (lf 6241869909)) (node (lf 3375405) (lf 909828290133966874) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 85769020833820) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178882) (lf 963880277460566088) (lf 126458200178882) (lf 126458200178882)) (node (lf 108203214782563847118798886) (lf 7010501413119470108680) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490145) (lf 936838889426518052) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109960827576452) (lf 1035913683047514123) (lf 972885278631592004) (lf 109960827576452)) (node (lf 1062946280693907620) (lf 7114063912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 138001058430984) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 855771899526365196) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1035945571368353878) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 918828888023990316) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134423) (lf 138000119103530) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 6272586621870053474326) (lf 3547567) (lf 3547567))) (node (node (lf 10478164998020038606868) (lf 126450682822680) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1859779) (lf 1035927976967716918) (lf 1859779) (lf 1859779)) (node (lf 778327) (lf 1130525566220091472) (lf 778327) (lf 778327)) (node (lf 3506491) (lf 972868789715271718) (lf 3506491) (lf 3506491))) (node (node (lf 11611185285) (lf 8412535038512355262492) (lf 11611185285) (lf 11611185285)) (node (lf 14564270277) (lf 8412670172889455689804) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 828759097586614280) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 855775195645329446) (lf 286725)) (node (lf 1368103) (lf 85767947288604) (lf 1368103) (lf 1368103)) (node (lf 119311039013061) (lf 8486466156383682871372) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196222757367775272) (lf 8781442887394336833544) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 614411) (lf 94567328481320) (lf 972888577166475338) (lf 614411)) (node (lf 3288719403) (lf 109957203165224) (lf 3288719403) (lf 3288719403)) (node (lf 1827023) (lf 1130522262853320712) (lf 1827023) (lf 1827023)) (node (lf 958565) (lf 7969732107153134878732) (lf 958565) (lf 958565))) (node (node (lf 14161191059) (lf 136348770959450) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 7896161321232462676012) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 104464343015486) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 855771900197453846) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397517) (lf 963880277192015896) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 109957203165248) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087583) (lf 138003608305758) (lf 6376087583) (lf 6376087583)) (node (lf 3440961) (lf 101166882226224) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3187075) (lf 7969876238833885413418) (lf 1597587)) (node (lf 22542605918217) (lf 918820093004709916) (lf 22542605918217) (lf 22542605918217)) (node (lf 113263322349706) (lf 9150548947436481200212) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941733) (lf 7674755336560062316552) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 94567328858156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1117009263874179112) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 16577781975) (lf 855760901994168332) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 85767946993688) (lf 10537312389) (lf 10537312389)) (node (lf 3422904347) (lf 1035922479409578028) (lf 3422904347) (lf 3422904347)) (node (lf 66526426865689) (lf 1130496976098770982) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 855785094336987158) (lf 3211543) (lf 3211543))) (node (node (lf 6375596059) (lf 1035944469373550616) (lf 6375596059) (lf 6375596059)) (node (lf 125907840344261) (lf 116555346772032) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 7010429355525432049672) (lf 7181475939) (lf 7181475939)) (node (lf 3440973) (lf 104464342908990) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13221568645) (lf 85771235328024) (lf 104465953521726) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 94562295316520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 9150611998930776129622) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936113) (lf 6493920523659648335884) (lf 17248936113) (lf 17248936113))) (node (node (lf 1302667) (lf 125353654517824) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 819749694476828716) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1130488178931875862) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 893021) (lf 855771900063236116) (lf 893021) (lf 893021))) (node (node (lf 100066162565266) (lf 136347495235608) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592287) (lf 8412616117599299239990) (lf 4362592287) (lf 4362592287)) (node (lf 51133398278171) (lf 1130525563669954602) (lf 51133398278171) (lf 51133398278171)) (node (lf 3195173) (lf 855771900465889306) (lf 3195173) (lf 3195173))) (node (node (lf 88521290514576) (lf 136347495776280) (lf 88521290514576) (lf 88521290514576)) (node (lf 15503794371) (lf 136347495776320) (lf 15503794371) (lf 15503794371)) (node (lf 125909316706469) (lf 101165808287752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277145) (lf 765702103586127908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79790579942186610048679940) (lf 774704907143184412) (lf 936853183077679166) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651596) (lf 1026920777309929512) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 138001460928574) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 720660612170072076) (lf 811091) (lf 811091))) (node (node (lf 11879456909) (lf 112159515033676) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 94565114052652) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822162) (lf 1130500273828397082) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 210014640521278) (lf 972878684514615316) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6107160603) (lf 963870381587218456) (lf 6107160603) (lf 6107160603)) (node (lf 175926223011888) (lf 963870381855916086) (lf 175926223011888) (lf 175926223011888)) (node (lf 761885) (lf 1130517868430622782) (lf 761885) (lf 761885)) (node (lf 3178801) (lf 936833391868379162) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 1026930672914874440) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007335) (lf 6494001586253917896712) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 7453250308979743342630) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 8191327237512327004198) (lf 286739)) (node (lf 88859811084653856798556166) (lf 7527172387765978988572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972891882211803272) (lf 1035940071327088716) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076801099) (lf 972878683709308936) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1663115) (lf 109960491499560) (lf 999917871512141912) (lf 1663115)) (node (lf 3154468903) (lf 1117002666804314152) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 666609718516678668) (lf 5436465229) (lf 5436465229)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013756563) (lf 126450951569419) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 954857686116761644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 118757994176600) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 1071944682311630870) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 109958276907032) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505150469) (lf 1117002666804314176) (lf 55530505150469) (lf 55530505150469)) (node (lf 14966964382) (lf 720652915320127496) (lf 14966964382) (lf 14966964382)) (node (lf 3195205) (lf 104465953980478) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3416479) (lf 972870984980430890) (lf 872488965)) (node (lf 57727112241161) (lf 954848890023739420) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 1117009263874228308) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 8191291192222633558024) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 100059853537291) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 117654858416168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 137998105378828) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 936825695286984716) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 954848892909928580) (lf 1116978477548142616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414163271698956314) (lf 918834384642506806) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 66526426767385) (lf 1130514568285077542) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424537) (lf 8191210135125922136086) (lf 3424537) (lf 3424537))) (node (node (lf 10805829787) (lf 1026938369496236056) (lf 10805829787) (lf 10805829787)) (node (lf 125907571875973) (lf 1035945568885194816) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 6493929528659879837704) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 999917875270238296) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 4295163915) (lf 972888582535184458) (lf 11074183301)) (node (lf 95669055742090) (lf 963864884028997672) (lf 95669055742090) (lf 95669055742090)) (node (lf 112713566560397) (lf 1035953265466703962) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753462198480) (lf 7453151215494289850380) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1695903) (lf 136347495432203) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 819749696221659180) (lf 1466515) (lf 1466515)) (node (lf 121510330785941) (lf 1130496975025029142) (lf 121510330785941) (lf 121510330785941)) (node (lf 2105595) (lf 6272631656766815633428) (lf 2105595) (lf 2105595))) (node (node (lf 963870386419851410) (lf 918828887084204056) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309039) (lf 7822338321638029361206) (lf 4228309039) (lf 4228309039)) (node (lf 12765570287955625001034) (lf 1130514568956166192) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260711) (lf 999887088542007322) (lf 3260711) (lf 3260711))) (node (node (lf 10805805200) (lf 900805692213231644) (lf 10805805200) (lf 10805805200)) (node (lf 14430101699) (lf 918844282260521032) (lf 14430101699) (lf 14430101699)) (node (lf 1062975421309026468) (lf 999887087334047752) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473755) (lf 792723701350400036) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605869320014209030) (lf 900805696709787676) (lf 7674755369545411149892) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 109955995140136) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1130485978969063432) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 116557561413716) (lf 14026940553) (lf 14026940553)) (node (lf 65424633159703) (lf 7896107278036934131756) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1130517866014703642) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7453367392674450538516) (lf 3195139) (lf 3195139))) (node (node (lf 711654513434574986) (lf 100062672109592) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644392003) (lf 1026920777310224438) (lf 6644392003) (lf 6644392003)) (node (lf 14832804045) (lf 1130534361105285182) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 101166076919844) (lf 3408183) (lf 3408183))) (node (node (lf 24741763391493) (lf 8486276978811053899804) (lf 24741763391493) (lf 24741763391493)) (node (lf 48933703852041) (lf 8486529204579442917448) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720846502) (lf 7969741112153366380552) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359079) (lf 8191147093527231856678) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 7969786166841337839658) (lf 1138821)) (node (lf 127005875298467) (lf 8412616103305648078876) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 1026932872340865100) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355929156955920744490) (lf 7969849198544423469064) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 80999653353768227677749252) (lf 7113867275) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1035940071326973992) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 87970326421516) (lf 14027448525) (lf 14027448525)) (node (lf 974935) (lf 7010555458514021908492) (lf 974935) (lf 974935))) (node (node (lf 15944596496403) (lf 85764591550488) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 9150548925446248644652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 138004682506350) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 828753600967917590) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 112156226453528) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115943860034904068) (lf 1026932871938015296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6376071249) (lf 7231754255613330292744) (lf 6376071249) (lf 6376071249)) (node (lf 3408201) (lf 118759605141592) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1409392645) (lf 3539325) (lf 101166881767472) (lf 1409392645)) (node (lf 57727649128457) (lf 1026906483659063324) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 999873891047030792) (lf 7449960527) (lf 7449960527))) (node (node (lf 385035) (lf 100061598367755) (lf 385035) (lf 385035)) (node (lf 26941055115281) (lf 7114276904) (lf 26941055115281) (lf 26941055115281)) (node (lf 963886882651390098) (lf 137999447916564) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 141303956299961) (lf 720658413683654676) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84022336846697872777953286) (lf 109955994943512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575917) (lf 1026920777310011446) (lf 4362575917) (lf 4362575917)) (node (lf 136903762043081) (lf 137999850209318) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277083) (lf 7674755344256643710998) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 125351037190168) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 126450683035712) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 675614717875765256) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 6494001601647080685604) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 116557561364504) (lf 122058139566174) (lf 73735)) (node (lf 26941055131685) (lf 94565113888808) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1117019159478976602) (lf 121510062301325) (lf 121510062301325)) (node (lf 140753461969072) (lf 666609717644263436) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1140957193) (lf 1026930675532202056) (lf 1140957193) (lf 1140957193)) (node (lf 12416606357) (lf 9150404810258172526636) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 1130517865746268182) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 7010510426915794632724) (lf 2105565) (lf 2105565))) (node (node (lf 48929945329673) (lf 1026915279751708696) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819218590) (lf 918834386655871030) (lf 12819218590) (lf 12819218590)) (node (lf 12765570287405265141786) (lf 138000521297968) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522857) (lf 7010528444612839030810) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 85767947091996) (lf 2886000675) (lf 2886000675)) (node (lf 126457663258818) (lf 8486457146985404858440) (lf 126457663258818) (lf 126457663258818)) (node (lf 61029808365607) (lf 6272631650169745866760) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375457) (lf 7969849213937586257956) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960827576452) (lf 85767946993675) (lf 8191291225207982391364) (lf 109960827576452)) (node (lf 130304007577741) (lf 6040322088) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1130494775062216712) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 747685508469276684) (lf 2056419) (lf 2056419))) (node (node (lf 7674638256168252833928) (lf 1117009265149542484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 9150485875051465343020) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804250415255) (lf 1130534358689366042) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 972858890352525332) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 117653516058648) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1130525565817438282) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 792724804620124198) (lf 3359035) (lf 3359035))) (node (node (lf 11611185315) (lf 7379517370382741323804) (lf 11611185315) (lf 11611185315)) (node (lf 12101532535098123517960) (lf 9150620998433449492552) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 66527500755017) (lf 6494019600652427411464) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539303) (lf 909828290939273254) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 972878685991010346) (lf 1204363)) (node (lf 126456052375714) (lf 7822338307344378200092) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385788735498) (lf 1117004865827848268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 7674728314962298044424) (lf 7315742765) (lf 7315742765))) (node (node (lf 95118293049477) (lf 94562295316491) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 116554273030184) (lf 12819243183) (lf 12819243183)) (node (lf 14027399313) (lf 1130496974353940492) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 909828289194442764) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981044251920580612) (lf 900805692213133336) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4228358171) (lf 1116987273641672748) (lf 4228358171) (lf 4228358171)) (node (lf 8120901717) (lf 1130514568150859812) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 6494019608349008805910) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 1117004865827602456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 963886874261880896) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520355475536) (lf 720657313366704136) (lf 193520355475536) (lf 193520355475536)) (node (lf 3162443) (lf 909831589071503422) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 882809992917844030) (lf 4630814725)) (node (lf 58826892337187) (lf 9150611967044938924060) (lf 58826892337187) (lf 58826892337187)) (node (lf 100344237589254090412032012) (lf 117654858448982) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407076245678) (lf 720657313635139596) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187979) (lf 116553870213131) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 1117018059967332392) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972254741) (lf 1130507970007253012) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477880) (lf 747685509006147604) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84023517546408279781031942) (lf 6040125464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362592311) (lf 7527172402059630149686) (lf 4362592311) (lf 4362592311)) (node (lf 136354006221012) (lf 1130507971483648042) (lf 136354006221012) (lf 136354006221012)) (node (lf 3391773) (lf 738678310154043418) (lf 3391773) (lf 3391773))) (node (node (lf 14966579351) (lf 1035953265466703896) (lf 14966579351) (lf 14966579351)) (node (lf 8412670170696942895236) (lf 125351439925312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076773038304280612) (lf 693629116385280008) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 747687705076613156) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13745036271621) (lf 9329000472) (lf 8191237178713918963774) (lf 13745036271621)) (node (lf 59926403964941) (lf 918834384642424872) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 1117018059967381604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958547) (lf 6493929530858903093260) (lf 958547) (lf 958547))) (node (node (lf 5435957257) (lf 112156226453515) (lf 5435957257) (lf 5435957257)) (node (lf 12349489300) (lf 963864884029161516) (lf 12349489300) (lf 12349489300)) (node (lf 990909030104334484) (lf 137999447965722) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986864191) (lf 6494019607249497178132) (lf 7986864191) (lf 7986864191))) (node (node (lf 1269787) (lf 100059853537304) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 8412670160794827784246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869901) (lf 16845832296) (lf 6241869901) (lf 6241869901)) (node (lf 3391789) (lf 101165405372442) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 8412679177889687191624) (lf 1646665) (lf 1646665)) (node (lf 13208400238713586335782) (lf 7969732104954111623176) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3514795) (lf 8191327236412815376420) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 85771235967004) (lf 999906876395864132) (lf 1138699)) (node (lf 1062946280693907596) (lf 136347495432232) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 1130507969201946632) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 882793497290637324) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 125353654517850) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 8412634126500250615852) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716439) (lf 96767761621040) (lf 16577716439) (lf 16577716439)) (node (lf 3383707) (lf 738678309885607958) (lf 3383707) (lf 3383707))) (node (node (lf 10478164998020038606860) (lf 7114063896) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 14161633475) (lf 1116992771199942710) (lf 14161633475) (lf 14161633475)) (node (lf 778319) (lf 138002668781648) (lf 778319) (lf 778319)) (node (lf 3522875) (lf 91270203375654) (lf 3522875) (lf 3522875))) (node (node (lf 15369347237) (lf 900805692213428252) (lf 15369347237) (lf 15369347237)) (node (lf 13490495625) (lf 8486457149184428113996) (lf 13490495625) (lf 13490495625)) (node (lf 66527500738601) (lf 7010555456314998652936) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359083) (lf 101166210678822) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 7674728331454972461094) (lf 548869)) (node (lf 30239321546787) (lf 1026906483658850332) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455598217) (lf 963882477557563468) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757233557544) (lf 855785093397463048) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1155211) (lf 100059182333963) (lf 972891875701358672) (lf 1155211)) (node (lf 3288719399) (lf 1026930672914726952) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 1130525561388253192) (lf 1958095) (lf 1958095)) (node (lf 958549) (lf 738667311682322444) (lf 958549) (lf 958549))) (node (node (lf 10403111059) (lf 1035953265466703883) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 954857685043019820) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 138001461280830) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 882793497961725974) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682651) (lf 109957203165208) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 1026930672914726976) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967029966) (lf 1130534363252768862) (lf 14967029966) (lf 14967029966)) (node (lf 3506497) (lf 855780696961564720) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597603) (lf 3219847) (lf 909820590197129258) (lf 1597603)) (node (lf 57727112241189) (lf 9150503880653881835548) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 1026937269984641108) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 7969903241739952013320) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 1035922479140667403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 117653784674344) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1130517865075179532) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 7969876222341210996748) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1026906483658555416) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371881738282) (lf 9150620983040286703660) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8120901705) (lf 1130500274633703462) (lf 8120901705) (lf 8120901705)) (node (lf 3227927) (lf 972878684648833046) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 116555346771992) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342661) (lf 1117009263874179136) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181492323) (lf 666607518621007880) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 972885282389688388) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 9328459800) (lf 936856486981271620) (lf 10000375941)) (node (lf 96218878664867) (lf 900814488306286632) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301387) (lf 1035945569153761366) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040730801) (lf 828743704692031500) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433739) (lf 126450682822667) (lf 1433739) (lf 1433739)) (node (lf 450611) (lf 7379517379178834346028) (lf 450611) (lf 450611)) (node (lf 121510599237843) (lf 137999447932950) (lf 121510599237843) (lf 121510599237843)) (node (lf 892989) (lf 882793497827508244) (lf 892989) (lf 892989))) (node (node (lf 117658348609682) (lf 819749693805658136) (lf 117658348609682) (lf 117658348609682)) (node (lf 4228309039) (lf 8486403093894271664182) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 138000118644778) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162407) (lf 882793498230161434) (lf 3162407) (lf 3162407))) (node (node (lf 10805821596) (lf 774704900767809564) (lf 10805821596) (lf 10805821596)) (node (lf 14430101705) (lf 918844281186779208) (lf 14430101705) (lf 14430101705)) (node (lf 129757741859012) (lf 855771899257929736) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359067) (lf 828759099465662500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79791760533807327459983364) (lf 819740903416971292) (lf 8191327250706466537534) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 1035927976698888232) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 138003608412254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 6272586616372495335436) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1117004867103031372) (lf 14026940557) (lf 14026940557)) (node (lf 34638307680295) (lf 1116987273641459756) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 138001058578458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 210014103650366) (lf 101165002719252) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 85232590831888008332066826) (lf 100061598367768) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 8412679167994082541622) (lf 1597507) (lf 1597507)) (node (lf 6241820749) (lf 1130522266477199422) (lf 6241820749) (lf 6241820749)) (node (lf 3244337) (lf 972862188887408666) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 7822194192156302082076) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 1035937872303833160) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 828753600028393480) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 972868785957175334) (lf 548883)) (node (lf 88859811120682653817520134) (lf 7822320292945868685340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 112157300310092) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 101164197412872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 112159514787880) (lf 1071975465952804952) (lf 1155085)) (node (lf 4228243499) (lf 954875276826345512) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 1130484879725854732) (lf 5436448841) (lf 5436448841)) (node (lf 8121147479) (lf 7010528436916257636364) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 1117019159478976523) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 9150539918246993887276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 138003206111320) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 6272631657866327261206) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 1117002666804314136) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 954875276826345536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609909481630) (lf 6051162634893771505672) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227973) (lf 107764488863812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 999892582744703018) (lf 1409359877)) (node (lf 26940786647049) (lf 9150539909450900865052) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 8486529211176512684116) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 936823496263729160) (lf 15906480301) (lf 15906480301))) (node (node (lf 253969) (lf 100064886784054) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1117010363385823272) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 8191327223218675843084) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 94560953106456) (lf 1237015) (lf 1237015)) (node (lf 532541) (lf 954863182198341686) (lf 532541) (lf 532541)) (node (lf 103972048106303450790821912) (lf 1130517866820010022) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3490073) (lf 7453367393773962166294) (lf 3490073) (lf 3490073))) (node (node (lf 10805829783) (lf 1035945568885194776) (lf 10805829783) (lf 10805829783)) (node (lf 125908377247941) (lf 117654858416192) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 828744803935240200) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 118757994070104) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 9328656408) (lf 111063023288394) (lf 13221666949)) (node (lf 94569476931722) (lf 94564040146984) (lf 94569476931722) (lf 94569476931722)) (node (lf 130305886871693) (lf 125351439925338) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753462198448) (lf 7674512144379207122956) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1695919) (lf 136348770959424) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8412535047308448284716) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 1130500273559961622) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 6493992585651732906004) (lf 2056429) (lf 2056429))) (node (node (lf 13745439023113) (lf 954857684640038936) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 918834385582129206) (lf 105015575691422) (lf 105015575691422)) (node (lf 12765570287955625000986) (lf 1130517867491098672) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3309863) (lf 6272640667264605274138) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 918820090991149084) (lf 1335331) (lf 1335331)) (node (lf 15503909059) (lf 9150503904843137646664) (lf 15503909059) (lf 15503909059)) (node (lf 129757741613220) (lf 87970057879560) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490139) (lf 8781442902787499622436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110510650499205) (lf 918820095219302428) (lf 7969903274725300846660) (lf 110510650499205)) (node (lf 95119232770189) (lf 112155286831144) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1130488177992351752) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 8191048000041778364428) (lf 2023651) (lf 2023651))) (node (node (lf 11879587985) (lf 1026937272601968724) (lf 11879587985) (lf 11879587985)) (node (lf 11437260579116744491030) (lf 8412616112101741101100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967054551) (lf 1130522264061280282) (lf 14967054551) (lf 14967054551)) (node (lf 3219847) (lf 7674728321559367811092) (lf 3219847) (lf 3219847))) (node (node (lf 86871888846986) (lf 109955995140120) (lf 86871888846986) (lf 86871888846986)) (node (lf 1614019) (lf 1035927976699183158) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1130522266879852612) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 972867690203643940) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 774704904928591900) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874249) (lf 1026930673317609544) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 8191102041038283653128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408231) (lf 792724800862027814) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 792726999885283370) (lf 1204357)) (node (lf 127005875364007) (lf 8486403079600620503068) (lf 127005875364007) (lf 127005875364007)) (node (lf 99739700883462732043010058) (lf 9150611993433217990732) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8191210127429340741640) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 9329000488) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 112157300195368) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 137999447851020) (lf 14027448521) (lf 14027448521)) (node (lf 974903) (lf 7969786150348663422988) (lf 974903) (lf 974903))) (node (node (lf 46731190542357) (lf 774704900767711256) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622839) (lf 1026915279752085548) (lf 16711622839) (lf 16711622839)) (node (lf 48934106505241) (lf 1130494776941264932) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 7010510428015306260502) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084564) (lf 1026932871938015256) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713432342723) (lf 1035940071326974016) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241853521) (lf 7453115184498247565320) (lf 6241853521) (lf 6241853521)) (node (lf 3424585) (lf 122058140024926) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483134469) (lf 3359103) (lf 855780693203468336) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 1035913683048022044) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162573) (lf 1117009263874359380) (lf 59928820162573) (lf 59928820162573)) (node (lf 13503516619794991923246) (lf 1071931485487693832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 100064886997046) (lf 647199) (lf 647199)) (node (lf 35737416572945) (lf 136347495645224) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 136905775325369) (lf 828744804740546580) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517438318590189256710) (lf 112155286634520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575901) (lf 1035927976698970166) (lf 4362575901) (lf 4362575901)) (node (lf 136903762026697) (lf 1130534359494672422) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293467) (lf 936831192845123606) (lf 3293467) (lf 3293467))) (node (node (lf 12819095707) (lf 126450683035672) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172896167502018) (lf 7114276928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930430971941) (lf 720660611901636616) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424597) (lf 828753601907441700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 9328869400) (lf 130854232637544) (lf 188423)) (node (lf 26941055131661) (lf 1116987273641295912) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 136347495776346) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753327751344) (lf 8781316788803793485836) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 3288473613) (lf 1035937872303685643) (lf 3288473613) (lf 3288473613)) (node (lf 12013838485) (lf 900814488306450476) (lf 12013838485) (lf 12013838485)) (node (lf 990910679573217476) (lf 1130525562327777302) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941725) (lf 7453232284685629177876) (lf 1941725) (lf 1941725))) (node (node (lf 1261056275853262868) (lf 1035922479140667416) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015575691422) (lf 9150503894947532996662) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 1130534360165761072) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 8191120065332397817882) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 1026906483658653724) (lf 11208532131) (lf 11208532131)) (node (lf 126458200129730) (lf 954873079279550536) (lf 126458200129730) (lf 126458200129730)) (node (lf 65428391780391) (lf 6493992579054663139336) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408225) (lf 855774096133701668) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13422895236) (lf 85771235835932) (lf 936856481612562500) (lf 13422895236)) (node (lf 130303739076749) (lf 125351036977192) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1130496974085505032) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 765699906978791436) (lf 2056403) (lf 2056403))) (node (node (lf 1204243) (lf 117657073041494) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 7822338316140471222316) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038163) (lf 137999716450340) (lf 14967038163) (lf 14967038163)) (node (lf 3449251) (lf 999880488116797460) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 6040322072) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1026920777712959542) (lf 1663171) (lf 1663171)) (node (lf 6376087639) (lf 138002266128458) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 101166211137574) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 7822239228152575868956) (lf 125905692565667) (lf 125905692565667)) (node (lf 99135754527527676485861384) (lf 1117002666804592712) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500754985) (lf 7674611221371986198536) (lf 66527500754985) (lf 66527500754985)) (node (lf 3228009) (lf 936849888703545382) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 101166479114282) (lf 1335435)) (node (lf 126456052433063) (lf 918820091930968092) (lf 126456052433063) (lf 126456052433063)) (node (lf 927853687049044106) (lf 963886874530332756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693645) (lf 7969876220142187741192) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 900814492802809900) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 1026937269984591912) (lf 16040468655) (lf 16040468655)) (node (lf 941365585509941392) (lf 792710508083281932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130791) (lf 972878683977744396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 918820090991050776) (lf 10537312403) (lf 10537312403)) (node (lf 4093992987) (lf 8486529189186280128556) (lf 4093992987) (lf 4093992987)) (node (lf 5973385241) (lf 1130525563267301412) (lf 5973385241) (lf 5973385241)) (node (lf 3293455) (lf 7453250300183650320406) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 963886874261880856) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 116554273030208) (lf 125907840311491) (lf 125907840311491)) (node (lf 193520221225040) (lf 6124985639985762959368) (lf 193520221225040) (lf 193520221225040)) (node (lf 3195211) (lf 936853186835775550) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 909831590682116158) (lf 9463472261)) (node (lf 7181017131) (lf 9150620974244193681436) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947084) (lf 1117010363385856086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960209) (lf 6051198665889813790732) (lf 16040960209) (lf 16040960209))) (node (node (lf 1302673) (lf 116557561364544) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 126450951569448) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400632900) (lf 1130514567077117972) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153058410315055288) (lf 765699907515662356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100615985488019) (lf 125351036780568) (lf 100615985488019) (lf 100615985488019)) (node (lf 532543) (lf 7822320307239519846454) (lf 532543) (lf 532543)) (node (lf 1117012018962530504) (lf 1130514568553513002) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3440925) (lf 747685509408800794) (lf 3440925) (lf 3440925))) (node (node (lf 14966841503) (lf 1117018059967332376) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1117018059967332416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678058756990325784612) (lf 738678308946083848) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359063) (lf 8781397866791225835556) (lf 3359063) (lf 3359063)))) (node (node (node (lf 22541666230281) (lf 136347495104519) (lf 882809987549134910) (lf 22541666230281)) (node (lf 26941055082509) (lf 954863182198259752) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 1117019159479009382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958515) (lf 7231799293808627335180) (lf 958515) (lf 958515))) (node (node (lf 5436219409) (lf 112159514902604) (lf 5436219409) (lf 5436219409)) (node (lf 101167016476820) (lf 94564040310828) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573102740) (lf 1130493676758532122) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7449862207) (lf 7969786154746709934100) (lf 7449862207) (lf 7449862207))) (node (node (lf 50029859676187) (lf 900819985864507416) (lf 50029859676187) (lf 50029859676187)) (node (lf 1441187619047702576) (lf 8486457137089800208438) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241869853) (lf 138004682702958) (lf 6241869853) (lf 6241869853)) (node (lf 3440941) (lf 7453340374375221149722) (lf 3440941) (lf 3440941))) (node (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 8486466154184659615816) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012188368934) (lf 8191093033839028895752) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3539297) (lf 972867686445547556) (lf 3539297) (lf 3539297)))) (node (node (node (lf 106507) (lf 1116978478823964700) (lf 7969930299621600002122) (lf 106507)) (node (lf 1062944631225090188) (lf 918844280247222312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695947) (lf 1130511267736879112) (lf 1695947) (lf 1695947)) (node (lf 1728691) (lf 909815095054909452) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 126450683035659) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 8486421102795223040044) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038103) (lf 138000521756720) (lf 14967038103) (lf 14967038103)) (node (lf 3178761) (lf 747685509140365334) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663780156267462668) (lf 136347495432216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235375299) (lf 918844280247222336) (lf 15235375299) (lf 15235375299)) (node (lf 778271) (lf 1130534362313244752) (lf 778271) (lf 778271)) (node (lf 3350935) (lf 855777398426681386) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 918820090991345692) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335817) (lf 954875278302806092) (lf 14564335817) (lf 14564335817)) (node (lf 57731139051561) (lf 7969786148149640167432) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p39462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c28e5c47701a1472615391c903ae472c8c481b11a0547868ee80ba8ed31da405d51df902a1c9a8eec72723b7205438d47698e3a43c409a46f58dea1da28ecd0c90ca5475e8eb8cf1035233128ebc1a1034a335a8eac0810106338a8e9c0df01b6320a8e8cce3034233328bbc087031a45da8e7c8250e4545f603280bb22fa1bfa8e6c2a723970bec10c4735900e1cd28e4c67906a20bec16d51c794aa18cc52951c583be09428e1c3f90775470617d8350a3670a8c1aa46eb81761c6c378874b237d090612091b31aad090637582410d9e0abc13d82a3233e3452441c28700b202ec38d86f106a21d2c172820a8dd7220c37551bfa30646ee1728350a3130a9c1aa5187a3121d1a8bdd17b057235fc8ba9186a36b068409a4d5f854e0c42375c35105ca46d412082731aae46ec64580db00aa34541378d49050a459c1aa81c3054e063469b8cc30452460c01787470dd61bfc0328d5f029e0bf466d51bd830a468a8ddd1b5009246e68b38070a36f20943a351b5848246bc8d9d1a71a2946c64138732a35f1b3c13e828101160a8c8d65167817e459a8d6c1d904a146ae240858ca353209c38c51a78362469614e8354848309046af51a3811205ba8d0c6eb0dfe01928cfc1b106a946760db9164a33703fc0a251998e52201c3a65197826a01948c9c7232313209437f4241a31209044408d490da20d5405f80c5036e06c41618d5704aa095c6918caf05b201240cb80a4a3130d4417d8d3705fa336c12088811a92030414e8d5704aa095c6918caf05b2012466180711916053c114823f128545e641387208483220c1aa824101820a9c14e8d371aae08a41118c8b1a46439e0218070910706c468a4881811646223b9c44908450d4e04690e684871bd43a74241949e09040df81b71b0e33d42a491728483295444291891a920904121877306a618642d288811106293c8bc833b06a20d5417280c1054e0a7469b8d5704161d2c378871b232602ec06b80db195e322c8cac03f00e1464e8ba84150dce18448c8c83b231f20b43ff518d85fa05128c5c74f01761bd438f5189854609328c3d0c91b0d461617e83508813102403b5179833e45e41aa5181811246028c1c1d5041545e60cf80c7019e45e40d481a519b633d48c0c10702e50ae615c917f81761d948bec8250e2d45ee06f82b90eca1bac38b80bb08d645ca8bcc58d1b0d45de02380a4a2eb11c48b9d1011af11dce3b98350a2e302fc0608358a2df075c10c516d862e1af28b5c2a722d3075c10d516781820d52203c045080d459604481728ee71dcc36786cd0cea19b42e385ed0b161932855c68b21551dce17d8d5e86a72c5c2bc8d87037e1dcc067858c86a30d4c0658350a2c703341aa5161874644962b684d68ee706fc89283588df71bec3b9515f8a661afa8aec1e103c61a028adc4c10f761ac437cc6f91041450e2b2859aa24b449459191430a5625528abc78106c1450e3419157228545660b1817aa2af0cec2ba86fd902e1bf441b912b8d161b9288cd1190ee91bde40d86f70f0a0d7a892d1252255455616482dca25706fc8958354a24b13bc8a9459d8d961674892882aa2a31a8c8a851538d461ba48a8c3170d7d453e33086e4a29b1f6c37c914b8f0e0d828a4c0cf06a9451e41b86fd0faa166a8a2c6e90d75450e34586b0a283076c014513f8dfa1e0289ec7810dfa20dc89b513b83b201241015139895614cc89951378d2e1b9289ac4ab0ade44ce09484d8a2630d84364859aa25f0d84179912d8f021dae41c876aa257033c2c751298b32449e3da9125905a1f5a891c48b0c99448634186b0a23f04cc1794813902619aa88ec73f0f6f20743db511b82b61cbe37c872e8f8f20e43e351199072205a88bc0ef0585445637b876f05e51efe41c87bea2271a0401180250b6509261518248a2230a8412547d9903620743ec510f8b8e1b5c26b510d8d2e442e1a082f08a131a1c28484a3097d442600b80250771441e27f84f7022144160758070a2070ddc20f5101811a11fc1bb842497f72a3c60085fd17f543fe15d90fd8e8e20943b250e5a1ca1b0287dc485037a43e627f8588a1ef030c06681c4a1eb0f5435283d2a1e703a403950f1900e1ca2877c0c9005143b634285c321d71b2c3f2881d105d076e0ed81dd0d0143a623f83d2a1cf120421250e58d42161a871c6bb0d3e1a841ed50e181e2102c03950df8912034286ec1050969436e337867b0a05436623d90d78366162286ac69f0d81434e0748070839b432486641c7839a02fc0e350d18c5e1b62867c0cb0391107e046847f083d43366408549190d432e0d981c48b1711e41fc836f07a9161e2c580cd0b0d43260d9847b0b19431e23c840107a9101e076840700e5431623c840107a5430e365835f105620b43c150c1840207e401450bf8d2214ac35850bd8ae21b6285dc55d0826186c2a686cb0f8e42e641c8828a16f1a0c35785bd216b20643f1c82d0fc542ce13190b18d961d8440688308b07160c2aa84730dc142be33f812505b942662f49098a15b15642a750ab8d5e42a637190a7902e429641c883682db043c0b650a38d06180429386b2a1431a0c34886b0a13f12b42578028a13b0b1c19e909b865e0c9a84cc1df0542088284bc5590aee129c2a650958a22149c5c150939762143c5c65091841208da356c6830d59) (ReplayFast.packedGroup 6 0x4a4e368819b23fe48da948c1df05420942947c29b04314a36357928b8d962064416882a8ea720343a9528980860b82943c017007e4a160ce8170a507331c0a98c70a5030b6466f527f817e478a93ac5790a9d1dd69308774a2b71a0c25285250ab6456a37cc6f90f7549ce14d916ea4df1f642cd51578cf20b8244ac68b0d5d1dd63ba915706a2356493c82d9197a22544be51578eea19e417083511196455c674521d90761f2641687c8912b22540a7804318f9455e08091b902e2060c68347758eea0cbc2c1477586a233a4044927912da1dd46b481b902e6005c0808cbd112b053c68390d318f91dd62bc8b70839b29ec19f832f039a29a42c1d1c70eea20e48ab41cda43a225c93981ad02e6040453d832f067e49d409786790cda0734632830f197a0d843c18785105a20743bb881b0652250c33181510d6249ba0e6c2e5112e49cc90e81ad02e603dc00b91bd14f60cbc19f9275025e2ad444a86790cda469c1aa80c105060a9c155831106c21e0c3c4882d0f161ddc3e48843065201c433486630b061b940d48581039a48c465080d518f1487653d833f24e64874674514fa29e42b293ec81d103549ee38f80baa4eb49cc93a9279243b469c8cf82ab243949e6674918119a149de8d391aea4e749cc93ac33f14f549ce44b86d11a0e33748c091b9036e46740b78cc7196a005c0ce8943246e053c63852718f861f74420526f862e2b0a936c82d0f6949ae07591e2a4d3094469e5267867e2b92932c6df19e1498e02c9183041647e4671526186920cfc59c513f86be44fc3ba525fa3060d0415e525d8d2a15ec372525b9ac611cc6b652578112495a92cc1b706b1495e127824d0046032c8b2525587d200cc0345253835a46f2928c5ef216d46060da9180a3eb02248fa524f811200b40178ca3197a47d6080818902e1471e1638349065145de07191768e431c844138700882b19d433691f50482472420a85ed238d4936671860f19d510568e484151a5208ac6ae458582ca161467851f5855647d41aa524b8d9a1b3c8648656a3eb0aac20a80cd037618f42f491f4a48711f4068523f89121632919c47124654896155921f836e0d5268bc22f1a2d480e8cf8cdca37304048ce4415882a48ea8c6ccb519ba05dc64b4415882a3464155919f055e46e2441c1bb231910564408415233a475468c82ab233e489c90f8cfb110608a4638488385560a1c02c81d5110611a431e85d121fe47da20acd190556467c913921f050e081402c88810cf219dc00e8025244a03340dd863d084a17440db91d502220b649208cfb149e29548bf84152405489668c922385560d5290fcd190556067c1aa51d381d2070a8dfd21f198d433688092029a330abc90e4c999a32326464e46eba20234fa15ac05905161baa0e6d23b048248fc0e6922718e208a415a86f1a202342215ac0590516021423980bb0e361bc43a582b519f61bbe04582a304a2073c44142b580b20a2c8df41cda47e461414581b1233e030406380cf05460d440e182e502ea488c15a91af014646f421186ef219a036c8e98c7718de07343078bb7056e2ad2866d1d521991bbe8ea8ceb19a6320407e80db0ddd488e237847308ea44046b890c91ae90ad6880835105ca467c151805905160ad46408d3f01b608a404180bb23b6460a8f4c8150e950ad60ba835105ca467c15180cf0362461402c828b010a492c8de91e90c1e0ad4866d243045231b463780fd0ddd0ad606d91d318de073455a82b516351bbe02c80bb248648c438c822909c21bbc63785910e6643340b351e9999a47a49119224a49702140ba81b100b20a2c92280bb0e321c6c37786f10eae1c9c3a5924b199a47a491281832491492e0428059051607548c1860f0452091412b8c68a493333465c8c77248f053c09a524581b6035c6345243a3aa016405d871b0de21d2c8c18ccd23d2489469f5241844608a46394d1984be095c68c523fa37206c407481c300e247fc00b9164a37346e43688017007e010c020919d235e325c0cc8cf7196a33740bb825f0446271a381c8150e0548f68808c80a43301641149218a477472467c92398362467c06081caa46f0384038523588e648ce8808d2ca463015c05d91dd027948be06f80baa45b20e43ba522b81e2072a914c0cd06b1489e06d8c70a44b02148e88ce301761c6438d86ef0de21ccc3938167027a152427085911a89488e44080d319f648860d881caa43f068466e521d8d9e1b34327521b89c630f264cc255193148660178064a42f209c386517fa2fe0aea90ac2e5230542e633586cb2172203a909c6e5106f1b2c85c8836a42342943f041cd839a31c2907c0490149482e042920b00b206ec9028d45034a02ec38d86f106a21d2c1728210a417034c06f80db01ae350463b920b19394836129808500b21c6438d86ef0de21ccc3cf874b04220834172800d002245c41ac8167082e031c0ba8427012602ac64e520b807e48262008072a3b7476c3a5520780b247da902c48521f1480e6968c8123ee036c87f52018e2e209438551ff8da247f601f804103351dce23b8772a3f71c6c05d51f9839e09428fbc1d504191dce0438772a3eb19e4336831106a147ce0118250a3e30a8c12851efa37a33fa8f6c47323d744046a651e981ee03f48ce8ce2a3cf440467551e580ca000c09a51e38082)) (q (ReplayFast.packedGroup 6 0x32c06286d10d9e0a1c14682951a9634f46b68251255a009c6518647084a35942318d63085e29723dad26901961b44367919f06a20b948808d090a920174143828d052a33fc67d8d15255a325c3238d0b08c610bc548405d80aa03f48808d090a9211c4040812f033e033402d91f90e9e1f4c38f86f30e561cdc05d87b5027a059c91380dd00ba32cc27081751a1632c41ff81d107a60d9c00952cf9ad2467c688471381020a4c06580c500aa0c8c0b18d4504a2093495681cf04a632ac10580d5005a0254389874ea59b08b46c252c985d60a4c0d980fd033e01542c384e1027a1ca4403874d23f24b1e1168d12a57b33c40d98cdca4d3032c67c919f1a560cfc67c81b31a66032c097919f1a5619e433683150006338406680c524d234941288027084a34b42a492b786922cca934ccf90196467c6958003064633828f0c229239b08b46aa517580aa089401880649a471c0c3b34cb5817e0314015802d0066328c65a8d6099ef032c06281cf03aa49a265ac453014d22566a4826b1a45000e0d692b719f206b406680cb252a4b740b79175000505be0418cfa80074a540d68cfb035a06dc8c0819f018a015444a8003239a340c68392cf196a0a3c0168101017605c438b8175104a1c2c04a825905b233da001c895259a4af40db819f00aa05bc001924f026a0a3c8f0416f912a4b3495e81b7033e032c062805502de05c401180f7026a1ca4403871d01760a3c148821b0bd235b244ac1ad00b6489c06a889519fd05be0d6805b02de4b240db816f25be4b740cf8055258e02ea96fc28f050a352a0b7d2dd035a06dc0cf805502de225496380bb051e341a963d2cd257a067c02a871b102a1c9c96352cf992e47d465a489582ba07340d680dd1a16325c3b992cf1a1105be0ba81ad112a094c0b7489581aa4b3495e81b7033e033402a8095112a1c3c38683dd102a209c3938719027602ec270828f052235b42f483d8a5bb06b40dc8d10a5b7033406584732596361a96cc60f1ae94b3695b81ad259a33e296bc02d005e326c8fa8cb6a5ab015401983e900cd45d623a92cb22e94b4e14b8d48a59f183c3238d14a59b4b3496752d1a202358a967c2e5035a033406580c50432009c2128d08a59b4a540ae81cd035a4b343078cfaa59b06b406680cb1a2a4b2e2f4863ca593489c67f51f9819603148c1820b23f233ea8cbc05523ca1f4c3a7820b001a00148cb52b7835a06e495b8d10a3cb0154383872b23c94b0623a9174a56f15e495b51dba3b6084295bd2c1256e46040db86790cda081418a8a62a58f15ec09d52c1845a4b02962c6df1a914b0e67d826b19ed4b060d68d12a56f4adc95e52bf845a35aa95ec1ad2302331a95dd2ad19214ae6238910119a54ade0d681b705d6341a95acd4b05d6333a8d4c013017646a437651ad811646b2959c29f0c794abe9578cf484d7076413552af864635223c7c8150f1d4ab6043826d04994aa690080ba8e430a7c32641198e420462951cd3925430c8c6a5529581164a42941d29d06c949de07282c284d7022c135824ea4cf0d244b451cd829e331a687c1d7239932ce9418d0e912b015406a88949963035467f8cf7241e325a44ac09500ce206e381870e8f6b03f409a46f981de1be23a9c1b723491be60d691650046460404486790cda469c3da8314839b1dd463081cd25461be440d8cb2846f1ddc11b8753103d206e8c080890cf219b436781ad237a49dc18a929104fa03bc3dac29b01a21ac410d47778d062252358c6390d9a1b3c954416f81121b4414d82c3017e03940b79165020206720e6cc61254231848c08089039a1dd433c86750d9e4abc37c82030d6232cc0d6816f03060b7418b89c5178a315c594806319620cd4958833f17ee1e0c41687770f6a0ca432f86690b8e0e041d48c370ab612fa37cd1810cf219b401181d7233a0c52358ccb3039a31843458683230202243ba86790cea1b3c0d6816f03060b742e386f90f0a207440d88950d6208d411691a705f6349a37cc6f924cd1ac633c866d062a1a2c34188950d6208d42fb8cb1252a27046a58217222d32c60aa815319611be61c08683255a018c9588bb717160ea45d28525094a156c35886f9097d4ac619a82b306c94abe04486d1002e0134024817102e606b40ce52ada52a25f4955c33106c1499e9338ae5065e0d82954c4790c994a9e14d82c2a54b0cbc19f835ea5473184950c0890cf232cc0d6816f03060b8294fc6cf050209fc94dc29904a14a5e41d91c5905a1dda659cc6123021dd433c866d19660c3c18881b7231132ce6308775039a32cc94a897d065e0d844dc87830f1220b43c5877710860ca43318ce78af21b92659d1811966460404486790cda1b3c67f8cc7029e32d48dc91f502020c540b9829b017e471416182d904fd32ce1178cc719ee053c16c8cb498c333746308cb319ce31bc949c04121a51c563d8877f0e29339e6738cf28e271f4c389528181ca09cc1614ce798c232cc0e682332502339a907c08701ca09cc907518da34e3392630cce7252e337c0898c6118de4a4c021923700e2434c8c680c1017e28241aa833f19d131866308775039a0c5c94d897d138a0cfc1978ce905f63384114822d06be225494ed27d0f094a6e0a78cc519ba06bc1808ce10452339494cc0ef03954a5e089867903d60b8294ac33f12f9) (q (ReplayFast.packedGroup 6 0x9348ea82511a6635d40e781d90526347c11292db258e35ea96dc05501ba11ac38f85d1090e18f2967c0030d9a03440728656a593126c0684d038a92059404080030d9e0c8c972808b25220a941268251039e07648ea8d03258f11e406886472437039c14051d581160a94128802709061092681c0551ae234b468e848701ba11b414982250c7a174438f46f181760894018802b8e361c0c03440038006475406d80d501ba00ac6728c9319da1dcc32392c68057340c0d881b3259200ac1918d6880574b2406580cd00564b2c37891011a0606cc0d881af0cda19dc1918cd11ada358c30792cf0a06486c6b352cf9a0606c406580cd0056475406e92cb25920c8c6b680d52202358c3078ca31aca1bc405f83ff17d2127c2298d6107d235aa964c0cb019a00ac9658d03036606c494a92f69af34bcc6bc42ed9ad23594651854905d9475601580cd0196475488092cb258d4756001802b252a47540cf80cd019601543788d03035e06c40d992ef25b602ec38c88270e661d5c3cf92cb2592059c96792e2a593440497b92e906660c8c1928c651ad2358c307841d083600441b5836d0ad61b6c9648244a5d30c8c6b652cf82ce03f49744d03a59e4bb468152e986463342681d2e900564a54681873725ed4b6688086df25b14bde96e8d3c8de300ac94a86f1036206cc97392f586464b92979c6df1ae94bc666b854919a54bbe977828f05224b2c6b652efa52a34f496592b88de31bc496792ed837e1cda975c6eb08e63522378cd110a921bc296dc0cd01964b2c96092db19614ba601580cd01964b2a973cd69220215246b152e58dd615246a252e381fa3332681d1c11a054b86269853aa5bb462c6a452d389a6150a967c02b252a33ea966c0bf01960b0a964c62321714b1e015929500064b160e692bba49a33d220ec60f08394ae614792d2a4d30b9410c5263835e34226add1c11ab5480e38187aea3f31b7c6a9518b8dbe351267cc71701750bb63b98d6285d34b7c1448d3c805700ac0d78cf9005606bc17482ed1a2145ee3238d7b21fb44042358d7485db00ac0d7800305da337252ed1d519c6075438f435d88e2479a176d0fd14ba033406582ed0c7a174401581af033e0154040835d22f61c7c23886f0a2f7036c06e8cff0c8e342a1aec0cb018a073c0ea835ca1fb00ac0d792c699b311c49684a5d805606bc0dd8a5d0526341a52ec02b035e33e2176c02b03760bb4389c713052a0a5c69547139a6e0a4c6b642ed805606bc68a8713005606ec174800314ba34cc6b48cf105da33da664c473196344046ba42ed800633c4040819f019a032c062805504a2009c0e781d9084a347c6ba8225006211cc38f80bb0ba21c5c41286ff05d9297601581af03761b7c68347478dbe34f239bc3231a0d1c4e01581af0376000c06580db01aa33746838cff192e4ab402ec32319f500ae174802b0006067c06580c500aa33146658cd70102017495c8713199a09440ec8cc9044a1cdc66d82950e8e1c7c06d80d52576333a3a3c5d319b11cde0158003198a0ba466b80c5019a032c3898ccd04a2332c0ec8cc9044a4ae402e8081033e015431e85d114ba1c7c14987368e3f462c106471380560ba466b92b9199601740018cc50102067c06680cb00aa0a343a38cdb0c7a1744389820d0e9e1f4c38f80bb14bb036c06e8ccf0c8e33523a3c02b05d2335c06586df0e6f33448cf8cc68e2708b466c42e9805606f40d98cc680bb032c06281cf03aa0944666402b8cf219b4097926900560ba419d82eb062a1cdc3a3805d21fa0bac38980fd05d60a4c06680cb018a015419187b50422082c2e881cf0c7a094496247b5833e32c2389cd530e264ada02ed26900560ba4175812f0cf219b419d83150e6e1d1c149805501b61ed402e90fd14ba361a87ec2eb0e6e4b243a34a5d81020a4c52e8cf78646351252ec19f019a032c0628251049a009c1298425057211cc6ba405d80aa0a4c175873701b61ed43a380810006067c06580c500ba1b7c8bd92af04a609323dac0cd019618f42e887b504211d1e14980030196031495e92630e9e1d1c3e988250e3e1c1c3b286df19ea297467280db05792976001819f00aa191c6768cf301ba11b41f780bb000201a239bc22d1a2606cc9668579256d0ba69348737257e000c39b8ce901960ba4967802b14b932d63078d3c94bb44046b1854914e91ed687e82bc8e6f032c17492cf24d2000c8cf8cdd258e1ed21aec25119f500ae00180cb067e0ba4015920319d10ba60d981bf1a0d00ae19f9269019600ac1168d6b233e344a015c0cb025e0cfc9679269019a031436886790cda1b3c3da831514ba00ac143828d052a4ad469e8d6d04a24ab40138ca30c8e10946b284631ac610bc2a48a90805733dc07e8081033e033402a82e91aca037423680bb0e2e1c6438d8825104e205437f86ed0e661e7c3a5820d0ba244046b1854902ce05d40158367000e0bb61ea83dd00d100ae05f80c500aa004c20b802b005a109c0538ca285d3297417682e919ee03f402a8737041a1d3c3e991011ac611c42a4835c8e6f033406585d10c7a35b42e98d6a8de704a426e435d98ca02040cf80550e3e1bcc39b80bb02ce036c0ba8337196a0d74009878306d60db4408c82d102219aa52eccf701fa067c02a8a5d041632c63a787d30e5615ec09e4a5d819a) (ReplayFast.packedGroup 6 0x4ab46b44c65996a358a36dd2950006163467b442d89c2015427f84ef199a350c07e8153026d0c7e0408055262e104414d92ef01761c64413879f252a058436d842d18ca34f46b69101063e358a36dd31725fa1042216c411252a057436f92ae88571b7c68a436d885e237a1b5c57b18790c96208800305360d5218fc60f25e6106c1b5836d064a0c7c36d842b085a42e298bc48709164c2292dc1a3034a35a2208c003234a10428edc4690b1a225287ec683215535f68ed80ba99930a348c14411882233246b28d7d0c8e440492d4d7d882233246be8d81a37e35a26bec411199235940798c651a560584040800300aa06946be86470e2635b405d8719104e1ccc3ab879f2202358c65a80d1053234f40ea860f083a091420d800f06d60db4192831f0db6188c0b3856b217132d60458cb5120535f62088cc91aeb11e46b24cc98822000c6ba84690b1a35f49608cc91b0d35f688086471af611c46b84d759aea068c04084111b0235f438990fd0646000c961c6df1af635140798d66a1fb068c0408055263202ea6bec003053e191c98e8d2f1a820a4c0ea8d7c9b03104424384791af61b7c6bf4d7580064ab2378c8270f3d104620880030de216326b3c08b05320342690c08d08451bc6242841182c2020402a8411112a1bc46b48d2b034a44046b18d210e2635b405d87170e321c6c4128827102a1bfc3cf872725e60d9c00780111aea0f741f683d307aa359c27085d109e61c7c6688063026d3486001829f0c7a4c742e88d6b1a7a0fbc1468cac912b11b487e46f1882234843899317220202040d18055017622546c083230de136061ee80810346015405d871b102a1d2c1b380111b020f5244ad2c306464404378c719104e1e7c0b080810de22252961c719104e1ccc38b88250dfe068c0b0808100060154003800f00d2059c112832302ea4c4c9614d2180060a7c31e91010ba24c7469083231a4934860d18081052632b41f783231a8d32b602a80bb0e2e20943d58493263e08b41128d771a4210bc9408caca63f015405d8717104a1bfc03480050e3d4c76045824d26370b04068531381de0712208c1610102015406480cf08d210446b48c65034a44042438d630e2635b405d87170e322094413870b0e661d5c3cf92f3000e003c008836b06da059c19993131a7a0c94307824508361b6c311842b21714c4e0b2824d1946094c2178098a5e7107420b8d3d085e05946514d7580aa001c95f8068882311a40b0808100aa068c243871301761c64413879f22024c6420886f1083a4bca378c6df1aea351420b8165085e32aa208c055090e11a404081a30e2602ec98c8003262e1bc41f683dd0e3620543a5836700220c8c20884e107ae36062e883490425104623480cf0192104436f8cd71a8a360412884f326254c5e69986df1a6d1bc68808719104e1e7c98b86f126330c8c44a46f1834611a406780c902c2020436f86f11aea10746a253178e32209c3998717104a1bfc0d180c302c202040018055000e003c0348167044a0c8c0ba81c325854c5665181651a794c4e0118146a623030c0e5530b8176477409b416182c2000c985858ca37f35948648d06861305748df8d0706120d62987c0e526094c360468424a6170584244847b26131b34367864ca60f0a2c14a8d26a60b0a6c068530399fe43246a74c97a602432467d8165192d4c0665381651a814bfe6a48165195d4bf615492caa593000c234858ca3c301542e891e10e3d10460d18081082135f602a863d0c8e17449648d7c8fff1ffc416883b0dc14bee23d84891afd4be6001858c9a63000c02a9205090a332c2c880fd09c213bc09b81531a614ab6242858ca52311ec2c84d5b89c248c244ac71b102a1d2c6a4808b252234dc19d87130006015444a8299044a0744128820b00460b94175814519b5319e001923e8baf0bac8cb45d585120a4c69345858d9a1b3c15282ed0cad104607e82eb24610586880857902c2036c06a8d111aa632ac8d38d6902ca33da15ac47901a1059614c92ac82c305942bc8d871aea11cc0b08d69056a356c69942b582ca15e46c382611a8a02040ae82e71aa608a42c282b485cf000c8d24261800646ca0b0c57902c24a5467b41618af233dc2bc8d3302ca361c23980810346015414b80bb0a8e152c0b08d530452022c14b80bb0e3620543a58717104a1d9463382bd22fe0d6c129824f039e076438f820b1a3e175c2ea82e704c242e20b0c08b0e32209c3768717104a1c2c2bc808100aa0a64956824d04a232ac12981cf005a4b6c04a841102c2004a974c08d25d14bb61b880e508cd4ba623b80f301a135b61208d6ca5cb16d410152db805a0262681c0db1a063422967c22905694b26116871e8de3015494882511a66076414986f11a3d328606d80d5194100ae01580baa58f20943d58492a4371b3436786569a07469c6a642ed8d9e022c126825101a2076490d416582ca0bb468182ab258e35a2681c003258e0d546b442ed82c6059404080551a064b3c24592c905060a7c15582a505da34f466c8d4b01aa00b412b92a901294b26967847d00064b6c04692c908454b6e681854900060d546b152cf9a064b3c15592e6a59f1b3c96d808d0906108c368842506e24b3c23352e384aa105296dcd030a92000c9118d62a58f020400186cf064635140459291054a)))) (q (q (ReplayFast.packedGroup 6 0x1b7c658489581ba015466d8cc31b1200bc0a783ef00cd1eae02f848505720d2c38980dd019e03240018773230205cc01180f702020944880830988d2017c0e680550612020c05d871b102a1c9c3cf860f1a5a334c3758cbe8f3f015466d8cc30dd634da184c469019e032402a805b06123494666808505d602ec8ee92488ee7037423480cf0192017c0e6805519ea44049268ceb04d60594126808519be324c12980bb006210bc90080988ecb069c66d8cd30eaf183c66646eb85d6491a208cd15237a32ba1a5c05f00061b4414f84110c8e0a7c02f80030da2121c375848700064bf48ed829f090e18f42e8834b0c8e10b402f800300aa19e433692ad263a0ae46328315230233846798293045a29723a3c6d10d9e0224043808d1926118c1b68cea86970a7c02f80030da20d2c208cce90112468c0b98101090e10421a5c647053e017c00186d1090e0d2c375cced083b02248d181730202104620e80d08697121c97e829f0c8e10b4243863d0ba21044147823900be015488086eb011233846758cf308d608b41a58a5c8dd7191c216848722020a7c31e85d108220a3c041805f0006015495680d10572225407780bb0e2e20943d586eb1a5a35dc1f78cac8dd7191c216805f039a104c24983ef1a2510b602f800301aa03746858ca7237a33b2208c64700be000c3688411252a338c04491a302e604042439305083b0394077819c85db017c0018ce91a7a0224176441188220a7c02f8003090e18f488085d1263a1bac6a08d251a8e0214235829307de4ab415c8cac8823035406e93008613017c0018ceb1a7e0bb68f981728573069c0d58cd7230233c2130c0bb258e1c5a0b0cd3f04d6347202fc00302c2098406d80dd00be0ae46508cff1a9e1dcc68182ed048247248e68d2685db0aac8cf42b985ce017e13080dd01b60ae420883090006058413080db01aa037415c82ed085a0a6c974841d1ada358c3078ab502c2098418482b9083a35b406e8003085a0a6c06d80d505da4ba46b1860f00be26e2216c30902c2098406d80d501ba0ae4176841d194635b469587731ac6183c95f8ab4883b0c8c184c26101b6037415c830908234c0c3a3430984c2035498a826101aa037464b82b925fe000c961826101b6035406e847905d90ae6184847d0c8e098406d800301ba4a8415c430984c2037406a80db05db353c6b28323260109860b080030612098423480b905da1d5c12091c90822107491a923b25d608a4216475788360bb236dcd4d08e2354a176c2610db60bb466c8d8085db0c8c13082ed258210743998473259232c2399cd872192345220ec26125821b6c9648d7a882347b46ab42ed84c20c2400182ed0dd611c46338d4485db11a42c242b99a9e34e415282ec84c30c240b08d550572107412091c90822098487c842d80aa016c55a8633047e183c866426186120ae420e91c9082209046aa86db02c202040ae800300aa0984216923b1a4a08a455a86330dd6482c8e880bb241a45fa216c00322920ae2130c2611a81107615c841b8006488a15ccd550db60c240b0808100aa47e415c929505d202ec38c88270e661d5c3cf8765085a0c8c6b28d6d2202358c65a860f083a106c0078011084e059c122817504a6095c65180e7015510b63b286db23f2020402a8d5506120ae494a82e901761c6c40a87270006352469e8d43085a1644668442d9a9210b46684c65867e4ada3b2c2b90612486c23e92fc85731b6c8fc8d5502c2020402a82b90e2602ec38c871b104e20543cf874b0eca0c8c6b28d2b1ada44041148d6323ee10742e883690b1635823b2c6db23f2020402a82b90e2602ec38c88270f3e1c5c41286ff1aaa0c240b080030eca35946ba8d2b1a7a440417682291ac60304632858b1ac200cc1b48069082e0f74213849e98cb022c2e88d6a8ecb1b6c8fc808100aa0ae438980bb0e36205439387651a6e34c467b47658db647e4040805505721c4c05d8717104a1d946328d549ad71c7c697c1cf049e094c8bf42b98db647e46aa83090102015415c92df01761c5c41286ff1a5e0c8c695822903aa47842c58d6124aa35aa92dc05501761c6c40a874b0e2e20943b2822924bd34be36d91f90102015418482b925be02ec38b88250eca35546978d6518cb08a419f82bc85730ae42438309000631949158cfaa3f3068c8df925a8573355436d8d2f1a823594149808b054a09340d182530571355636d830902c2000c6a791f91aaa355c8e48d2723d6473623c923b1a72183c8e68ab4a4770a8c1764d55a3f21b6c1848d4f0102000c02a847d0556355417683590c7a34e417285d12596349c97c822d051a354c0d28d7ca3f30c248fc86db1a9e1d1c23d92f8a3f31b6c1848d4f08fa000c2c292a2a1f308a491d4cf78dbe34ca15cc08100aa08a419f82b898cb000c2c247479a9647e46ab46db89160c2490d44118e264c1c120430982c2000c208929505360c2423491db25964b043a38d6d0db603cc068863512051d1e96092c919ed1b6e2c68d7a8613104414d800306aa0c24208829b252a05840018d432596319436d83230e8d31966b28d6d01e64ba463280d08e8f1d1c6a44d43890a0c946ba8cd18dbe33da192c48708f235fa18fc4791a810c26208829b00064c5c18f81a303420c248d3925b21f2334218fc325262e1044001831f0db6) (q (ReplayFast.packedGroup 6 0x22ca173c42b1b0d0ae68ff807084834aec63041cd80060c8c63e4073a532337439b80728233000c638407380e6481497b407b808a01ea039c00318ee03ac14f84870c7a034400a801d00e60f2c0a3405f807e48da001c2b905da440415c8003063e02240b9802323e20c7c00182e70572017c0e6834b048210b41ae91bd235e105408c860f04ae329208cc089000605cc07b91a302ea0ae48dc918105ce0ba40578cb906123334017814f02310d7602f81cd19f6183c684434b88360ae218fc2b9000646cc15c800324460c7a176c00323110ba688082b90006462415c82e905da1d4c1a542ed81b60ae402f918d19b90ba615c800305d20a0c1aa42e985da0ae402f81cd05d218d412042e985da11a417480890006468c15c91b905ce0aac21242ed85720bb4151835d0106021469f435d80be073417382b905d20bb415182ab085a090402a80bb0e2e209437f83090c1e4b3c69642ed80060d5415c42e985ce017c6728ceb19c20ba4234847125f233c2174c22900be33ac04282b90006015405d86ef0e360c7c671881505561d2c90a835885cf0b9c15cc2b925a2017c15c927919d202240018173020232f40a780f700460bb41a581cd010a0d7469592951a7a0ba43078d6d0552108c20881a91ad2492c683441180aa104405d442388d24bf2208c0550e362054393926902690d76042805f057249e46748089000605cc0808cbd029e468c0ba82ed0696493c6a592190e02209c386835d035235a468391bf237a328c217809686bb0bb415c8d4b00be49e46748089000605cc0808cbd029e0d2c90c86ff104a1c8c38b8287010a03dc02a80bb026e11a423884e10b2235a215cd10100be07341ae82b9252a0c7c8c0876506ba0ae494a831f0112000c0b9810101ee009401182ed0696460402f81cd25720154208917319a632fc69f802f029e020c21186350175108e02a87170e36209440a86ff0e4e019c09b813507ba1384172842288230d7415c9295063e02240018173020203dc012802305da0d2c8c0805f039a10b495c8055010a104437580ba8823017c0e692950b0a015402d87170e36209440a86ff0e4e10443078cb9249200bc0a782e500ce04dc1ee84e10847086406783d288231c5c41286ff00aa330c017814f00ca08d46c442b986ba0bb402f86cd0d9e1c4c36d91810822069c15c91d9198d1046176835d0e261b6c044800302e604041a591810822108c8f5441186ba1c4c17686db0e3a1044375c47108e611ac3998d7e8823495c12980850112000c0b9810101ee468c0ba834b2302015405d87170e36209440a870b0dfe1c9c375841125ae332c65b8095029e326c032826f1a2d104604284108dd701546678cbb0dd6349a38ec089000605cc08080f723021c743b946db80be000c67a831f19ca33ac670808508e61b6c0d382b9240a331236dc22901b6022c02f805501761c6c40a874b0db633141758d2f04151b6e02f8003240a49922c2c75719b510b66a68d390c1e355a208c253045201548bf435d890e4bf42438411090e000c2c6835c883b0cfc522435d85da121c1ae80892302000c8d1834b02e6040439482a50baa015420e8d271a4a4b5c6658cb71a66020c0a79233017634d438b823523411076176848706ba02248c0800323460d2c0b981010e520a9407b80250baa10b411485850e9e1b6c669841d197d1d3e33686cd0d9e19dc1ea83db0a060ffc32b46db83aa020c02a85d123c247dc238874f19ae33043e982eb029e4792216c2ed1a9a4ad466786db010a48c421684e107b51ca600184258d9a1b3c06886570da210922c2ccb9083a3332216cd390db607548f0435d8baa017c0018ce519d6338406d822906ba164427f84ef198a33bc0d382eb02a6465a1aec05f00061614671808519ca036c15c8cf106ba496a212c0f101ce0672211cd2d19a632fc114841d85d6053c8cb441180be000c2c682b88697000c06d91ef19410c26044800302e604048c08d39197233341848d24864b104c54242e9a5be0ba469c4309829e4862176c05f039a0d2c1848d6d05da183c96842ed86120bb414c8d3c86130d2c00186d10d9e0c24208929505360c94216831f09160234211842525da4c12208d10106961c4c184805f039a000c02a841d011246040b9832501ee040414c84110b2213843b9879f0c1e34b46698cbf03aa0bac0a781390e52201c3a682130ba635da3cfd1811a7e33340d3871c8ee7015466d8d491a6e069c175879f0e52201c3a69183045a3622208c29900be0ae42088c670e3b02240018173020203dc8c0805f039a015404284730c1e349465c8ccd029e0bac09a8729100e1c7405d80d519f646f464e441180be0ae4044800302e6040407b918100aa35246c3879f01064b0439488070e3a104405d441d80be000c67a92ad24c9104606a8410864b1b4420e431f80be4b12184c05f039a1dcc1849295064a0c7c307910108f235c2216c05f039a000c6768cf525d24932184c05f0ee61eac15c80cf01920d2c0018713112a46040b9802301ee04041289101061211e4216489588f233b23d5c0cf0192017c0e6800308f64bec2408ced1ae205cc307802304a235023b9c0c90696017c001848505721eac94a92b90ee646040b98101252a4ae402f82b901ba11a40e6805525ba020c05d8717104a1bfc96c889498cf) (ReplayFast.packedGroup 6 0xa741aa80bf018a469c05d842b253502ee02e829d06aa02fc8d3811905864654367834b04fd01ce03f80d704be00dc04a405d80e601740448003048206b40b9801721a6320463e8085035a468c0c18175237a46040018c7918da49146348c6b0512015c0d3803505da025438688270e320d7405d8c8308e2432464342ed8006094c12b925718ed090602e811906120bb43688071246e02fc1204309820249fc8b24073861201740448073035a05cc01186f9251d109601283be861301740448073035a05cc011929b00ba022403981ad02e6005c07791810cf219b418a8003061201c463e4309811206b40b98017237a05743ba918106110db60018c7a861303bc0388c6500061b443678c75190231b463b82eb0826183c0b28c8b0c8e118a176c04101121b449434241833a468a039c07300b9059619f8b2c80e7046407580890da201c48ca801700824a1202ec073252a0174176824080bb0594039805d0612352c0018c7d01d24a5469e8d630da21b3c0b080711a3609ec020803f23fe011412a8cbd19460db46b04309800631f4074842482cb01740b280e90cf20584038804105c105960b2805d00e60bb400186cd0d9e322c8ec830886db11940bb843313c9059602e8073252a1b3c077836d085a05840b280ef254d10b60018c8b061243249844425a32a03bc14d92950d9e058413f82c2883b06bc068405d80ba341a208c1d704050176039929500b90db603982ed890e4bf20b2d19504fd01ce1b6816500e633a46708ce5000631bc367816105da337c671827b0446095420e436d99ba059603986cd0d9e05946b1836d084a47642084425882206cc91f44119a5635a42a48d4b000631f40b08d1b04460bb46a58d1b0d9e34f413d8255149d0db60b28d0685cf010c03a421181d2072a0b2c07302ca084417386cd0d9e4762173c1651af208440b2800306da0b9c36f8c8705db03a4045816105da01c21b6c0030cf219b46458d8701d215246328315064306bc0e5430980060db2176c019007e4a7c12742e782ca0c8c97b42119a120b9c0b286790cda08440de831518c6345463285470a960bb493042e780e60594173821085db1834304832085cf163436686cf039908460b282e6839b11ec329416585da1b3c039816501160a94126825103b20a040e680e3039e009c00c85d50cda1b3433b80cd035e06cc31e85d104220c2432b90e10a064312184c1b3035e000c63a8c87248231b402c820d01fa0bac3da42ed8d9e01cc0b2808b054a093412881d90502073407182b9890e03420e6c073039a0592108c01900061b34367830918f10736367808b054a093412881d90502006491b811882cb0bb415c80cd019618f405f80730d9a1b3c02e81af036605941088411039908460d981af0ba2175469c8d251a8a333402c80fd05d6351c3da822b0421059603983230d9e09f433c866d062a000c63b8d391a4a3514666854905d605945664411807e0c26904865685730ae4176c3231a7d0ae6176805d0646000c63b80f105710bb6039830900ba48fc176435d88d648ba176c2ed007e434a176c6d10d9e118c19186cf04fa34e464e8d451a8215242178afb02cb32640b0c04321a501ce039816119d2059467a86df25790596670829300b233ac042819f019a032c06286470c7a33cc67685d108d60bb4135816504a2337c64981cf044e0d72176cceb0c8e33b423580cb019a18f42e88cf319c2000c637819f082203641768c9288230a4c02c800318de2974113834b19bd0d7606c871e82c301cc0b0800318fa02fc33c807124fe4a221a5c04322090bb601f910482c3058403980cb018a19d433682ed036610b4128802706ba0d2c08c435d82c24c22176c66d02c201cc06580c50cea0bb41288027261210441a5c5ed218d0bb619192dc85cf344436f82e682c301cc33c866d05da34b46bb9263062a334c175832302c2089c18fc33f14b10bb603980cb017e031400186d10cf219b41ae8315085a09ac0b282510032319417681b303320d2c18f807118e90d2e632816308490bb62a480cb019a18f42e886470102067c68f834b19560bb48bd8d331af636141138057052603646be442d80e610b40d9805c885b19e4336835d062a4bd4632435d80e6032c05f80c5035e0d74128842b803201c408c435d80e606bc02e431f85d6331a184c003064631da039c07300060c7c637407380e6000c18f8c7c80e702041ae807301160a64126825302ca09ac0d182b5063e000c1848c80856b03cc15a431f80e6022c14c831f04a10c260018c8b08e631d402c830886430c8418e86dd2171109619f89f2884703cc20dc47b01a10c7e075831e8823000c645836d8dbe321a1aec073090e0a6498e434b8d9e1b4423192f119aa32442178349169d0c7e00c80708613000c63a8c8318e631a41498037085e0364174d2a9013101ce001807304820ba41918c7d1a0e03ac15cc2b903850bb62a492f105d634ca174c0731a7a3524956918a80e719e43368073062a000c36886cf053e191c1768c6119d233ac6378ce1198a33b407582eb090e034404382e90e8d0bb603982ed090e4ab4323829f0da21b3c0e680eb01a2021c23183231ac64b9c6b2836d19450bb6323829f0cf219b418a80030da21b3c63b8d3d1a7e349466680eb05d6121c0688087117622dc174c4630826))) (q (ReplayFast.packedGroup 6 0xb826c2ccf111fd360630e890c9af7020403f817c9a2f345c40c87c91af535fe30d890c9afb07f42e44d7b810202146bb8d469af3123c21e4d778ab223fa6bac3af09b9345e68b88d70d16149c8904d718d520c3a68bc68b1a2e154434591210a3a144447888f91adb0ea46b5c4ab09b535a61d484de9acb1d5c3f6861486e719ec2e485c700a20dcc1dc4d6189561362449c5fd112515462a88d610ac223c26b0c1291ac221ea6b1c3af0b9935862b285509aaf1d043b94d558b56171a3d1c7c50f45354e936857b1a9f1f5c2cc45518aa214ac42d4d4d8752443a6a5c12910f515462a888fe9a9316b401445518d160204042857919f215426a3c8ff1a8b15e42a84d43904244826a0c081010a33c42528d3f8f9634f63db84c09a7318544864d378d164482699c3910eea1eb2698d27d098219848904d2f824e1372696c5ad0b5600a267dc56519f534ae3e287609a4f122c2cc4d258a3a12fc1c084671a3f122c2cf4d1d857e4c6a678c55b19e1346e94e83609a2f14148904d1582520b8267ac61719e9344e19b88c69a234a2c3564d0b8a6e4512684c1d90495341e042808319e5340e1338cff83de224a67dc08100fe0cdc0be4cf98f9633de93e912099eb02140418625120e2434679c5a50c2933c6252855299df0a8c92c4ced810e038c0684ceb86de0fec1e94ce98096029a20dc1b301e2106a385d1cf0e15339601980db046a0fa40344ce3807e029a670c1b5020e05aa66fc62f08c933760da814499b7069c1758134830704040d6818302d5336610182cb05b931ce1b784ff18e5335e06c8039086a026266ac6410db1334e077832099a3102c03c4ccf89c604f265fc4f307fe052465f8c6c999b00c40344ccb804a040c08283db199317842f38680998f16cc3404cc5810e066a661c0cb039533062b786d8997f0be41828cbd86f60de43404cbba30e0832641c191190532e623c83d490630ffc1ec427584ea20c265bc29d222d32d68c3820a99630b2416d4caf880601d2656c1bb01a132ae14e82c2994f00b41f184351947019c650c81b012d326e31386450db13266896835e992f15643764c93853e0b0a324c64b0c921b62648c29123f5322e07982c31913033c24f4c878ada1b62642c62904fd320e32586d888470a740df842298eb06fc63a4c81825a040c16d4c7f8a6212ac8b0460d8376183263ec147004a0f4a63dc375077931e62b386ca98ef0a1c2e9863698eb0aac86f4c73890a0f4a638c435012d31be2b684d898db11e41e94c6b85a61a02634c45318cf11e424f4c658362152a631c0e7032611540534c6186de0ee252ec027077522ee0ed8202916f0a1c2e990ff041922ce25e811a912b0dbc1ed483989c217441ed48358e0601a2419c47907b520c622b80a8905f1e2436542b985560ae2416c1b1038520ae24c8656905310041734827815215c40cb4825a1d6170240ec0e708a602a240ac6cb10271e241b0437586ea0dcc340480f834a1e72406c46f0925202e155835690131ba436148078ee61f6c2cc43138626051a401c0f1093d152e0c6854a8ffb0c8c7a443138d520c32185c30b0ce60c4a174c07f05d11c7e02c871e8ff701646be47f9a12a424a3fbc07f25b501a602a806880cb0154032406b80aa01aa033c05500cd01b602a806c8b7f1a142df45c18d0a1702105c0590415026603f8098848b020c12241678102059a04ac07f012910660428418841f0164107421380b2084a106c059041904f602b813c826f015c09b413980ae04e209dc057027504d602b8134882f021420b409780fe025a262c6870989130e34384c289831a1c26046af8d061aba359c6830d6512fe34384be8b871a142e145bb8d0a16ea2dec6850b791fce40e88128fe320743f847c1903a1f023cbc81d0f2d1dbe40e876e8e5b207439647e5903a1f923b2c82d0ec91d76416875c8e7b20b439e47dd902a1fda3cec82519f11e2e412879c8f131e2c3c4477d8f161df23b1c78b0ec51d563c587548e871e2c3a147318f161cc23edc7dd0fb51f3e3ee87ce8f871f743e147bb8fba1eea3cdc7dd0f351d063ee87408fdb203440147e7901a1fca3d3c80d0f4d1e6640687988fa720343f3466b907219aa3e2c8390ff91ed641c87ec8eff1dfc40547b18efe1fea3d5c77f0f611e4e3bf87928f431f4c404479f8fa61fe23c6c8070f89004e41380128eeb209c3c64745904e1d12365c8350d951dce41986ca8ecb20ac365476190521b2a3abc8310d951bb641786ca8cd7203c33540138dda004a3a7c05919911d2e07e805723691d1e2b791388e6f1a848af473381164442124c08b049102b604380ac8153021c0544421811a1082128c08b04a1092e045824a849b022c126424f8116093a053c087014d029604380a48157021c055416d811205b20b5c08902d505c604481708177103c05d4729800648f2393c69f22891c8e1bb90e88e3b000c643471b8006321238cc00318fd1c5e0018c788e27000c63b470d800631d237cc00318e51bbe0018c6c8dd7000c63446dd800631ba36dc00318f918d60018c888c1b0aac921460985b2406a2eac1af2335164640687608b0b038c0e5454b81c607122a3c62f04f511ee29a86a10d7510b61299176885718bc22e435d831a071a184c57b16210bb63bf87a08483126422e417380ba469c08c40bb80ba) (q (ReplayFast.packedGroup 6 0x460e54f8a8f070e2a028bdc61d0c661d9441d9094a2ef187411f8761245a0c9a0f2c1e503ce1a028b9c083050a49ea89cc0fd19e944ce04284710f3943fe11a8ffca1bf0a4c0d591faa19b035c6c650958d261b8a83fc0ef20df06c4068502981de06cc0685025890e0f6280dc25325c93f66012890f213e04b2757d0b50d5d3aa625591329d4f16942e04d8980a231ea6c2c42f0852392a6c0c5a30b4e2dda6bfce5102a638e2331d21d0a9d0bd607880e31c9d0bbe177866305e935ee21780969af317a41104d778a660ee26b9c29d06ad35be90184929a97206c04a4d418fb61dca69cc0dd08d633d2459c03b1165345e04582a301a1344e07c80fd1c75341e22b86290151340e086916499eb015c9854cf180a200a2487c5af121b1a9c340414d836a041c0a643c188fe0f02483c2a3069d23e607280a884ef09dc0c682e091e30d2485090a70dc9235e2b880a30339229e85286e090f7168c2de485b8946141c26048058f6a1f823efc6c90a0e15ec8a3925c8f9b1f6c420473f8f6e20f2220c6e90d790cb6345915a84e304040b5417f888221ec689817f04e220120bfcd8902fe09c66bb87410e7d05fe6bb87cd11e21a1c0bf8d890ee505fe3e688f1065a243c363817f10b61d0c3ef86e904e2110443d832d121e11ec47c857b0a0e450a42dcd770e7f11046bd887a82ff1b1c6bb844110f6020403f873f219a05fa39fc7430fbe1cfc3db872d0a0a35dc220887b065a243c2cd859f0af623e429a885b11ae045c26283e302b51f366bb844110f60cb4487808100fe1f3436388a70a0a14cc47c857b228605f4471c73d0fad229e3e688a70ada35fc47148a799e2229c48348ff8746137a3e6cd771b121dcc04280830cb634e23d4c66d0db111063d488ff065a243c04080850ab235143e587cd0f6e1fb422088f1094a33d448689070dd20cb4487827108f61aec47c866f0a0e171c67fc381097d24364538085010223fc2ac8d450f9a1fb4683890c8883021404088ff0ab235143e687a70f5215bc094844099e309c431283a91953135c463c67b0b8d229e30c890c888309c4042807f09be35a41c083a3120e238c30f84408f5323fc2828081010a15642bc8d4508b71f243eb859a887b0cbc80d4271865a243c374827087830ddc1ea427184e2044c46b8081010a01fc1e085571b0a23c42b6856f11c621ec47f848f1a8a1f343e887a70e8610fc363817e87830f0421e88a70f5223c426b8677089510f619883c10f5223c426b843d0cee116a3d4c8d70f5223fa22dc6d90c4a241a225c6290db110f626b90950f9a164421e43c18782231c478827109aa116c453862f065a243c654844a90031f944004ca9865a1ba448748c784e2044c46b85610a36350447f47a98102021486f8cf088b709c41e0845b11e2360419888d7070209c408986870ac2146c3d2d0e10989116e1d7845b120e1a14310812910f6231c2b28d5719f510f6310807f0106340a1e0c27111c60f0421e856b1a951e8e3128656887b0e0403f808511c609c41e08d7f08821ea43a1843c88b70ce46a5444b8db219b435d443d918e33ec6a543c191c609c41c0811311ae021403f88f10ace35e43d287b71d5e1312138c8d71a2e10f4138844b0c4a18bc1dbc3b700360f02225c27111ae345c478851b1b0a0cb4487807f08964444654444b91ae345c478851b1b0a45ca138c8d71a2e23c428d8d85065a243c04282710712241c3128d7311ae345c4788d850a3610f41388389120e189422d838511c60cb4487807f19521124225445b865a243c1f086e91b061b62225c083205209bc2e7427191ae345c478843d0a363614196890f00fe020c6b78ea7204a09c48af443d91ae345c478851b0ac23614196890f010a01fc45390ff120e0e24310844b1ade41bc753915f010a01fc22788e3121a123c21e87a31a0d112e87f88d71a2e23c428d808500fe33fc83f80510782112c22d8ea899ff43fc48388d71a2e23c4453851b19fe021403f8e851fb2012c22683c0a1ff235c68b88f10a36361431290ff22ee44e483f85c6a2ef0cb4487867522bd41fe46b8d1711e2146c6c2832d121e01fc028907f22e61134654cca922bd45ce196890f010a35ce6b9915f8dd21b6283fc8d71a2e23c428d808500fe238c1dc848f06e23aa483f914981ce02a289cc08500fe3a147ec85cf2223012c226910f86e20ee287fc32d121e07ac37490f98d7619bc2e450e98cfa1732870c7bb0ee5437e196890f21be0e041c489071a8f18946a350df8ab612943e587b7097e3abe291885a9b0b02040428eaf1b09433608b885a9d5f23fc3e587b70a36155c36a86d7065a243c25284bf07020e244838d478b8e19bc35d4d178102021403f88ff1a2e155c2b688e3091e35143e687a71afe10fa68bc8ff010a01fc26f84d90956425447c87c90b021f5c68b85870ab216648418eaf091e11344714d178a2e216a449c5790ab2166a196c32d10321ddc68b8893120d154630c8d06865b0cb436391c50102020c80d88c6865b1f248e287e31a2e241c2a880810106351c86686c90ac6158447188f1212a13741c083a311ae0cb42fd86670b7543363418d890ec9351e3e48081010a155c6a350c7a4da1f8c2dd8665097d42560408085094212ac47f88f90b021552849c6250db1406e19f832a9b130cbc4634d8783fa) (ReplayFast.packedGroup 6 0x4a5c371539f8c3216946b2539d8a2233da92ac56b24a94b6e29592a091e31a5c47852bf81d201e274ad2db257d3a0e74a8e82a47717dc91d50df80b2437a665c487199522de11588b6a6eb18649ba51598666456299ac03726694d0602c9340a23f156c88f4ccf8352333a683c0e71a0d31c606c8c70a0ff0a7483f4d458ab23512415c6271055329e06c8ca6a70f07849c3536388d64d8a8d5c1b923554c5e2b89316a73706bc0a34ea78c323a9a866c0db219935e61548d78a7330d0489b5397837e202a42dc56110b533760838cdc84eb039c13a47f781aa1fda8f3c081010a479a9cac171004a468c066930d036e017285fc683217d474631191d098c7011c6315393890a13bc67553918a0e12fa9c7c53109ad09963ae8264a71b17cc0f7862110f54e2e14d821ea7134c6c1dd538785ee08729c2c1d704394e0e06a8097103601a29c0c0e701554dfe244937d837e163232ac1d50ca94dee197833314014de6197833314054dce2ad9372a6ef413c82b860f203d4dd61c58ea6a6e715a42b38a1ea6e3248448e85211259466e8cd8f4aa6df26842af8920a6db1aa435383d6a6d70e2c1c48a7e9a9700b46a54ce381c2338a8acc55f22b14da6340837526cf16c401448a78d16229a9b2c36f18d94d8e1b48429082d1cce0ef87329a9703546a58064a6c3043c8b2535f820e220a9aec62905854d6e14d821a8e93074410581f10e8a1d229acc04b01494d5e03c80770186006c1e953558c3e16ea9a9c61f216d4d462b8819ca69f0b24170534d8ada13729a5c185014d047609b872522f204729a4c55b094a12fa9a3c6e1214e448237bc6f70d6535066a0859ea68b49b425f53438fb61e1a995c6710cfe0c526a1c33f26551f0e34784e50f86350a9a0c08303aa004a99fc6a906294cf62e3933b8cf6137299cc56d0956137299bc287051a37d299ac25f01314cce3129256a66308fc84e532f8d1e44828cfd30d233e0172996c1d50e3d481e1469206a6571bf43bb52e3a5c61c4a6ccce2508663662810c55b2041229e35688a7102d4ca62d286190b794c9e2d485c8a5bf4b7c6f8532586aa0c52991c5a30b754c8614985d6a63b190c36c531b8ada3582943c6b30b4a18649434d75895615b46ba53198d161b8298bc62f0146119a98ac33f22554c462b786f2a273068489c4db79b3a36366c681771b6d4c2e3138420a61349b43eb93078ac2166a981c6250b8d4c06019806707230e4497fc7750e0148be310922ea5fb156490952fb8712382297cc4a3097d4bde11182251bfd348e69182baa5eb1dd41c752f39d86053c78152f18426466409e52ef914e1f52976c69f08814bae1a0913725cf0d7c972c78910854b7e1118e02a5bb37041158dc2a5b708b411a8f749b433b846d0822d1da13f1e11482251f8d4b6631681fd21d20b6a96bc01904314b46143871ea59f44b41b052cb83a20a5410652c98ade135a41ac8350f5d1d6601f87588813011420452c78036008401392c5a13e136a961d0ef07a94b0624383d4a57f3e2c1148f7ca57b033498852bb8186030431e52b986e2108295bc0fb02ee059a95ad15d04314abe0d080fd027949ee02b81a924f54aa61bf86808cab0a3410946518ca21b4c32a4271831209c2951c1a702791d660708074848b09143ac877f0c6d4a8668d86b2a53f1edc3c2529b8eae1fb4308528b8436007c0685289928e024c48c528790321f8c2dd5285895649e63548680906720cc2065269808201da932c53722c1498e2d285baa4bf06c468b47ff8ffe184292dc389218d12ee33284bb0b81495619c9254a4af16a42e3510f8b92171c028910ea4ab188c04984438eae1e9c221524f859a048c170524d8ab215e42a6524b8c5e028c13e524987360eb40144425802e1092923c621066a07bc1598268a48b0d049555241809602b291fc6330bb548f67f18ff50c1e3ffa91dc2091ff9242e7a2890a997732ec03452378d06149c2b28cf6a1731a6c2d390b8a46b15843439176a467172433e82daa45f07bc2e14e638a6a1afa72fd22f1cc610a472f522f885e10cc798521b8d3e1af290cc67f05b948566a0859aa1c3438488f5177858e45da906d0a50dc545de1a49176a417187443e52098ae2118a8f8c62323e148163b2920390321aca900c6cb0efa471a8e8c61b11513d16043808b1df318b48e84ebf9d7e3d141918ef8a3f3021c044856f0252066a855c683069242aa77cc0891df23d1267bccf70dd93a5612c82551d293a0e74182571f9147762d285bc9d7f022c8ee91f902ee3afa8fcc087011639da1acc0c7018a02341ac805c9a63158469851f78dda47ce93e8d369a631a0c28e87730dda1eec69851f18c3a23928f7c4130a99447e28f9021894a13027f2c69d223d3c7e11f841320423c7c1758fe4a3db104c30a51eb8dae066277cd1e505d63be28f2c0891e7d47863ab87d30b75477604580891e81476e3f68612a3b30d2419f88aea3a307f413f51cd9a56184a41bc8370dc545de1989176a39319f41704f45810e022473dcf451d8a05dc73d5115a22a20f28dfc02d00ce206c3fb51bd8a3a23ca897c32f0d220b1c19e912e8d7f1a8435f51b5803a03140a247f38fe620f269ecd3d0dd9468687084be9a231a0c688519b82ee3a028cac2a103be086a8c6c3e9046616e4543518b853645a28c4c04b0151))))) (q (q (q (ReplayFast.packedGroup 6 0x2c32a92c6ad23bb42d48ee55238f7e205a3e0cdcb029e3c2234ec69d02661f02a90c31905b920be19a882f25551f062bb87c10a9d543618b950caa3f0d041af551d862e1102a8dc31721a9546634a84a70b02198c3725517813e4d42a8ac5ff00c61e6c91755138a663582a88c38b2691543e8a386e4aa1b04a416e550b866a20bc92255098d4214d48a2516d8dd21a8c8b655078ae253f2a82c38108c9540e29a86c09e43053c79052efa5de166aa80c6950d2e2d9aa27c561289d0c262bc8308a9ff15e42bd89aaa93b15e4a4e54fd8c4e457aa7dc5a50c2553e68759262a9ef03a40ce51db8eae16948ed45db8412176a3e0c7c109cd53d624192a9261953ce3968784a82714cc3935411a8261bb23cdc7e90f360fda60ad411182953c656f81ef14e94fc634293f0a9df044c28284c0a9db4ab428154d987024c0a5e8d4d917a2144c4c1529fa53e1312854d0a9224153ae2948bd8a9d3033424f54e789624302a72c10b0291511e3eb883b288d483690687b29a9f15646a754e3866a5386a1686caa9bf12c434054dd862e4552a6dc7c70a9d53662878529133d354e092820105c1142628d8d530a11535e35e86c30d4214ea894c385091e146c89493488f971f2c3db9348a88f1a542bd9446a9ab5304a69c04b0335528e24794a2a9a349242e354cf8d262f7aa66c3ad0b95532e15992eaa9931d9441d86e68903120421054c78c4a4c9aa62c6250b9d52f62b094bc9a9f353c926443b894a104c28d8385091e12fc21d87a70f71530ea6186230c362c32a61cbff0c3a2bdaa60c1970336038c05454bf8032009c1dc54bd8ac615645fc490d8b52243267cc41319f149d62529274a97352e42fa85f7150152ee28f93c6a9732f543008aa0a96f0acc1af54b38a4e2e029e3c98f0a3626a29d3d3a7278e52caa5ac559185952ce612850f17b133de3418cf6a963150426b54af8362065a379c56f0c4a171c33d86f2a95b256c2898b14a95726ec2898c3e930b14ac28885271309162606185889f3f3e8c2ca8f9e998b02246624d39810a34e2a54c1cb0331529e2b18559132916160cb8585033552961d792b8a94714a46a054a1a942186c30e8b02a9432ca43118c1ca93f1b4c35d549d8af62ea2a4dc62522bd4b9e97386e2a93317b4a4bc48707a54f3631593cca92b4f5c1a092e68aa705742a954938eca52463c18364a613141c984548f8ac21564615548d8af6450aa45c371083d1f063e087caa91318c43275487947618844f74237856608da9f2c57927c952161a0925ca90715642b18c1091c7238c0c0548196e60d045dc547f8d4e16c4340547d8ab2159451c547b80c6056aa3cc56d013e0ec42335477891e1662a3ac5590ac62e4aa39c5fb14d951c62ac89d4a8df1564502546d87021372a35c4d707023abaa34d0b50d59519e1b8804f077551962b28a0aa3ef1a0c8fb54638d4a1a02a30c6190c3a27aaa1dc6192875452e3a0914aa8bf15942b18a26a8bb120c328545b86824f8c2c9913da27a0d82a2cc5630aca2882a2bc5630aca27fa9b4c6a726d15156028804d09b9514e1a090c2a82f0acc86151918c66505c8c89094a8331894a0c54518ab22d6aa27c559160d51362ac85651451512e9ae86509d5f18647579262a89318843b254478dc250842cc54458c661a4c3705443894a4682a20c38b218d50fe0f790b6a87b126498b543b8c3a2b829ffd3ff0fd150e62bd86e0a86f0b0c32854358b46494634692508bb318cc2ec52378c3a48da6a4c5cf0b920ecc6a454338c62506a390c7210cad4ace9598656a86315ec909542f8d4e0c42a16c789256150ae29d86baa8531a848a254278f0a1cb40ad53b78af64eda867c0ef219e0b0a8d0c6872341509604781808e631ef4398815aa847126432654218916507e318864ca7ef1a349fb541d809202b2a0dc2af0ca14aa61be92a8a8331ba432654118c325042a0bc5a70c661842a0ac0f30585504e3f29374982b3054310861f1601305659086231829504630e861b15f9503e8588266a81b15842b285631439502e02480a6a8130d041b05407855e09eaa02c61b0c32305aa01c0e7014d500685a86b2a7ff1eec26253fd88ee120c32953fb88ee10829fcc08f05014fde2f786aea61315ec984885aa7eb15ec90a53f3894a128c61c53f18b4a18649f7d0eb0b794a6e2d2861925354fb630085f5157128560b18a14a7d71f342cc53e98a4e14ac4c453e78b361f6435653e58af630e2697c56d076234ba9f1c34127694e76347939ca7c3008c0128251019e4c329e8c0cb019a4f429efd34306c9353e3e48d4ea7bb0e9498b53db896200a29ecd283224133ce30c8cf2a7af1a5c1a086e2a7ab0dfc9864d258ae22064410926d0fb634929e9c7bb0fd1079e0f381d90b914f4612893cf804e4c3267cc68b0a3a33e49e253cd874a495a9e5c8190d5d34fe9e284a50a3a34fa6abcd5703014f2611185da983f15e42bd8c1ea74b147c9d253c78a22149c5e853c5894a49329e1c4b30d014f062bc8c56a77f045c8ad53bd8fb21aca9ddc7d90b3d1bf637e9120a77315ec2cd53b7a4ba1f3498343a7874e119a9dacd1b21414ece0d680d0a7631d9440c8776a75f146c28e8bf0a75b1a2c85b53aba35a0a029d4c8190d594e7e342939ea74f146c28e850717c54e9628d850713094e8e288899ea743) (q (ReplayFast.packedGroup 6 0x31c601c8c70abd3076412750b3ab624f1c28e83310d0607ac1579569298608fc85955e78f8253faaf2c3710051578e2b886250b92173c326864f0b564424079849f077203340279576abc303e409b559385460942894cb03163a2c3cac9912888772a9421d8ac2a5c7220497155df804e008c8b2919d019a5776986805cabb712ac2a055d786220c340dd8146ab731b9492e8579187d558618994e7ab7a539a894d12915e952de19a94b68b1302fc2c454f58d2a55829eac2a704353556155863c8cc712141ea409b9aaa56e433193330c4a575c2b8809b0b8e19f465c93d4a86f05a40cb81af02214f56337867508ba4f54a7a80cf286d575eaeb80492b72198c99991492b9a02a2aebc663298957463419204a4f30cbc19f83609aab198c3128d5486270b2493c430b86260c2aae4c5431f2956e633195ad8c4a566e0fe85ceab1732e49608650a7fb4ff4690443b956e2a3421d8a98ab1356dc52354eb8bee2bc2795c6572b5a193a64dca8d091e2a62331d5b90c4a4c9c02580870cc6326a774cf2b1dd14e862d48625264e1a9486095ab023e12cc34086cd2b36195a331d4eb04a613d4adc85a90c4a012c04385050a8615bc1d783a109a613248c480e50ca2195c31886cd29820574ad58681121a1a24352958b29064e845d8866317714e861989589274220ec11f91c52b91562e8908817214a5624ac554ebab721894993804b010e575c64dcc9b074207e49d25111a18256acae84c9ba22256e42d48625264e012c043836f0772430408f94eb0ae2566c9408c9b019e0a6caec54eba9d61894adc9327010e13d42d4836f2182047c02595ab05ba194432b86390d9a0c64ade83d2abb355941e955d7ab7216a4312804b010e14142a1856f075e0e8426984c929d613d48c480e50ca2195c31886cd29820574ad58681121a1a94aeb8ae729422c74a418ad5065e1972aebc309268d5756353881d0d01574e31281fd264d567e19f959eaba3047c16e54b98a3a52e2ae7c2c92b7a4302ae6c0e52b974aec32855c9a38e2df27e3cfc7174d571e0178066ab8b188c13455c386de56aa18fc349063d3f1e59d9235178937ee6fd8dd91f8e3edaae0c33f174d56fe18895bb82161a02adcc04b29d656e407280a905860e7c06783d4ab6f56dc30095baab7b1aa49e155bb8bea294aadcd4eb09ea194402592bb01520e7c96055b7964e17e452b55b58b9219f42d585ad05c256ce08f8028ab570b2c1668028ab430e84ad0481d859e56aa27ac04b103913b627a84ed0d0156c6ab593c6ab2715e458e4dfbab2637eaad7d08f20d21b7c84655ad88fa127aad5c2d1005153ae0fe94eaab5318f43284feda06e386411490049c0338047f682351bdd3806115822d1c01569e154821aab4b14742958982a1531a2c85455a3a05a41a41918f668dcf1b843738693067e2f0a9a3c68b268d56860949596a9d753acad08541025215bc31284d90cf61722ad0d4eb226a134cac2559d8ac65672acfc34916755676247859ea9d7012c0518625077216ac2e454bb8af630fa9e3d4bb29d64f1aacdc05d234e1d4c0cb5599867e0cbc37292970655565e92782e1059600a2acacb390c662cda21dc61b0875564e11782231bcd4ed619e832f2769564609482e2ab1f079c128556daade55b281ace0f206a08a47fe558d8d5212cc1688680ab1752743705589867e1b8aac3c57914c54e962b7909f0052048426c537fa97a4e9299fd37f0b1a161c0de933eab0b0b8c17082c9063155f60519208aae738346a58e9ea7430cfc19793a10655146ea598b8d0a362e9aa59c51d29654e96abe95729e574e94795509b867e426a9d2c14f1c291f063e08ec897a34e945e855838af615e45534dfb9fce3f1c6fd558183221b62abfc349165d55f62bc8bb8aaf71dbc41e410382060414340557985a20c32ab8d5711fce08b46fd4cdf8ae2337aabbd165032955d60e58194a21b0b1c104910caae72e6c5dc8ba722522e326a7c5791a9d55c611582351bcd55b6ab68ba6aadf55bc285956f0a4a25d2ab7cb9d0a3225caab6cbb10a1a25faab5d56b0a4214944a5556b95d614b44a755698a3a2f5c29689a6960b2c14285852512a12c165828519129d559e1c494f8aacb1a942f65563961e2c54286895aaabf08e4aaf55618d263122aafc40f0c2955761b783d68c231694308555b82525482aacc6a70bd9555e25284a31751553e1c5954ea9b7536c3b055558d2a139c370555386320b6a331c6950b02129c33186e0aaa355442ad855d1801554661685671821553e1c48bcea45f0e1c2ff922e978f0e2c1c48bc6aa9b15bc26c46138b4e184aaa4c5112a91552e1e58542aa9314ac4d64c218a2230829cec683273919762bc869727320d0441d92130f92197485655478cf612b4a4c55458d4a1a049b3c5af26cd090631383a30481550ea3f8028aa831a44a1f553f873a1372a9ec027040549c634a81332732139e93884e6aa7719a42a7543f8b4a1864a1f46fd8d161bf2a00d4010b7954e62b08a9ca3e749748f9883ca9970cd4a6555258c325492a9bc5110a5626aaa9ac5311ac11a76253869caa67014445d543f8bfa50faa98c75d0f0554be3108619165148762b0857924ea487489b552d8af226eaa95d3d3269154469369510aa5317f452f51dd83de477435954118d0a5042a93c6210c32) (ReplayFast.packedGroup 6 0x476e34291daac3f0ccc6a0450b8a16587c69b563d98ba187c60e51cb835a022407891caac77037c249402b80aa00aab1cd15d04392216045808704f22212b1bc3f918e5328e1f38433194558d60d08136ac67006c210563181b601a288ac695222a4972b17d1c52c5b1e0c93c562b8ac61d929a9c5a326a558a616382f0ac4f0ea498150eba1d64d52b12c14f1b9d442e163910aac4718643f1918f10f653ec0f5823904f5588634084cb05c1587e40c961da4da4be2b0dc6252c330ea492b561783ca0942b0ac5e92b4d337e0518cde8c23186430854fb8c3253ea120c56d048151362b0944ca66b1ba441552638c32498a6b1c62b1ac5035e06b933483ef18b40fb561381fe4e6a7ecd10100b91da60138fd888c3015c3b4445f88c21b5c22f561187c600cc033560f8e9a1c140328005041944e60409138a8931a14a2447cd8b321f34372560d8aba1bb2b05c04f221204b2b04c04100e9146634785190d594ace02783b8a23b07ac2e144c18abe129408b84c1223a4562793c29f20513b96959864c9c1b3b94706814f1e4d581e2bc9136ac0b012c0278194a953022404394a8ac07021c0468464abff05043318502abf7050418855bd903a56f2afcc2ff0d0155d60448087017a0314aba55e58c761942070c0e1015157662d583a10b8d510e2ad9442ab9f149c2958850887706fc1aa41e788ee127a04dc09b087607f40f355a1876a56829cec563273956e68d981b1036e0662adbc34125b5562620f805c83ef16b40fb85c8aae74a542f695698c760942661c0c1198552ee2bc94baa9eb348402e41e78c4a09fc0f38e90a9bf16b4af653c58d52537a894cfdf1c6608948075111a576194a748c27f05020afc1284cc58af6201a645c20122211f2e3e593c48877322c312843b0a0a44a4999932700a23a440fc812909b2331484f4e9188764f1c3129129264e026c645843b266616a40fc8051274e146c34594f5073e3a441278463067e126c203937f24f21e0485286e30c6255949d381f92b6255a40e5823f018a032c10c87132b9d4dfe0ce8199023e4dfaa7ac625264e4ccc02894eb879e0ee2a52c2c9121d44a6894843b278e10ec28d94b929471ddca2ed01d10454ff61828680a78708fc13153a18bee2e22979d2f31b89419e3268c930cad220603183f48dd71c5c44086ea882b1a2c89088230f1220649369067067e0d7c157841527fa01729a8c6230ace505a833cadb26922b7a21dc43b1916026c3128129198a066c0ce81ad1f8e419c1da95a1225207e49d2854124564af4a5293a0a253322c0948fc7013644a40ce506789ba19ec8335129a57a0f52833cfc709ba1734811c4af21813f1e1d08e9f895a13726a8d0a50cb21b9244fd5eb0ca11426311861d173110ee44f8c8b0136189421d9333264e16a41c095e91aa20e7c74884630916125420385090a861c6c36c86490c863a7caec82d305b2343c662819b26a2430408781ad121a16347e3833f20ce408c11f93c08a1308042d488ab161e2bd4ad590c10ac214242a18b150e36413635293c29aa344246a89551225110ee645809b0c4a413421d846508ce11dcafd443ba09a227c645809b0c4a171c1b9867d0cde10ea9bfc089005110ee2a1945d2aa24dfc6a88335023e10ec0cd94370566041c1b294ed0f0253d419f90a52b71413644f8c8b01361894a2e94a3076653acaf48e9108c6101c2a1849b0e36192474f82d9033641349a84e918c4a3a44af595faa9d756d4045960129d5528e04d889f28ba322c8848d51aaa252849bf94a308760acc2a18d5129c553ae2a18e84a9474b348b295fea8bb2b9c5948b27067e1a4c319910f8dc640ce421901d8f1249e274fd01d2066095c74f4fc38c46123c2b18d40913f026c64595f9113e3a443128fc308ca118c1cf849b221e047c860808928b9443e0cd819d209b06b40e54fc38136150cafc889f1d2257a434181751f860b649349053209a40748198e9f1c1a095c11a8a55149255cc5228a470c16158c19794a29f87026c64595f9033606740d68fc122124ccc95e81cb1006572a7e0c1ad22c93a463128e911d2e57ea748d10f0b56107a44fc625264e172433e85ab0b5a354c2a182e11d22047c9348fc3005238cc424888500c6227a741ce8320263a3c12f8fc0a95302f4a2ec0c52951405604695e49d233a442e44fc3ab6e53acac44e97892a5172748c5ad049e3a1674290151d2e09647e54e859d0a095412f8e909d0b3a1412b8fc2a5c74b8c37c55fd8ac2167aafccc8b01361894af895eb2bf2017432492cd2bfe580423195fd004a4592affd299033157f6aff95fcac0302f406382c2abff430408f9299033957f62e485cf0cfa354c1dc55f98c4a57e4afdd30d0b560e7c2e355f9884216ac88755f785320932af5c0cf2bd5322e64585710daa1894afb8f2b01e2195aafbcc8b01de4b340e555e3808a01da645c625191615c4af182010ade1b548598c61266557d616c83050f81578e64585710daa189499390b2a9d302fca7450b39e564aec32741b5836a051a645c5710ade155caf18c8b21665722af9c2cd2aed322e96695e30ade15c464586d50136189416c819522ca44249998c930c99578e2b786d5013618949938c932bc557c68b38caa99274aec64955ef80a2171aaf6c6250b9157ae06182c29103220420a82570e25))) (q (ReplayFast.packedGroup 6 0x21ac29984ab29da23dc0a2486b802a00740968441017a01d406281c9019200841e980c7010e007c044886b11ee051410c834f10e60b0c7a28f17117223a42ff8d8d10d923de34f82c9062e375418784f321a921ce39380c7018a007c10c886b002a00740968441017a01d40e480c900420f4c043808909de3c5c4748e011b1a15e443b486b802a110405e8075018a07248b680c7003e086400e8015025a3c5c4748d9c898308b411a8ed088830f2c34f80c7017a021c045872707fe14dc22086d70daa1af418b84c12aea219e16c827f0586195a260c0c7018a0d3c043801d017a072c00a8089025a23dc06380c5069e00740a380bd03962114435887310ce0cf40998f0488830f2c39384030d3e13042204d93818e03141aa8087011223de8ec8e7a89831c9c00a801d0a6e031405e81cb010e007c010937f025a051c0638317069e086426088631d7e2222260c359018e007c18b82190e4e005406280bd0396021c010937f0a6e1414064858f09823802474c22d1b250d6618b8359018e02f49ae915e898315eca7f88f710e613044744f17818e03141a780870112222c431833f1cf53b3e12c82571d9d3b8e342929a9dab18bc85e47fd811a022c04487fd1f013aee0a78ee29ce739cc79e81771d75364e00e8015025a031405e81c3010e364c06380c5069e46d44358867108a0cf478b814f1da93ed6116823504663ed28f2c5650666524a73ac23f1205364e8f28ebd1b2305dc73a4d8f9b225abc6c782551b255abe12b82591bad35062b28d409173021c044819511723afc43c56ad9c7e16e47254df59bd2089c6ed4dd5818e03141aa4d919b22375412f8df49a9318ac6a448ff8a6e23fab55c62b0b8d5aa6314915ea67715b41d7933b1ac55a9e30d856b0ec928062b28a00a8d351a493156a58aca1584515546f8aca51bab51c27f2d430394053510f867e443ab4fc3390aca1d92b4ec38b24c542d685a85bead3703e40d48136ad334c142f6420f83a2089410747f58df61fd2b4bc6ff00c9114e2298ce8ad2b069caf056938b464782b08c0dd2c2153e630c94f8a75f4ebc5e956918a562692b47c49d0cad5a363538314ad17140c29892c08bb71a6c2ed56899aee4e2c3275687865e0cf484e835f0472501ab42c32f21855a0e0279584ad0307bc994567f89de1c8a9e1c3312785297600c8a5cacfb0b2c16d56298c5a1722adec56d075e135a96fd5bd00513c9e2448f269f7b0824b144bc195c608fc5e04de19f7a4b7c6f04fbd9f7a08a41128fcc9f7b3ef41178feeacf708c41118df0acf3036c11a9554acef15e498c44e78d2a139c37256758ade590a070c03f01c145260249148ace757741b8805cace3013c26b51ef894e47bab30d6611cf159be31585ceacdb15bc26e538f89564e3ab35c349166d0e46019836908660e44b34c0d500d1599e1528250accb11e41ec513fa13a0cf489f56638ada137a922c38726a93d1e9eb92e5248939f67a381771cf959860bb8f42acab00c4b2a565f846a01b2b2ec21f04360c0c8ae565b80420eea04ac02d012900de01680371bc1596607e8136acaf07941255655845e01929b2c3f926c9594e0168066aca3024c4ad561d802e5872b27c2c7065106f60de814aac73020c0408e66ac3b00941dd5555850a0af2668c0ed19a1547631685c6aa0703a41904a138af2284a7cfcf9f1f410a860ef82a10431507e2c28197835e065a0dac10703694fd623f837707b54b2e2e992cb0ea21ec4301448186e212028f9c0ff029135de154821e95fb14942b48cf695f311ac2494af78aca4852524c6a12a05105628891f287e71e241b143578ad2045c26242ef85de29241ab869f0d4a2c0cb278af886af0bbc524841515920d5c58185fd0c022bf4574933307520e0457b894d0a4a42fc40c926d26922bea1abc2ef149210543938ad90a0a0fcc57e86850bfe2ba4a848d0b15f22bdc2b083570c2e0cbc9fa4357929a2b24a848af902662b643748d770cae1c84966911706ae052c1a08f049aef2b64a848af90e4e1414245859f0faa4294a4243f38e4e14144a68ad90dd2292456494c7266618941008381283e2ba40318d770c9e195c318848b0d2e0d04371883d0f2e0fca6bbd5eb06de35dc1e9541fa6660fec39342ef9492105456488a115fe17dc2fc85f30d3608245818ae915fa542431286e915f2507c4a6813305de342c8a28af70a0a1a1c25185612a3a19ec2d086752c725554245859f0fae0b1c40855558cae1c84966911702963bfaa8ec6250b924c0c9c281f905a6492420484050e1a195c3908681222e042c77f42efaa122be44a6813315b219b4337930307020ea41a0949b15ee0bbc2ab850d2c3a1db2a0fd50915f21ba431286bd0d8619bc282853726062bdc4a6857b080a128c099941f2aa9105620a916d1605105652485f715fe1a9c524841515f25474581964f8bfa180457e8ae926660e041d48af70ac2142a20ac6a7082a54745814415929a0b244508ad9149217dc2fe860115fe2bf457485a926661894a63956107020ea43668af70a4a0cbc20a564d82524552b25c68d0c661b823f9c7f30dc91cc639884c4a8130cdca0456498a5614744a75647961e147c4ad5563960a558aa86c2c92a1959162b68466ac87427c26b483f8fce20fab20c3330ec94816341856b066e4812b1fc0512029) (q (ReplayFast.packedGroup 6 0x3e062c78e52920f06fc4834f4d81d60342147c083051e47ea764c0b1016e11ac236846f1c9a394c72b808d27ea3c9c7648e449e970ddc8624cf186ea33c20f0c1d703c20b827a4ce431c7e391413c82550462294279ec0dd00d13c5e3559584848b0a441224f1185f6391a03dc3fd00f53bce041932c916f08ac72a47b19c7a06cc729441b815e174c11592070ea21dfc20d860f0c0b4404726441b8676110463b846f08ea393c729860503aa390c151841b1c7918162e9822b050e22dc10687510f62181489588430f1247a43b392ab057923962e98cbb11c93bbe17a8e3c905311fc2e9822b1a2e390c0ea9207116e46dc12a86ff1c7e440c2228e4b19ca20a46c54cbb8002002c65d4ec98ba206cc24285e91c823954143822b088218ec20d80d11c9e03a46c583ef1de639347778ec89de70214235931e9ddf0f2c768c48521ad3b2624281b31caa110431d80d101d2362c2f48e4104560a1cb3f872309fe38e42eb8d7f232e46ec72445d79c7235fc2eb4eb5845e38fa74ac6df1ca539de9e38e758a4e5692733c9210a3a24b272ec2db22aa3966026812c9c0312acb454de58a3a2e826f0c235045e3f7a6ecc33f177d375e19f83491669374e19f966a89e313c427586809b430cfc1a48ac489fb13dc27e915c9b3f3e546e281531e05364eacf8d85867e1474abf4d6582a6055475a4d41838e05c40e04d3f9a7e096412a8e5c9a7f396412b8f109a632b6c28e8ae69a575924b234c49903a35c2485c14312131aa428149038ae2117247ed6611d8523de6c28eee91e723cc77984331c9d23ce21a84291c9920d606e883511d923be24396150bd2009c1ed47ad80a20efa378c0d5237d106621488ed0c1e1eb4378841891db10a457c48e5852a08b498f48df8a3a2a0246dcc490bfa2aaa38ac7150925235619b8d40918b23147e98ffd044a383a462c8c5045a089c6ec48c59f6e08cc6f348b9aae240d2454c33f12b9229674a92dd1b9d228e113822d1bc5225e7be82251b9d22464488f69045a36fa448c233044e370243ec5610aca2742260cda10982369c1148eda898313041158d9e90f3378443e8fb510f2378443e8fb51bad223e10d8314911703b4b04487d9bc208c411982271bc921e61158dd290ef1a54a6748718c3e2ba22cdd3df0b3521be19a833713c5218e39f934890a703ac03c47fd8956518a305c6832185182631588f68883182448184410c16005445c8087003e00849bf86090ae202240ca81290226321434187fd1e8a23cc42e88c511520cc487047fd8c12110448485fd112d1826304860b002a22e4043801f00424dfc2b88c850882218c4478087011206540898129065e186c437861b08260cbc34187650f061ff41b046098c16005445c8087003e00849bf85711e8a02240ca8129022632142208609114a0bbc45184131a7d182630580151172021c00f802126fe15c47a288c5011206540948113190a1104341833110de182442990e111b521be69888ec8c1308fc198860b002a22e4043801f00424dfc2b88f45118a321422086831a5622e4046808b0826021c3058015003e00849bf85711e8a2314044819523d618542d086090b9121ae85091192139218e44584408c17182c4318441111e242c45c8441011a022443585fd112221dc44b486b811a022447e88771211219611f886a90c7182c45c8c8508821a0c7a288c510c621c4437887d10ca08fc20983310ec235943e38665249921c645c808d011221c417788a910ef104c0b18f4890e322e44388877012622e4043808902c6399243bc23f11c921c6045808902c63d02435c0870116022404981631ccd218e043808b10ee237c45280931cea39da42cc49910d5182e3138441011a021c00e80150c16118c22f856d070204b443183a510e221644778441237a186445c8c850d060ccc3ab87d31d4e07ac17082c91b2521c604680870c16117c31384630ada218c00a801d025a22e4044887110f221da438c08d010e117c00a801d0c4e118c2b6812d0daa19341c088b9011221c443cc3fb1b1921c6318844110e24d243d990a52ced218e00a801d025a0e0445c84410d56021c01080892b9e150c1de8d8d1e8a21dc43288710662482ca21460b9172110435584992b9e182c46986010bf6218c47e460b88821264ae7862711721aac044860b10da058c7a5854311ee2352305c4410932573c24588b9190a1aac341808d0116022430085fb10c621e4b0f816312123d243058f4090c7189c043801d002a022447b812d0a86218c6c6d19b1d9132160438021002a007c2ab856526fe156443b490b90f217f443148ef908a1494438485990b2149447748f78ada0ebcb0148e18ac6156446f488f888223842fe888e91d3021c0458c8491ab110446a85fd111923168f891d105dd22e606280bd0395222e46285fd111521ce80e86ca88831104482844110e621fc2ac8861018a02f40438089119e072ca54832f032a15bc2b8811311ea239c343911f0f761dcc8e8861f121521ce06480c5017a02240ba81c50b1a15e40b18f4c90d7023404383a508bd219e313942288830324010801d002a007c22092c32a120f6a220c69f10d621cc35e8441017a21ac00a80c50042072c043801f01120654439937f0ae2319c8f580c70116219a439c6d5295121ae064802108820f4c34f80c5003a) (ReplayFast.packedGroup 6 0xaec24986230b2e20ba45bc02504420f6c2c78e5309de041c7a48d8b1afe138471c829701ee34e4302479f8e3e39022c7c60f020e38e40d4846d0533009411083d5000a0b940838e3900ca163c72082eb053239244058e568b1f008c10e4221800a0b940838e390046033c06182211c820bac72492211c790a661ee8f490f3e362a002c005090a394c0838e3908d206a423c8e4f0c1e03dc14b847f1c9a02142bd9230800b0014109ce4f03c301949158e3c800b00940f083d50ba20f4c08382970c1e163c72984ef1ca23d246c588b7197635fc1f68e450e5643c414c82430e0a39040338005042522de01281e107a6163c72984ef1ca2041c65d90f11afe0fb438288388b1f183c01281e107aa17441e984b309c2041c71c829701ee323c0d4846d2462020488f8e3b1c8204342f541e1820e0f740f090f10e0a3d246c5858f1c820a6472288391afe0fec084c1091c9520e6905965f1ca91ec61ff83f91afe395496a8e4a8533008c0328299053622da2c7cf491b16078487887050e56090c1ee82970f62163c72280b10531163e1ee82970e3e163c03447b184521ec42c7c005041507860838e39107206a47298e3d03c2362c2c78cbb820e38e407b84e109de35fc09c458f80ca163a41cccbb1c920f740838e39052e03dc012801d027a04d42708f4907b6362c2e88d7f07fe38f47278e5520fe183c764883899770f740838e39052e03dc01281a7254604d427083db0ba23d246c58d7f07fe38f47278e551d92183c14c8839907239042f48650907308b465d87fa8533041c71c8057052e03dc0128ccf053e0a6c14e82991cae39047248e43034e020c41c91fb0c1e393c6ad83ff1caa174c32a824308021cac6c58d7f19b5356e1e983d509c2174495191990ca9333e00e8065199d31f67da9304916f31dc86f8e569073477c8f4813d107219520d1cd8b0213339472a4107820e38ec6ad81091cae0aac1528e951c9104260838e3b1ab60424722829d1c920a6474a41099ab6033c0858109004a008c64781a31c8217ac1ed81410439180e11a8e54834722dc90586031ca611d48f581a31ab6033c032879f07ba31f472a84f311cb0fc4728479f91ca3952301d20b052e009400b8023226611bc23991071c9e39342e884ff18da58dc7a583dd1c96362c72a8ce51e9a1c1c37a879f0576406c3015133a41647ac0d181071c76020414b8d5b019e009427f83db07a617441ee931e8347356c06780c1020e38ec00e80b7034a068c7298e3d1c9231d40f0907f054e395c6c58e451c8208a403282b91ca9356e8998d5b1c91441e084810708ea11cc7298e4d220e4fd2899c1071c76008c1288e958646390a2f5c5e50bd61a0214bce950506008c10c8e952266395c14b91bea2673a54141802321bf17a410d4e959c8201941498e49051a46cc7214d5ba30a391a689c065028d333e7da80d098ef11bc2398e4f25d239323d8c2292c611dfe168810b27f909ae14f9242833f03b403c406580ca362c0cf83dd04d501960cf80651c9e106e1f78e54833f0194727819f08da1ec20cfce3d00ca393c307841b237a39040cf8ccf035a06c46c58e3b1c920204149931f0e3f08b472a460f81ba47aa20dd1eb0ba246f4720819f019a032c72a88e50c7a395a032c06523d509ae05f807880cb395403280db1c8a1dfc3238e5680cb46f4720822d1d2a394c94d819f191e440472680851a2601943bf8c771cae476472490df23d209ac71c84f3292e009465f8e4684d70a4c17587fb041617440068d5b204901968808e4d010a46f4720822d1d2a394c94d819f0836395c30792d522ea01947258e3f000a162c2e8871f25a20a34135460fa37a390402c819f0dfe183c899513f865e44fa689d1011c9a02148de8e41045a3a54729929b07ba0ffc7288c7700da1bfc38191cf21be39240dd81b71c7238ec2718d132c69183e143860e91cb08b414a88e4a5371ec406684711c9a0ddc986524d8dae195a905c0db23d738f40f08d8aa3b306c471e51bf9e2239228ded1bd0efe395a8ded61503be390c71e81ad036238ec1918e4884d739141358e429d2b06cc71e4c779afe06bc71e482988ea11bc2398e531c9e39341ff967e8eff38f40d88e4903663a523a8c2a10106390a307c6471c89106e02a82950ba61c7c3ce80052d2d0ae622080d11a2e0a0c153829d1c863904722808303aa0ae410680db25a21d4420d877f07de31dc727860f105239328ddc48707b5461e7da8e449e93078471e430781de1072154c3070d020dd4085909f0969078672a8ccf01d2078472981b30882121406882a9260a01e4200865083c33d2466781e12c293d2672b8ccf230e1b7c7244ccf9c8239540748ccf1cae46ec722834b00f201c471f83dd008a089c7a451bb9caa08ac074807902c20f741fe8f4d9c7e3d26b5692ca999f390472a80e91e9a333c03c816107fa5ab4a628f48a337100c03c4f4d9c823954220829f090e333c83f8f4d1c8639240d683231c75461e72382a705f64b5c86950f389de435a667c48701d2022c92f82a51c92034420e8293036606b471c8e531c760bac6898ccf0e56090c8c381d10416089c72a4ccfa55e333c2708e51080643cc00d9496857311042e982b91cad461e0b08e3ea23f002400592f0a1c3084c8cc92aea18b0424add5035a30e01a27dac0ef1c79)))) (q (q (ReplayFast.packedGroup 6 0x202a12ac51d2d21002e0058e991d0e0954749480b8a26147c61247b18af630ea3cfc1ad23a51e7639c89a90a0e26ca3a8ce0d0ea23adc0aa8dae8ea3054c0a88da28e7314749d14735932214744ce471f8196086a388cc951aad183e25595bc8c0b0e841da84d52b2d180e166811f1b0d175e19c8623012615aca0744fd8746598a20dc3a909b619ec98144198c5a1732181c3f90c990bde17984e3226d0bd611f82c706920cc419342ed8c62506c1af42b9868252da142c2e104b30e0488e4221870250f2109c33b215108362b794b084174f3404d41e1904e06520efc4a30716159c25f41a3880e059e1a58656826b005c08f94c0826307ec09582e0821300a484f839d2cd9041e2b094b481eb039c05240b78c5e55f2034c67d0cde0c32032c2ab20dd00ae1a488a8801b0104657400788da0364217854902ce1ce439a82ed0e22105c00380968017002c80b82591f99002e12f82571f89002636a819c800b440422f40019c7a10640778e4500020a2472482851c860a2c72b82871c823c4484c400183c210640698f491b16000400580051c7a0bd4764846d08de00247298e571c8213bc08382b8800b08847228f491b1608a472082211c8a00047a48d8b000a3ad2005c4191f6a0004172800b1c82084c2368e53091602dc0f08e390832034c7a48d8b1c8a03d41148ec9232e13bc6bf400b88323bbc004cf491b1611b42378e531cae17a4098400583ae10640608f491b16086c00286031c89001620c80c100ca31dc2f48e568003000420c80c100ca0d52000c419230e00047a48d8b000a08bc11481091c7e075c72040058832034c7a48d8b00aa078471c8e49034e00148fd91e923be1e7437f80c30056392c0048e4105d61fec09a85d1001a4a8c2708894801300047a48d8b001200c471f81d70832030410c40098002078471c8e49034e3d246c580550832034c002879d0dfe030471e82f522de01a471f4005800239240f08e39083203040028083010a002c7218e4d001238fc0ec963f1c96042401586ff236e04d48b78e40826b0bac1054109883203047a48d8b04520864720402b88323d246c584fd1ddd002600081e11c7239247a48d8b045e002472082eb110d00263a880019c9210641068e41005604247258eef000a020c72181df010a393420c963f1c7e002400082e503c238e40d380d301863d246c582211c8a04d46bf80690dfe473c95184e119d501a67a48d8b045e1064069841b00d104d609a91932ca9042620c91870056020c721841901a63d246c581090e0e1bd472a82350576094c39941099e92068a015c1e11c72069c20c80d31e92362c02a879d0dfe084c110802b02123912015c1e11c72069c7a48d8b0832034c05e8005191e08847228e4705ee0c0c2cb8e3f006208bc20d802a8b2f075c678420d83c238e472481a70832034c7a48d8b041a1c7c990420d85ca078471c8e49034e106406980c31e92362c6bf8e3d05ea03bc7228229041a165c6758e4a8b2f00cc27e83e300561bfc00591b7041508360f082050d520b2418a41e1841a13fc72984f31ca207842ca8e4e8b1f0dbc1e944fd80660f8c79e449385a633c220cc065039638f214cc03307c620d214bc2a124e609fa107c20f006240d2135d15d0435088603292991c7908360028d1282630194242813105363ed49454131826239441f68485191e391410683db09c213fc27e8e391afe20e437f91cf043a086c17282a70276069c724420d826239441f6860f004e0d9c1b783771c96393423591952b4e390c20c8e56826312149c9841b09de392c1ed93f5006600847268e550262391411a88348263019463e41079c72069c2eb40af87d224d2036c0f304d500167a48d8b0442174400282e5020e38e414b8025003a124c72082eb1c920a6405781a9034204c47298e3d1c761214677907f1c8639140ea8229041a46dc37f806d07ba0f4c27788e51ca90a660838e39000a124c72082eb1c923d246c5829904421744172829700ca0d3c14e82a31c8a390c90582291de5124e7a48d8b0532001417281071c72015c011928f0542086472a8e451c860a9c90582351c92069c8b9833d0dea555214cd1eb000a0b940838e390046019424982991afe20a472b8d791c820bac4058e48892711a400282e5003a008c03284930182395411a822d1c8a4c14720449384321e7a14cc299016202dc23482210ba2041c71c829701ee009403683dd07a6138409b90f12c1e39042f48e571caa20a447242998532393c235860485734e5c7244299804a11a407b80b7020e38e437f91cf026e13841e9806507fe39442718f808443041c71c80f7004a08841ed83d509c2124c72783ff0802362c6bf8299016e02c409b91930f610a66012822107aa124c72784011b160fe4725803307fe041c6bf8e5507ba0f6c2708e3901ee007403282b91ca606a409b829921e2034c06d870501a23914035829b045a390215cc4931c9e088400281071c72007403282b91c8a108c0798e49260a0bac72042b9804a08841ea84931c9e10046c58e55020e38e400e8065241608d414c81a71c7a392417a8c750572395a249c02504420f541ed800505ca041c71c8297003a163c72984ef1e92362c6bf88b7016e069c71e8e4920fe39144838e431b16394430783dd191a3954b2f82350e0e1c2437a87ab2cf2) (q (ReplayFast.packedGroup 6 0x45a42f4953e9e6b10d479a553f808601c4076834b0ca154ee1a08337102935ee01a81771af549fe07f927f028d3ec60a98fb09ef7054c7bd4ebb9d76381a946c683251954de86d9564901f02044074d2397962ff41c48c1299cb036c11a8d2319c9429e85090a727ad54bea9789dd0bde2762a97c5f30bfa28faa91c66321b53eae7d585951f5d3b3e7678000a9f32074afc5181a3020652a73d19d0329536e8aa8350a9b313844c28513131d5046316941103ee49229ffc56707164ffc63e54d1930a26cc2948be2a99f19cc33e85eca99b118c9ac845ca96b52d460b8623164552d6310861f160552c6a978b230c3a3172886d5bd0cf6358a673c69319cd3ed67da836099330cf464c910ca9571a14a7c5493a38a1f241948669215951ee0dc91a28b070cf42c151598a5251ea8a5d14b22b151fe28e9020a8ef0054b2d54738d1a17dc3575463867e50e2a21ca170bee2732a20c57927790ba606c82e89d3315e474c4eb98a4a14b45074da59b4a054c75c543986c24a7694e8776a82350442e3542382820442a0dd41b0bfa18045c3541ba8e629daa08cd2d03fe173aa07c1f729a13a660b1855f1d313126063881d189144f61a0913c9abf0cfca074c498d52357c624540f869227ca239c47324610ba6217846b05d1500e2b28814a7fb0cf440a53ed82224d9a682cd0510294f7e76596251e1528062b08a00a7b7268c30c89a6a78f2e8c3198ba4a787490c5dd4439887206029dec33f0df9481e33986790cfe585a8ccd64f064e4a6c8cc9206a76f19f433986790cfe0794ab9410d821a05c2272c4a70b0213929d8c349226d4e8e34784a70aee1ab4a9184e4a2e7187c8b9512d81e244b2858c69321611ce62958738a7331a54a1c53978c3a4f0a8f7c55d23dd4e4e117967aa6d7036cb2f534b8366072a99fc46f2c7543fe11490fea65f0ffc965513b84de44ea879c48521e54cb60d7922aa35f15b4a9f46eba35e1baa47fc56d11fd4c3e043930ea6430354b29531f805a59a26b6c5311ad94b5631392d49be706346f9531980fe58e2229c0e708a54c1e36786cd0c9a100435888671a4205cc327476980421da2982c2c929cd1b9e98c86e68cbb156432e52ff85a256fa978c6291d214bbe244933ea5d3187ca0852ddaa6e52aa93ac55b24e94b5e167947ea5ab1ba4a1152d18bf64fb274fc36f1d3d4b2e23c880297b715ec5ed52c381c633a2955c3f918cd4a8e071934aa28301348a0529b8342596204ac2570129345e0db8d16854b0a94684528f8cde19f433a8daea4e7049c0909366a4df0e9422e51c386de470a922c52b277a450a2a6caa30bfa30c2218c77328861f3c218854ca48749e491fd29d1e99482e250867b29b212fa7e2c5331f891f362bd87cca3f71a8429986baa3d718a466051dba4ca19c468551d98ede0bc28e9c57b22393ef634d8fbca317086c8c585ad0b914726312968e8e63045c398479b891e1e6a8dfc57b0692484a8c9c133232546f6937932ea32f15e43e6479ba48a0e1c3cd4895912a10328c9c349058e4452891c617224520d641a938ca30f147c98341e9842a07a28c2c66705e13f961638fe49a7b1a1c69e51838d2a0cfc95292e50dc945d62af816329b545ce2b39440a2671a0c9d845db8b46176a896c47d00c93bc61db8ef0a2570ebc999511da7324b94a0451078c32188457250b18b4e48fa134c339012615ac858826897a71a143438bd2a1d316c412850df83fa561272dc6232d3d395e1d293029a7f395c69f8e5aa13316a4a31506f861e0c44153826aa08718d437c82270e1940d61a89042a0370c5c65844cd899a1b6280bc5a318f93f362bc91429f8b12ac6b084d71f7f013c1b783ba9f770b24ab04fb5a25a0bc27c0c7f10bb53dd628393b69ed7015c02a81589ed3517469b4f4d8a5634da7a5c5ff14e5184e31986129e93141c0ef4f2f867e497278ec2c90d013c462b392129e1f158ca3b4ef385b20c4266ac64519a93bbe33e82d1059e3b2692493029d6f1864ab34eb5874a59ba74cd12b107647143e4953b06513a56198832f13c11e9634387a49d2738742178e1a9c9f397c7974e499c92393c5494e57811e34fc787825f1e39395665e83d29ca70064011812c9ca3008c01394bf1a920ef2727d1831c920e145434e4d824a047c9b34e4b809e31ea724d36b2305391e07180aa9c8b012c63d4e43a61a117a1c9c2330b7201ac97f8392886310a421888069c830134024819a9c7f04149ed47f59f7a1fd42ed4e3da94a550a39bc6e90e6d38ee696951c9c7307f4acb4e0d808e500a6f9c0e31bbf011c0534daf997a0f5a302c6d70c0a43a41704c6b98d61af26d1d5ab2bba1a026c5c33f166135fe2bc92ee9ab7188c30f8b168a9f30443118b1c88b715642bc845b0a9d355e28e8d109a7334e46ab8dc3044a3dd26abc22f0446370269ccf6b1b7e08a47b44d138046005c1014cdb808601da667cf6f0b723e9a1bfc37f083d32ee2b694fc995f187c30c8c0e914718648ed4897912e40447f082251c6d225e4518df304663efa448c891112d323e7dd822d1bbd225e44b8f72991b56ac17045cba392172a63ec38b26a931de1d8934c920f16a4a6648e58daa119a45bc1fb11530494170488786c21e242b586ca907319842b48d3c906b50b43f54829a08a407c1918f5c904f0ccc502480b8a56) (ReplayFast.packedGroup 6 0x8542f288ef0d4e237c16493070ca20f1403786290c9a1b5416086ab08820a740388029081a040c212930d2b0a4a04231406f88820b0c03780290406040c170429d80325b5a109c6ab2da61e7414e86310bc2084c274406f8882006400b806f2db61032274c8df078a0b2434586a72bba1a0489088170f7e13a42a6d6c92cb50a7635382c92bce5b4c34586ab0a7a1e7446f84410bda19442d882af2dba5a3419d9167053a487caf896d700e2397c20681131c9a0e04a26868322422064411926d0f1213142a6937b06be1d9430c8ba0adbb16c416496dd259a04fcb6b9366adbb051c68e80ff1a265612b6dccf12db3013c17055e791be126424596d30d161aac3ce912110421f6ca5e859ea1bb4374af356d783f60b84b6ac04725e15b4e1e588deada3122c28293bba77634dab5fc62905011da600d87688f874ef4b5f85fd0f862eaab5fc7c314e5596e53985fd1755237e46f86ab0a822614b5f84852cb55afe46f89850d561504b5f965b8d4e4d5c38d965aad9b19ec2d7967109b15afeb6692bd1f5959c609596beacbf59c4b2f8beead9f15bc33d927309b15b365ed85fb27c9391622e8e4508c55b2e32680c326b95b2619f90a8aac30cdc74a5389a2ce01e2977c1c71f29237e46f8f692835242eb53960d1451237e220850511be4e2431c863b0592242c2f492ee921712ac48583cf199203448b395dca713237c28283cf08820b24ab0938902464d9caac8028a71312ac9c484daaac312ac0958131275e4c6c36b86d52ac159c6b2f861b17914ebeb3884d891bf1aacb6393af0bfa237ab63c6010bf6148454f56c58dae1b5432756c3a282137257bc33715ed5b0623c8e5484d3188c13456bf824600a2274c6a7094219fc18a812f09d15af609393a4ad77048496f56b78c6242a288dc52b0d163d349ec8821046a446ab5ac0ff0621593e2bd950eaa8b15ec2889346896312c4aa251cb820204b28ccc5610aca283a897ca1706722bc2754c09d07753a662b891ca942b0ccc1a496070af2058ca49883a9427146c5c6832f2d6923c61998e988dfb0ce4a24451b8a365accb3096b70dfa23c4295896e91e32854163869106c250e489e912f1f6a1e0c2f785fd09c6490c47846fdacc234dc37e8819104647143c4964f1426058c93c8b84942b28542c148f1a38a466228dd6b70a363aa44b7852b11e13aa67548f6897b715e45ed4ea98a0a15bc75494d08a375adc28d8e771ed1146e28d88f191e25ae62bc8b84ad6f2cac921895ea22b04cc88a52fd8af24bf2b5acbeb171a2d2c2bc913ca403058c2af9200aa43548426c54d3a9a6028c77e45538ae2154a50aca1517c954de34b876524261db441d857505e20bcc3718205025e18c4a9b56b3867e0d2459556b183ca093a8f0c68523c15abe31094e2ad5b1594946569780a2427a5f6c5f717d95a4611f94fa8d3b058c34e568f8b4a2e2ab45c4ab2a8959ee84f84d8acf31b5c1404a0d8aca158c506567789ba58d425784ad03f607d401455dbac3a33c27b6c1af02953bf62b784d9095e3f026cccdbf1ede054c77e4d97844a3db26cacd951b3210a421a8d969f833f040cd54d38ade136426f84af095a0eeca69804b1f814b3e26e95db2ae13f960fa909e867b0cf49678fe4a9a7534c1dd54afa95e1612b37c1b5283d54860949520a95f06dca5755218cfe5482b35ce5305c1424607280aa8eab07bc9c682b30fd61d548485669866e0d92192c3251515598e1c58980910f0cdc443486f90de27f419c8ad6acc30cbc19989fc90e31884438565f8c3e18645e651cb8146235c98b8cdf2396066ab2dc2c91ca94ea68b993a8acb3149490145538146337c0cd840f0aa553be310861915e545468a894ef29b9553e31780a304fd5366348928ca7a717f42f78a88a40745cc901507186620cbc56b4f63a0fa41c42a48f6297b32f64aa78bf083bf31f49e981dea9a35364a68514da29a167a7e0cfc1033959561ce9124ab670494ad95653814615c446b819b25e2008c7e05559842a5562862c0ff028d3a4e86281469b2b3a4c6ca5649894634f2b23c1fd0c5a48cab1fc61f2c1951fe089947eac6b58d4170500d8252345433f966c9fbb04a468a867f09b138c67ee8e31044a40328d4c2291e35124624891a8ac773fc4703822d208949be315926eac731a2c2b5928c9e4317cc9914edf9e423b7a7c4cdc31e02054c7c44d3f9b1e3a140a98d3e914b072c45256378c4220bab1ac67f09b936a60998f089acb35946d481511b3958c60949570ac4b08bc1118de8ac1f19fc68a5603814618bc14055f986823dd29a1d34306c543ae30f85a321d5486609492192cd956fe1178deca37b14442bd91bcab7714448de54d3809e534aad2c331066627c2abed57d2b4a316c2ff8bf4ab4b17e42f98bf0aafb2a3455e85f1158133660288cd8a67b18ac1d7856d267932a61d485370d761b4c36a8ca8a12317cc84855718ade137a6a6c66f0ce214dc6a655618c9a193cab09414aacf040c2679140aac30304067849f0e4155562d681d70b91550e94a8278a76702249d9476383de1d8c9cb55198af23142a52c3bd077218ac9934e6d80fe021473653ed82c654629e2c6850d0e30ca96fd09f09b93cd69e292de8f3b202c3ce4e61894e2e7a1bec37d2949397e33d93ec9c9f397c7278f351cc154fe02180710182))) (q (ReplayFast.packedGroup 6 0x1894aec844105ce4c3c979956726054a3e30085f52b3a2a521b9c2a905f21aac037809b0c4a11041b994b929ea51d4a7581c70a860b24ab085ab25661f0417090c102824a3a959c2d92566173aab0c2c90e361724afa8680aa8b114c32854f5855252e4355806f0136071cae453a1a74229b29e1c6a90956178a173c67d05cd4da622085cf0b920ed4696530f8b9e172426486750cfa19bc83742f9a786261498782a90d5601bc04d862529d61c6ca7a92ef05f20c149b481f90402551401283d693c727f44f192b1139955162208d2d19e24c0a9b4d3c329ea1aac037862501364c3c4c292ef05f24da407f82e08a17142c4e954f580de1894a7582a928ea1aac04d81c7261e4f0c4c28d9f0f820b64aae85cea9d7336caf185cea8eb51d42fb8601131551d649a85f51281231e1d788c72b790b9e33782e6a7874c3c15486ab00de183c73b862508824f0c0a0936919b61c6c9e9d0c10b563eea9e1c6250882437498185c92bc61c6c7dd4a0f941e18044e853698882173c1cf8d48a61f1aac03786250882150caec83af267a171c983c5ad2ce10b9e18882e7061d43762d595229e570a6cb2e44958936125406842e7aaaa4f52154c6ab00de189422086a72666531c2d4805105ce15044c282a92bb2526410a953f0e365af2154c06f2666531c154853980a23182154c2e70d5601bc99994c700a216a4353809b08820ebc1cf8539274e526440e82152a7e1c6c2c3890d0552071c86e8fac85cf1aac0379333298e01442d4862508820f4417394eb2bb212ac21095d50d9a59cc8b38f2b00ea05ca173c3d12666531c1d785431cee4c1cb39871b22ce0b9a983c5a908823eea968c147061d49fe19a833713d5487e92080e10819450e1988ae097fb15842b18bfc95c70cc457140df99f6037a88dc51d13453dae1cc93a49e9b187cb1541159e9a208c3c488210fb61cbc19b91432cd2446c2bf857d0af608d415882b7022a48c40ac40df9e9a20843978f6b10461e243ed868b0aca0cdc8a18cf70b3e4f641b0857f0afa037c1a182610c4645fa037c06f11bf487c46f927f0bee4f0a93fd24314ed487e2f785fd1282490c53c5161a2c217bc2fe852b1281458629588dea1d343a42bd8642a1d315ec2744fe5977617dc53b4e9586663a52656c0270036080a5f6c5ef0bfa187c54a4a938bde17f4274939d1529237e49f85f71379190e55485f7188118fe60985f7152513a635585ef11b5133612a85f70bde14ac49f44c7a5a24f4c9688bed150d05c626d85310b0d01be46f806f0796161a037c2c900de237c353844102e2131c24c849d09d204ac09181291c1a01c49b383ff260e190c31f86470dd6133434044e991be131c0b8833b059201bc1fc84e909563f9409895f121d2137c65696c4a1d3237c1ff84c69fcb01bc46f8171098e11041fc84e9095a12ac257867b067600a4aac8cad8c625b5a274c3ff09b5131e46f806f02e2131c27486a705921104095812326ce04a47f29101048232b27f2d16702e132b66ef8071081a132cb6d868089d31a9c16484410256048c9b383a3099e522c34086cf0d9a459c32b807102e5131e27488df00de131c0b8454d82623f92263c6ab22ce131c87480710819131e19d854d0882141426396772be25adc32844e989d2110446f806f059205c435383ab07f6178c84f9559079618c419d96d68bc71a0436884d889d3237c0378171067619ec2a683c909d1153626d84dd0a0a1b5c36a96b70c9913a60b882c900de237c1d5844122ce13a4328863b195a487c72f44e9a34a1d4c0dd8e5e82e30b2403786a70bc615340b884cb1fb21a020b8c06f11be05c4109d101048105c6353806f0592153446f85e30a6214140b884410792348402e8681098e1324b3b82130ca218c447784e884271a9c03782c9182a348402e8681095e1a2c15792cd1d265a3410b930f222e45940ca91211046084c3c4947519ee5584a4e454d80de237c2f185310a0a05c42f284410592237c35386ab07920c54b6e854d0ca1178e0b888df00de0f2c2f182c90d4e11049b4812b22c2133c84f840d042a49fc18a5161a2c21a041e494f4a6d31a9c03782c902e2237c1e585e30d161aac22084fd0792348402e868121d2427c10a95590c624da2874c3ab081a010cac245e3859201bc46f86a70d5611042d885e52d9a0f2418a86d70daa5b7432b417180de237c0b885310a0a5b242a6c6312a8a15320b8c44111be5b2431d8c210c7e190c24b8499059201bc3538d2100ba178c34084cd00de237c24b84992d92348402e84410c7630842f183cb0d1618c40b8821526d105c603786a70592237c24b84992d92348402e84410c7630842f18681095a12bc1e5868b0c62427c1d590e9038e05c416e81c106024da6b6984e88bc70b24353867b0b6216bc2f19671062a136c09f83ab26d15b2646f83ff11be01bc983c4410d4e5b2410b8c21042a4c1c16483c507f21794b3896bd09be04c496696c4ad9311042f6867b0b6216bcb3896c8adb705cc37556d78d1642a4b69d10f0a22596aaf3c3ab2bce1032b64c3ff07f2136aa3ad2a528e95af684f95d4abcf010426d50e9ad7a55c2610c497093a0342553cc390bfa2a9a3e1c6d508b9109628e82c30bfa3082161c51115350a8e15190e8842717ac25087c280df237c1e486ab2da614f4af38213042e) (q (ReplayFast.packedGroup 6 0x51d2346c50b0bea146c12a825b2886559c3418af11cb6206485f898a84ab01bc28595670bea294459282550d1a17dc8cc8a4728862bfca5c83391c7109568cc8b4704aa44bc5ea86910a3a33da2fac50b2ace17d435593a0aacf01bc35584c7246f0c64b234b258ada189c1d7933d298a059e091816693b3188c30d8b2490d730644358b528beb17d4300850b246e294c19c89d8a46f559c348850b246d559e2fa86010a16559a57fc50b151617dc5f9486b95fe21ac5cb4abf957e299c529886b14f1561e3419121027e206291bc5f50c022afc529923713b1559e0378a66a743026c2634a518a16131a28dc06f14b617dc5a3450b80de1aac528850b2ba6146a9adc1f9213d408e2b781291f8e3f7481184d88a17142c037935b0c4a57649d054efa9de2ba430d8af2a9df18743118bcca6b729449ad4befa9de2bbc30e8beeaa8b18bc643534587420b2cb384a5194a2574c9a2541b84e655129a2c5fb268a506c29393b4a9eb15ac2af8b4e94a3294428586252bb201bc9d0d30f07a618e4af584790ca14c9659a924312d1446657082f517792cfe19c8ae094a3149c2fd8601268a428488c8a50941f0c64645450ba64a574c99286ab00de142c98793a68a174c9428586ab0136283c345912110461e2459f886f0c02559a59fc06f274218045c08b3f15d60acca8f53a194e24f8c52f450ba64a01bc355930f274e01bc992930f26660e04355809b27421b2443786012ace142a9d0c06f264a4c3c345933307021aac04d94f52242180440c9199274249b497c8aed0c3a2f82987d4c703f24ccc02884410b521a9498783d106a259cc34084b319e153d603794f514b2561c9de556786720cdc5225561863e1b8aa7ad3250d56026ca2694f513b6285455a54f58d22503c67b861d138e2854527540f86660cc44e34a5194a20bd455d486b847e21aa9d0d19919ed4c96992941aa6b701bc9a3c6ab0a354d160378a650c022d12992c06f0d56146c30096c7276a01bc52d85fb14c94c3e22083cf2b554ace2d484412bb2171ca4c8215086d04562e28114a51f0e7cb554a17a32a285a833c2b30c153e0e2d4836f29313dbe4e5816314e93bbe25585a906250bbe28482ef0c362b924f1ce57074a16ac4f14e9389660be221bc3a1086d3a0685293989c73187467b4c0d951e15ac4e84bcb8ace273a511c5ab260d06ee316940e80d319bc33e86750cf641bc07f8147019606ec0344a1784360a6c13d42c38a3a0b0a21bc5a9076a5af21edd6711c710c162af856b18190c0eb3884dc84b729fc2fb8bca84ab2fcc30e8af082cf576422085c70cf619d433796c2827f1d94b53861d05dd043eb6d805c81bf162c328406f81be01bc3128441021e04fc1d496272bb2531433d85ad03fa59c426e86d520ce01bc31280df027e589c2d683a90cf61104aec967109ba155cb6884da827f043c03780df0d56095450b86250882096c10081fd03f2128401283030a7a10dcad98c8b02ce06d4182941f027e1b4474985c51066017c0b0819482cf18941ed8a2302ce017c05480c31129288e95e81611129059e004816714450f6e31284a1004a125c1ed4a238b0e1f04a7f8fac886f01bc12d820103fa1aac06f8a17015a043c0e383030a7a1a2c12a92b31d2a57a467b93bb1f063a0412e8436860701bc312810f0d52110406f8eef04b608040fc84a1028207f412a8a1725664eec2458a23019a0c0a250c441261d096e220806f0c4a037c2e783ad2b6a0e6c50b94df021e096c64692f11c1a128212dc6ab00de037c087928f0a7a1a2c22086250b9e0eb4ada81c7142e537c12a92b3015a3a541278cf71f063a047b793bb04b610de21b82eea51f01bc06f810f088218942e783ad2b6a285c94794df0282162c25086250b92173c2c5866f08823bbc51180cb019a563c13f8302a61f492469685c6a5672ff42b085630bee2a3a511ca23019e086c9924a2388824acc3288d1d14454acead39223062946ee8dd864ca51f189422085cf29be492212ac2550bee490628e852b1271288eaf8935b062901a62d6821b00d11286ae68ce88607032c96695a8821f1aac03780df142e1104777862524ae586ca63838107360ff4ae990c1297a49041e5853d0f3a1c6c48684a1021e04d436a83030c62288a181c6250606495a920c6ab00de037c50b84411dde189492b94c707364304ae983fd2c3649041e5853d0f3a071c2d486a70e362434081810b021e1f046c6891f1256248467c89248c771a9c31d82170bd93a5e28e94c29c8734dc8fb8819268a530a511cd37268e20649a28c1e942f395c2d583a509323ad49e68625040207f44f1837313db440448149e388be390caf58e9686e7029490795ca85f31aa4aff42a993da188c511411589921a0206fc2f905521aac037809b0c4a0b943458373256651d4295912110421f6c94793a101be278c98785f702fe045450b49e380de53aca3a852b0e360b24aec8441250a16b486e96710282430417040df8d164484411878910321cf4164806f05ca53d46c389e301be33ec08a54f589a64da616c94c4a61f2734a468a82a56701bc1b982a90d160be4355809b28ea071c959852b1f294acea3a806f0c4a53ac1b681c72bb21aac22085050a82448435484ab1042208c3ed8789251e4acc0a093692282076c014804903fe338447e89e2a567) (ReplayFast.packedGroup 6 0x322c4e95161aa9e557c66f5143809e3202897c32f06622b6a854c32f2151446e48d8339129144664f98339158943a619989f2a1530ccc48d50a7a3f2568281ac32f06622b927f2cfe513fe0ce456c4fe5866a0cdc4f24f3f9e7e2b9419c8a089e7f0cd419b89ee9d7b0cbc19989fe9d2f0cbc1998a089cc3552c86d4e43809e0efa642c389070e2642335c0bd018a072c642425984b2486225cc6830b4a3abc25c866a9b2707aca924d91a3f240341768d1498ef053c79c4c5983d60b64a3685c297ff157c9464bed97da15a42ad89f897db2d6c2af89f6902319fc8d78bec8a8b15845ae43298d061ab440c91c510220ca41938545047e2b325f6c2cb2ce231dcad54b538ac2514259fce6117392bfe09f94d895c704fc89945538702154a516c32f0666281a20dc56f0835249e2b2892693c70e8cb3b4907875204a4806966d04024d6a47cc633214d09ce13988f88b03129c2c0917491bf44849ec8819055e1cf4a128280918f080448346438a3a14ac4b145f78c56231a274c55f17f110962128a2d0ace2892212c5690ad62ffa12ac68f0d222d9a09fc25500de1aac22084252152095409f842513c60aa446f85f709d214c403786ab06322b8a274c6430d9213a2571d16125dd13a627490e92b752a4e2988d6a94a30ea4a6249e3884a095403786ab088242a44f14a0f838e3e324f1c425027e095403786292c321aac18c81c728ea0d447c649d9ace2561231fc67f0ce64ad4a6745f797da18fc30d8abb0bee316246fc06f0d5648da212c13f00de1aac91b88df00de1aac18c84250a7a276246fc13f00de1aac91b88df079609524ecc06f28ea40d2321c4e915264e7431f44e989d2190a4e7c32f15c521ae1fd8502899b133467b44a19d7a364479f4167865e450a09fc13f02ce189403782550d5611043058d532b6a07e42508025141d1ec62bc87b08c1719f416582cd1d9104fe09f88de883704a4a9a42efa4fe2cfc50342a998fe4fd4120416785de04fc12a81670a0a458422086252c4e5764983841a82cf0bbc09f868b04aa182c3129627075219eca62886b02ce155c74a82a882cf059c26e460b827e1a2c12a860b1fca49fc4e784991c860aa24e7d27f00de4e8457f93b690d712644f1460b80de17bc2fe8abe855347dc15485f70a16561c54b862314a9142e4e7861b13b513364ec886a85df3a54037813f04aa1a0c17784cd0a16278ca068e970d96182c3be912f0a3a2a9a285c06f05de1aac09f8d931d2a1a2c12a86830932503474b876510761b8c28594032875142e28e93c685df3a5409f82550a1644644f1940d027e01bc8fb82ef274229442fb89d916a5278e4f183731d69446612a848b093250349dd4a518d062afc18f8a6922f6290a285ce9500de1a2c88c850b14a1446674a82550932503460a91f686e701241b94c198a56446a154c2a913b2561c60c425b8252548209fc06f04b604fc12a86ab088242a618c9067825248646c2c2dd05db0eac1cc95aa84b70bb412a93cd297a096a176c25523320bb2698d20112b930362b38b2c9797158c2b08b4c85db096c12a82ed093252f2176c25b28ea1b2412a83cb215234dc411878905da1054b2d4b05866225224e9c2db05c60494ad5468dab660b822fad5b32b560b7212dc5f504aa01bc12d8e970d1a4c3cab782c3160a0cd46c2468d8d56274c19783311a61096e2fa813f04aa01bc355844104b64ccca63839b141d096e60a825b0d22448467b8819065e471488c83310d192c9619783311589294667b93b705ed182e3418761214a1aac34591f71b26182ca1986e28beb09549e685f5065e0cc452845f580de09549e6849913a60bdc606851d276d096e2fa833128c104fe09f825504b6586c1098e4295e31b24a2d425b827e095412d93cd2819096e09f86ab15e22f2c2fe825a95e32bc409f450b8d9228049d0850a95e3095457885fd1649142e2b0850a9c8751642fe8bfb8ac615944e7425b84b62fec2b58a2a84b715a42b38a20827f3a5412d806f261e09549e693330702586c09f82c3160a55bc74b8d859b0a419a09fc68323ee390c69b94c3094a128c40c8c3d027e28c2a1dc7650f06357c1b053b7a74240648fb4aa7954e2b6a944d28912c14e8685088230f12429ca19951ea25f44bc597520192fa0bd44a45019a0322b3c30c8ad2a03318743108b76954f0bd45d2425b80de1aac18c825a93a746648fb42f7a20e50ec5de425b84b6510c55393a10d2201bc3418e951abe0d4467b876520620b1c282876d10760bc4a9b82f70456274a553c06f04b6510c1578e951abe57dc1a8860b2032282411f89e084b7521c74a93b700de0d4412a94752032096c553821318292a9e163868b0d061d948fb92010eda20ec17b83cb154d52e611f8a44a76f57a49db82da84b7096c11f85f4a8eb01bca3a831ea90f3a540378351038e51841a48f8ca8eb17f46eb546184b617d4285861d225d510ea309486a74301bc4e485fd13f5487e165966aa3330f2c212512f8a3a47da606d527161218746184bcb981a15a45e54e39972a15ac5034b2584265a9257fc06f0aca27ea578c21310f92946570868d8bfa29122fac06f159e17f4521451ba702487a285c06f2a522d7212dc06f16ee17f453442558a161aac9d085f504aa142cab386832886146c12d868d0bee291c72d8819217e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2164444c3372d5921662888922909f246c4bc85650c32151634890a9251914960fe83a91c7514564c98515130112e6491851512390ca630c861b132d088612d82210d2204fc3578819231e1aac0bc850503fe39d43ce8329183218642d28eaf216e0e040f591610e6a158c6cb43299e8a07f4ac283292aa5096e2958178844305e409f822104b50ca6092930684b71aac28281ff2966213c4b986910eee20648c7825b24fe25e212dc6190b4a3abc85b838b070207ac8b0897084431aac0bc850503fe55b4a598525027e42ac1e593c683ff15bc12d417982f207fc59c924312d907fe0bc81ff276a25f20ffc13f17fa07fc197813f2b6d07fe34881790d560c64110903504b22e9457286ab03fe4cec2a2850883ff2ef417b81fe84b3405425c422182f21aac1109237177908860bc86ab063208843148179119604fc34886ad0d560c640ff861f1732028c12c8ba51a4a12945db425982522044aad41ff827e1ab440c87e303fe355c5d24221827e1a4435688190fc61b1c36481ff174a45cc92d90c7173208845c541ff84b256420bcc13f02f20ca44ae89310d66208c3c481ff2562251a0ffc13f02f20ca44ae86ab063207fc48c833710b223e44b44859923218649d441ff82f20ca442586ab063204fc42c888912d207fc91995d10c36437c4b048898d6620648c787e30c321694a00926303d60e04ac8916112c645cc4b0485982f20ca4197895c865304fc42c86b310461e240bc8c0d065222bc44482b3296e59a46af4889827e05e4606832911122162457c13f13be290c30e89c89113277c6d092a090b304fc0bc8c0d065227cc88c8ac50c3a4ea2194cc0d02f21aac18c813f115e222435583290c3a406430d8ac90a8b216404d4329827e1aac1949015164a574404d885917950ca609f84b906520cd48ee85452ba10ca609f8acf0b4a50040f58b2505b657446d082c50d160ca2444c6ab1112290c19a861d2ba248ec645809b004e00942d58ec8a47712e42b08a5e915f30340bc86ab0632296456288af027e477459a8c8b004e093c11f901ea3bb18748ee49c9a7522722606c6ab063204fc55f86ab246e3032919cbcb21bf026c24c93dc981b04fc60681790d560c6435988190fc6437c91986c70c32375c96d5233a4761514919523b8d6620648c787e30b4a500493181eb070245845e59233865e574286fd59103d64ca49924c0d82f21aac18c813f115e1acc9198819166a49b480a90df25b2322c597811307020e7c60684c4a467169430c86ab06321acca00881903d61f8c8c795852b22498c0898b2f07024ffc9ce52078b521ff2850ccdb24d2561280ad21923f20e846454f6f80f21d6493494f69b27208c3c49408990308248584bfd8d562f0618c8abe82f31aac18c8179027e2afe0e38f9891f33d140fe90df25b20b6c9a28c80899b0e84ad5417982f21aac04d86ab063205e442c9067246e1a446c995e9027e414c80f853d07964e147fe8bc111f248ec2664859a316216464544cd939e2ff426648f991f22afa5e0cbc1041252e26c9c6250d560c649194cd9824e048469641ff8ade026c5289411075207dc0ff96ba9903561490f96d519012bfe19b92a093c34c5c80a80b6897356440948cd9243105e60bc86ab063204fc1a88dd7208905e69da817909721864348813f0d5a20643f193291d2a4ea44f081ef139505e6348813f0c5205e485095251032208c0f591c50f125a1a0bcc4b90c321a443558319027e1ab440c88210fc61cf4397932903d6561416d811305964bc4047804719022a9c053946f251a2bfc8548c7f268e4564a3789cb1ede05e257fc1c70b0e3e5c2bd9378954f18a406082c1240e09ea25cc6ab027e1a44553952503d6554c6c9946921420b1418c83812432205c30c8aff0972365e19794d895ff18648978af115fd364e09f8691154e54940f590a110461e2440c91c50c525a1a553c6910d560c6409f86ad1b2620643f191c524da4ca40f59585022604fc99481eb2b222a9c81094f09b2704fc35583190d22364c2d286190d5a20643f1918f2652498c0f583812aa656148b082c505964bc402f818d27460d4434886ad102e1dac1a482f11b2e381a6c9cd932b214ea62b295d0a74729c49d48a6ea74308fc31994faa73b4584596535ba5b6256299dc13f0ac240d49464ad98c362b62987c33115b14c1e1e195aaa60b4cc44aa52e99e8a18b42e4867d251d065e0f5838122c105360a5814d23e6065a947cd532b6949fe301941093bf0cdc19a89dea4071874b4f4d639ac61824511933a943f156450f520186a21b6a71dd24f1c76106433e813087b73d1431695d903ee173c1da83da994703546514e518cee394286ec5a921b90cf6197833ca3ff147490144c7898e55f26bdc0d91af5139634a84e4841f14449d1409581aa025205ac01f041d02ce05a80b29a93462c6a450a7a14e1bca833d1f920cd408e8fc9022a35f16c4aac5199836e468a7eec56f1fb9462e2d5928e9cdb0204736517d8d064f1201fd1ff002e4e54368803f00823f02692c5611a491fd634d87f4a23f01548be43938aca587a018c031072520e632c88389aff15646bf4d578ac2355a72ec2c91cb9328e01c8ca29ca319ec982429b8536462a107c0191ca102ce059911e834b08941074007834a001a8bac56725d138ee7a28e3a9917) (ReplayFast.packedGroup 6 0x1a14412487f8a6212ac6c284da90cb446462e484b922621fc45588e710ca2412422c84b1d7e211273ecb0f1802024c5174e3f9cfa3b1a2e0c5c11d4e168c62f4dc38a8639dc3e04d11805238fc07f850289d33b046e1814f1e0110963418d110d5a10949b9881924fa13a2766cecf1d994c1619f9456a237048c095802906ea446a3dac7b50ec14bde03795d093cf279c2b4855f160d4b6602590e893cf279c2ad89e8a583159448b52a1855e522293fc61f0d95496ea2286332c4620ea91dc093192948ce6ad8c0aa4531a14b4951f1971a2d2ca9d8a1aa3bb189c24c83a32c893c162b2892c97d72fdc5e7841317d5393e19787650d961e0c3be96869b2b371c0a98f0491e723cc6ca814f1c9d476626991a09ac313646b086712a8d431e19890c6a3a34094b32864c9f472f6c7d149899306598c4c451a1959e247a8a1cf9b07d2371a88dc12b2c8513361da84cc82cb0d240b25119847e2c8a886c5431cee41a2874cfc1015202fc8b250df865e25fa863c32f15cd1e9661b8633186912ee3ab87a523421f4c25d50b784fe064c36c49518d0a25426c5c32f261d2f2634b86e323b220f2577c3491b1521c64388bc90c462bba69dd6a304f5305e85b8c17186530c619f957e92a31a1c69d8951186122868f891d11141305e1c28389182d42de1c38389180142ce11f88aaa1571a1434389a2a147416c70a83e920d141ce34293ee9393272488d490b92163712826c57912ed411e9b785690ab6249280cc4412b5d3f2e33c8fc799b649a41704f25ac2e09e24e9c9d303ea07ec2fa4ebb9d763c92578c6d10d9e0174b398af085af0b5c9034fb99ffe3fc436f8ffa9e334304aec86d71f8d31de77a8c771c653bb625593109dbf361c0fe867d2c513b6665c92c10c99001e07d80069a4b1a146924eb781e64aaa73ac1ef15e938a619c80932b8936de33e8df0894312846db4b0980a22c22645c36f21e911362a48e2887db11349f0827c87cb0fb464583f107ca0fac70e4e7387ce36da733c6d5216523de6ca8bce896341342588028823b03e408e48f391e623dc77643ed99160fb41f383df1c5d0fb671183ed20ed363e00583f11b1d38aeab58b0f0a46256a302c02507790ca630283289c17135c36b85cc9bf314a429389449be318942e64ddd9b2e0edca3b8a5d02523f74b4b84d880d316a40344c8b991637741f083e31c65377671583e9210d365e2b78571076d364e09483b6856b53a415a4d69a92e19326a4c6250b5a1732698c339226512867398225094134960f7826885d736d41758df0943b2874a6849dfab56277a50ec985143911962b68464991b3fe40a98f14991741ec83983ef1c3d303660692f71bba08a47e54c0d9fd656fc7dc491f809e0ef248cc91904523b7a48cced9029e3c62223c92b1232245c48f8f1f1249079e22381e697ff11441db490b92163e4a5fec28d052a37e259fc44727f52c26a9e83bc8b030ccc2c04af188ce3482567c025003604b2564ccbd21de3952457c8af15920fbc1f08e089593383c1f1904a943b14a428789b293cb49a466d82e293bf59c416e496194be04cc54d4951847e2c22493c0cf2451242e1f18f8e91f31a1475b48afa0a2382c1f490468c874b640fe914305c513a6364864309d228722aec8af0ad615744f448af93ca157c57d45458a5615123ecc5272b3a1f648514889954e029c9784491865e43a21c1c3830921154e81093490226154a427c08b010e09fa348c4ab2249065e2d28eaf032e4ca2321c61b1215183ea08809a897319f416682cb0b9a0e7c1d9802886533f1cb1a83b52b2d096eaab8b3e844307d464641ffa31643046a4417982f208840ff852b12d907fe110817904b607fc28e89a683ff088412d81790a0a1aac0ff897d12561a4409f8d930d5d08860bc82210c86088412d895d02f2141409f83290972183c4b0861b1112246419b96388973088412d81790a222592194c22104b625740bc8505027e25a44278919066e1a2c30c928d0abe259a110c25b065208843488179027e12e43578819102e471485288af266255ac9eb86330796255a457c4b90d2204fc3578819238a0ca411081790d564cc4ab144b984b6088409f8777103247146984329844205e4282813f04b60ca445788f9139212e4307851515e2536228ac61d0c36253225cc691027e1abc40c89c90a0a1a0c49384b92d4e17dc28a49278d2204fc357881924fa272428286830752251c30e94d90aae135c6b48105095a249c30490c12219251e288895091f322bc12d82210d2204fc4a4891b223618745ff8976915f0ca40bc850520450ca612d82210d2205e4282813f06521abc40c87e3238a22bc25588f9128e44941c092632609251e4e48691027e30544a394d893930cdc19a891691f3141489a48af82f2096c19488f9027e1a4445749478d5e49f440c8683124f249cb53855f1329249e492960d123d23e60bc88898a0a213e35581fe8653096c110894912f2550449942218d560884194831911f10ca6194825b044205e409f86ab1cce306430c8545066e1594a6c45458a3a25ca194c6ab065207f47a28e3b07420ed4ad595528653096c110869102f2141409f884f115e12ac1948545066e2224a6c861927d122262ab946b124d1516293891c86531a4463f8329111231fc194891f0ac61512457d5490c32)) (q (ReplayFast.packedGroup 6 0x3dae342856721d5049e6a693a50762049c26f4c6f98de0eec26d4bd58b6a348c1c58bd4894f079469d445b894e116a75ec9150abe24f271cc6ab0a4e1564a53898718fe4b7250fc565143d3796a1780ff2bad28b62b08a2c9b0b12cca114d1b8116021c13e446781da119a67bc2c9003a03146ea92d093c3047c4f04afd8196033431e4a3b9ed659d2518c3bd123e545a1d3c571013e0e9a516c559173d278e2b891f90252278a39ac6ab0a561cd2512c62126dd28860b1927491bf012417047d98aca44ca347c63110cd14662b294708a2315642b289e888731c5466b44158af628c212ac1050a3209545ca8a21066e10545a8806f28c5105619b93e30a56265a12ac1050a32105428894591e2e1464082851128b2105421c82550d5633da288c1050a3228b220ac439082a146408286c50a2255247b4451180de2eac34785110af64f9a20ac439082a041428c8dd704aa1f64aa491208fb31b1c68d44c58c2e1b1c40b8823214a1e2437192a106bd1056082851908722eac6eb8414887310e4082851928b204fc262443982f20b2409f84390a32041436386170d8a186c60a8a3b0eee0b8440c882302261cf43c496691b0a0602262ca2d226510e608285190d5629dc21c8979038e1f642958b870a623e5418c806f1f5d10e628c8105145a041428c8e390d162e8450389791bca045c57e912110321cf493684390989146646f8ebd11be0cbc46f817905920b8486d812b144a1b1c0378e9521524de428c8819231e3a5c2d286291a7608e430a8413104d289651290db02f2237c16482e1025612ac354806f1d2a42a474b852b0d6620643f1926307024e3c36b86d11a760794335c66b1d21436e46f817900de42a4b2c937a944b05e446f806f2152598474b852b070e4a1a261c38b0985237e46f817900de44cca31945691bf05e416490db020a185c3628619182a2e64512899b0d1614ac170811311bd1c2e38592aea1b7158c0bc861f1e2f01bc8994c8583de3c5a5eac38717a9262664289889e2f024c743469d8a261a722edc5f30bb5287e2b18a1e844300641104e93804a3a4a0f4c5b103d13b260fe92e89c7707f471d43db83fa0f6a6a6c4ad2ca932a66a68ca89be3440402e848526f9354eb0c92b299b30ccc8a54ae58d2a46fa34ec5650d391f3634a87cc80630fa4018400b802a002a56cc5110a5626c2440c38b0b8502ae84893812b9602aa346c14120dd19ae023866a8a13142456c8ae48ca719d42e64643819e458a2aec21506290e7e33d8cd92cd90b3e2b78017024e3f020f4c2cf03d10b9e17385c881d703ac1404105873e3d142a286ab020a0b241cf8f450cfa1064266864285f3186c4434105873e0b84a6386ab0d1a358c75a829d02f22b3c09681050aba0e7c170829d0d1a358c096862d298e3ad4567813f0b9e1ddc40c926d020a05e408986ab07024b4ca2682f9098a307c329468d873e0b84316829d03ee4bc4335cd3b1bbe0304128455d8a0a0be49d34545884a57b21cfd4c7073d109633e85ab0b5a1a321cfc39f0d5605e41648d5305c2047c04d95ed29be3b24b00800b1a590e7ea6394c5073e1574355813f075a109428295ed0f3a3c5c09680ff21b615d43bb8817214a4c542a24425873e04fc2ae83a507023a5434586ad103249b42124653914e4ef49e343b3abd6194a1cfd4c5110205e42ae86ab0cd60e7c1d98f17025a04142a182f8884b109496c94c326922bec30d8b1a91031aac1c0855d027e14fc9d38f170226071c359881924da161ca2684c5183e3eb2335c6ab2c1656122aeca5102f20b242ae82e10256048c6b186ab027e37c469688a11d2a573c335455d9d2a0ea46b1813f0eee208c3c4930511021574a77852d0a2a25f4958895891034c1409f877710461e2474a8d63110215762ae913291034c1409f83a90702358c3bb881f0f323da44405305827e1ddc41187891d2a358c5fd913324f24fa22aed457260a52dc2ae4881a7de188c4a4888115ad4fbe5bf888112e137be289948c99ef4a3467b95490bfa44a2647cc8f0466089c6f753b7808220ca809c2b320254a2e08f82c903ea56cc678837d19bd3fae1168feaa1d3344c9db8fc1009243a2005c0c5011602f406380c9251601c400553e9948a187453d46f786ea331a10dc2b30ded078e0f18d2d018e086a9eec08b0015221604392f080171104043800b10f222124a3c947295919ae33595d110954f661ba87ac99c326ec209899c82db05b4670850285d70bac70c5129a25225142898aaea78b277454c809314ad41265ec9048a7770cdca014263866a098ca9894b6998f076c66353b79c8253029dad1f9025259dc1d58399274708840144273809209ca9ceca9b15462a3c8f78a9ca6e7393c0f59174822b429c80a90230de60b4c08a4583865e160a721d4052c791eb672187ad05c1088e11182f09cbf19f472f424b8496342490f536f83de41ca321c3190c854d1e10e93852cf921662958858a1d70e2c875533b82620b6c0fa89dea64b07e476449478a56251a894c52b0a2224ea7efd00f1fbe44a4111926b20714c462ac856315210b0e1618aaf0a0e2a92987c0f3093d3b266968ec8a5b3530c311861d2692303a88cc12b2d153c067e092d929a93b1e197833314153b069b396209d7f12543284d85855e4fe262ec0bd00e92f6660b8bd8904b) (q (ReplayFast.packedGroup 6 0x4d8a05acd951f41002e00583510e460172005c31900161a7c1ac810d2aea049c08a85a9069e02d4212412786b20c6408695750016172c16795750d3e0b4c2d78051024e080c20881dd09e916beb36867b069d0b3e68a900d249e0b2c1b7802900960b3a223c1931fae40dc1178e1883271a746fe82331f91043618c800b0d3e064c35c810d069e19ec2d485af0b96111c02883bb2a8a22ea223c31903260d6400586b9021a0d3c2e585af0cf60b4c34f84dd0dae5b046b4434f85a61a7c27a916f019e3952086d3570b960c640c986b906b2002c34f82e10cfe19f4086836f19d6526406792b4821b0b340a482cb2c6a3dc436b810d0cfe4d34391867d038e1a7cab98351069e111c23c849f018203cc10c88791089111e1a881c70e42195c10c9277088e21164a6831f22864f7a1a7c889154e09ec00d8c67069d172e29d8192816b1a7c2e58f83016a08640678cea8d6f5b041f242638566098a1acc359032604a429d469d846208d46ed44f58d020de4a4c4359a4d20b64005831909ea007c00a801d018e04b410c872709a20d649ee44f585b20b5418c800b0d3e064c29d924f02563b021a7c3d3292e033cb65419386321c9c005c00b0cf23f1c07ac35100ba103c394400b81ea064caba82d9001623a4b00419381ea0314063834f003a052400a8077003e087422080bd0386064c18c80f5003e087400a807709ea0b6434e84d106b2002a34ec31901ea007c10e801500ee13d465d80c9017a127c54388b110a22344469869d10d913d605e80c50386031c1a7801d0292110400a812d03274f7c42240f5863203d4374819305b21adca8384f523d6290e2b790e889eb14ec0c983190d6e541c07a83b719b613d40c98cdb270a5acc1a88bd11aca3854800822d20d11ade0c982d30632290c35b8dae948755740c982d914864b1c1eb4a438326336c5e884f5038e5acc1a88fa088cb2934521833d1489064e9ab831903261adc23286e9167e0f5c8e886d71d3d2cfe16a8dae832759940c98a87aaba0f924a6c92f126224dc49e8f1f128521c64a9894d08262562232c193063203d423295071e320edc29d84f488cb119418c853b0d69119656783d6832711940c982e12d660d449c384a11aca161c64744a18c522cfa13cca871dd1064e43883190dd2119422580f523e649a425095071b2e064c5e8853b0b0e2f6c13c8e311bd91286934887101ea4684250487186321ba4232844b0ade3dc2232c0f506321194af188711ee2541c6cb82e129aa4e1c6b28879259a340a647cbdb191d2a1e6d2815502a236c2438c46501ea0c6443895071b2521c623280f50632468465d8a5d10e208746ff8a87139a296c5368a7f0d0a0d044434dffabc621e4867889088cb11946ff8f71ad660d440e385871f4537fe806853a88cb11948068f1901ea12826f6ca81126a296c5418e4902661434799446588ca0c6435ac6e905c219cc35d446581ea49a42c38bdb038e1192093c2d300a207d409386b90d6e3b54aed41279b2e37740938ed50d6a31ea6d6c19d224e066a6d5c56f2ced24662608db5123205440aa8dad045636aa48cc9191bda08ac6ff4db598ee05440aa8db489432f4429d84a084f30a849c582789e3349a402f807905c202fc07495f28c0b005c3024ecf922a15a449c4df59d9e29da647cc8f20d537368018e17045a41aa26fc4db09be19c46a3c6d50d752cfe02f80eb00f113d6b3283e489430d44b59906920b63f548c68e1488cb3ea47b88dcd231a3eca07ac31901ea189437484652a0e3b248af856f0a7643e416c856f22121ba43d184f529d24b2cabb4465863203d423286b725c22cfc29d444786a212846af844700c637d49ef4b3f9dbe1ba426683b5075e13243408d2d20261e8a232c3190dd2189407a90f905b218948af86e921f207f435d86730ce21e8c228857320263c62212c42505c21724339949e81eb03d4379853b1a8d03d69b484190632351c35c85cb04020b4c312915f260619ec2d58d2d0f4603d459f853b08ca404ea74814b23460442644c0c119111e8ea0c8c930f45351e18c86e91a8d359680989348833361c0fe867d08311f066b287c0a027296c536833d150522ae168911291375804045889b119e22ac859833f202542ce8598912a7031104046930581164ddc4894fbb80e254fc8b3830c8d1b455402681f90d1a3eea13ed1b3234a09f21d9d66507b240941d94269856609a2974c1fd196144866ec93ec85bf0b2435182df22aa048c8908cb0873f0ea41cf85c6a5b320740148f35272a3612346c67b0cea16ac34644158af21052346c6a9103a1a340145021a042224a893c1ad253140868939020a1d71aa48754d8585a236128e6c5a723994b46349950e97cb15e45f252b387022092950c32f24294a1e53e833713b9446609191189bcb1a9c6f251bf928a27746f78aae9e9b1a147a64cf7a62e02dc1c0840f0f951c7e351871f0a661b0238fc6a319ed0b7e16482df22aa1c7c0fa8cb0a2c71564a9c514b90b6449c6f74edda2e61f5cace44bb8d0a12ea767ca71071229b216fc2c91dba3b3c16f8d132243575c8b59169061e032c0a34edd859232c48aa8125023e1044aeb4ecf9ca61c7e38f93d52d6a575a38fc30f061a1c7c862400180023b3c12f8edc9de339dc2a18ef0a1d70b44afd4ef197b23bc286dc5631835) (ReplayFast.packedGroup 6 0x379c7f38051054a3fd404683711af21c0490b809503b23f8a152c25702ea3a2407480d71fe601ec6f3802d085e11ac0bb41d983b217d212bc1c71eed05de06c8715012d035e07480d707ba0f8c03c8de681af3a247bb80d704ae469c0bb42579eee1bc421a80d904ae094c21c42579eee1bc421a80d904ae05d438a8c7084af433c7bb41779fe202240458f5106463f8a06bc1771bce3f9c7448ecd086a1c3c3d787f701ae4cfc12982571f6e0a947ff41779d12162402180411f6e3b4c7fe85b9090210d401c81770f1e100c1ca84bd1ff105de7bb870f18e205d40bb879f1ea12b069cd8f148de311bc2368fff1e4e3fea2c4c0e900e11206074807884bf11047fe40e981d233b474440e9890202f406180e901823ddc8148fe718b6379c62f858904be1bc22c4c0e918b6379c2c48ff9017e32340aa8ed309fe4312240c0e915823fdc213842f1fea10d42408ff299db038c7bb458981d213bc2c480e995823fdc06180bf01823fec2368f7701d233b40778de71d123f9c7748c5f15823fdc0698d6f1af13ba605f80c101862b047fb8f7719da3a24213842f22063fd220bc577082d097e129825f04ae3edc6848fe29d9b1c0c6bcd0ff263d317e5608ff71ffa0fbc6f38c5b81d23dda62ac6df1fe130d61f48ffc98371bc406b825304ae3edc152c2a51fc52b060788f76945b55546bc4107945a2b04083948f047e44fc159916296a70abc99a410796a645b48b18c1b020e1ddc4118789145a4ac45604c1b80de45b408349e189322782560cac1020e2b0460d86c928c628b260dc13f020d2fd6037943897870b940bc4b2783664a62560d44f289a155cb548a2d297a19e419f829d147e0d4436d8c9f00e20b0499a4a3f8cf219b418b901b1f760db24e1c6a32855244634f86ba91cb19d4766460fa7a24592301c56f025259da2e0c911158217040f58603147e183c59381ef0a8a316a307cbc32c5a180c51f860f18b6270c3428bc3067e0cbc3b290db0ac2239461a460f8c0628fc2e081eb122215122e0c5c1147e180e5e1832f067e49e43c18c550af2058ca4945c19dd224442e086030c1d170662d85c11387186462f48e58ae22b0409489e311ae2fd426389c31ede3c022e0cc5b1dd22f0c4888c5f11ca30d40948dab0702170480e87ea91cb316c2d286851dd22f0c19f832f22ea158460d90c327e2209405182af098e0e04415849911c93c0691c80631c313ba65608bc3164e4ac415987830eba4e5c62f4ecd83fa57b2760c559232d0e7e1cf809a9cab1a5c1a492fc992b4c4c64a486390c6581a723c5770ab24852131c33f04c5116e289845a9c63536c75d4dff82f2567a6fec34114b537b6887897e9b5f15ec9f59398822319ec33e81109b2b15942cf400180023b32648c08319210786b0281e097c710bc7504be1abd257b25efc13f21f903d600d80f517bb1d6403a80c301da45c45784b838ade3f125a0c69705e255ec89b4aed8a3e4082541d0331e5d21de0fe8104846f08dc5ef8be1150608dc5ef8b4106760d445768bdd0be621dc87e82df17c52d06541823717be2bb45ee85f310ee2e0c19f904495db21dc5c18a83046e2f7c57692e9268e2d04104834106a23fc2576cb83150608dc5ef8aed066a0acc6ca8c99168136566ca8b83150608dc5ef94b70f0a45b493e8dae90ef08dc43b8b8300160c5c5f1806f0d5e205c8528bdf1bda0cfc84a4ded846e2f7c5f0c63317c1376e18b800a9b5f51cc5f14da586923ef211bc2370c6228445f1813f21fa365619f8b8294231a7c8b68c5c91a304fc9d64237846e364c0bc8be2846f2f8416486a717062a0c8b68be3027e1ddc345881910461f8c3c4823717ba50fc9948aed03d618a417084a11422234211bc6a717062a0c2d495d3020a17b457681eb040a08da6c9c69f18bb1ba400586bc94234a54a0392a491a323442f693931c9a59a4508455d8cfe19c42ae4015802a31726b4c33f1719359650e96270f39353e2bd91829a6729b488e89cc9a5f3fb46978235045a3fa2697cdfd045637a2681c33f14f933f65fa863317ed32ee21488ed06d234ca472c6d311c9327e66d8f18991f3e1c1158f788cef0cd4a0b44ad827e05e4353820c893715bcaa69571095e3c02106c129041a15bc2da86ab2b0a43a4355812902f256140f582c923f207d46d58131213e0e04aa68505081218d434085a109590836106867b0b4219d433e8d2f23f25b3c9398505269a0e0424d965303d612b685a86b2893716d445d8d14841b1aac25686770932126c10691f91a5e57540bc420d873a0f3c106449b893234bc24d80750c6919de2568d2f0c4e19dc2568f1d02f119de3668635220a195a256c6270ade12ac256867728f22cfc0bc909f042a44041209498967f021c04684628cef12ac33f867709325b02553cc5516e6082455b4a4d82a6373a4a6c4a51a9d234e65c83e486b73e2c1ad8fa49163186434294ab27e21d5c1c081eb0fda4582444c3a5013521b63438f10908b33f47238c9e8e43141c379c57b0ac21b068a393988d3b0ea437945cb865e1d5a2d7c1ef14d514061a8805c89f30d4475d44f5847e256a212c5f30b4617721acc4f90a02076a1a7c6a10d810b3e1678a8d027e3e62167c2cf150224d41a78533150615ec2c38f96869f3e5436085130d422a0a167c4b7024f1ba4a6b410d8f16)))) (q (q (ReplayFast.packedGroup 6 0x11040078de7005a4c8437f91cf026e04e494d969503520b947a88ff11ff6108c0f8805480db11e47fe8441001a3b4c0078de7005e3ddc8808ff5010a00b407481af18e6071420e8ffb050611c40398ff103563ee40368fe71172036c88f407388f23ff4220800f1eee4404074860d24be41fc91e805591722a2a01dcffd001e379c1f7823700763c5463984f300e500ee016800f1bce3ff41f7800d1da600bc06e80670dfe473c381848b08820dbc7bb80e92bc24a6c0d48f511ff6121433180552765003e03d82751ff206447fb91011fea0034769802d1fe600ec1b483df085212f41c787910f1a3ff409f852f09c2003a13ac0e9233507ce2448d5483e303a40448c75220233bc91e40cbac22037406541d984ea320a0e2c3f11ff213cc9b241a781f63d42065c7090f5623b204ac4ef0b0d01560658ff71bce037402a80e9012a3fc40d395e50de2359c1478fe2812b0aac04a40f7801a3b4c07b80f9158106462008480831b0f9c0a8c4bd130502e6228849e80e701cc7fc40b1801a3b4c01684e109e65a6c78a405b80fe0034769802d01d203e40d48cf50506064201cc549256d003601681d907ba02c405c8ff3031a00340ba805b084e11247448039054a4c8406a8ca080b7440c0c6400d831a02c4074800d0892377a006c0e9001a0542008cbad0be62eaa006c00d03b20094058818d08ee1264210400d80b600340088e59118900467fe8e8903b20f7401693210e021d1406a80b91fe600e4006812d009a3edc48a85b903e607c404980112601063605c8ff303b20f7400680e91fea071407f91e31bce3ff40c6812d008e01341908e88831b02e47f980e923c6379c0198ff503b20f740168175031a3a2499080d5086632820e2cff501723fcc0ec83dd1ffa0aec7fc81c5008e01040268e891bce0c867db88c50b720e4215dc0b107fe07620e2cf15038a13842718ffb0a0a0034872879c838b02c40ec84011e2a3fd405c8ff303b20f74006802d1bce00cc0e2825f0dfe473c94d91cb1ea1097e6f3802d00d64c8445c88c5241e3a220e2c0b91fe600b40ba8ca31d1206360c68f76817302c41fc81d8816334a40e28ff3009e0c847fd8f77036602c407f85d52c261aa41648cb106b20dd4877858c8163097c78a81d91fee07147f98f7701620c847fd8485068e138486b40b187ba00b405c80b108de12343788fff1fce0ff47fe88b91bce4dac3808707242e1bd460d82bb085a3a221a3c3211ff606cc0e28ff31fee076401680e907fa12147fe8de70882037406882832272060c7a843239ff216547fb43219fee0c8c2ca8ff8838b0c8c7fc8ff700e63ddc94980e91eee06cc7fb8de706420712191cf771fee076419183fb1fe50c8e19192931bcd0c8e01680e900aa0374b0886ff239e0c8486581c51ff606bc0d681b108da3c547a88ff10e960d1c4074321805a05d40c6832083b3003409381d88643329c74441d983b200342a141d99ff2003473b834f1ff200345e840d7884e319a039c5951ff500360068ff900e63fdc07485951eee4d2c7fd400f8b2a3ddc7688ffa801b01cc7fb84b701d2134c2658ff3001e14c406b8427001a05468f18de6801b00340168d2901ba00ccb0887010e121dd43d5838f072a0d9c1b48ff51ffa02349fa880d0b723ffc7db8ccb0bce4502007c0731fee003c2138150801f01cc7fb84d31fe6003425b802d01d258246f380332c221bfc38091cf0eea0e3c00783691fea1c8cb3f84e109e63fec2bf81371e29003607483e3001a379a06bc0d709a63fcc0398ff7005a03a42988993086a3a240948dde81af01cc7fb84e103b2035a0a8c4d302a23fca0ecc53709a63fcc7fe81d902a310d40a841d9805a04fc4ce40d789a63fcc0398ff7096e00b4074800d0e46379c7fa83e30066025eb08842906d24bd4380407381d201cc63380d703b23fd404b83dd1fe60da425b802d271e318c744803908660e3c3c9870926420a962008de6812f00b42c3809683b301cc8814191a7663dda0a8cf771be63a2206bc07301d24aaa057d1391e2901ce7bb807318fe00b486c8097a9fe3fea039c56d005a01cc26984451ff23fd48648ffb03063d442a489870a4e143c4dd8737135501ce4458de7005a34a47f986491ffa22e4057402d9eee05446f3802d01d20c84646402d9eee071c0c88f7700e63fdc0a88de71a523ff401683e91fe64d9499784f30ae2189c78a814f1da6134c8af8542805b05d47bb80731fee035c74481511bce00b406a8d29265e109c2b880970e1e1c0c6bc86491fcd064603983ff1fed05460398ff719a23ddc0a892931da505467fc8f7702a2540c78a40d79eee035c0c68ed30322379c0a78f1500e64cb47fb41919eee035c0c2818d1da606440398ff70eb2102c7fc8151283e3c5206bcf7701d2071402f8de71eee06bc78a814f06ba3b4a039cf77038e01cc7bb80e9031a3b4c06b8de7029e0c8478a40d780be01ca04ad07f0ca101ce7bb80d71fe6025478a8073018a03340d881d91bce32340a78ed3009e134c1b783fb19d6247c87a83d509d616a46d14257831e33520ecc0d71fe601ee074807a80e701cc94c8f76812b3ddc669807381d2035c7f9807b1bce01cc1f78ffc80e7095c0ba8e8901d2035c7f9807b1bce00b47f380951f6e37ec039881b1e79025612b81751d1203a406b8ff300f6) (q (ReplayFast.packedGroup 6 0x4c5c1cb930c81b7542406d428d8c3647b2145c625073d09d61d7856d213e0c0a136cf231c06053c7704265a96e0cd4132878284c71d6403c95e308cd097e3518d0a82370ce408d425d8a6650a2120d665115d07c6275817186a2368a06dc6e9074a4f3424c80d4815b036c56a40698a6e14c403489b310c214140568171120e04a44df8dab0d0a26ec4ad86210662391a0b8c0690a6e05c40f8895b0c3a27120f8c1710a6e01a429289bf0c3227120b8c0690a6e24b429889b30af614140f8852502e107c60348537125a14c44d9857b10c214140f881ff02e326fc342817083ff048c095932514a107c629b8069125a14c44d9857b1376161c2c08685137e589c528933d06fe507408681b51d5505c657b897e8163169441240ad80d214dc1d489bf0d0a0e8c4ce861f0a6226cc28290df1c8e26ea034c13f03fe1a740ff8a512c4e19ec1d4961b0a0a05e43598531215208040fe80692bd20aa416c80ad016205c42ab94ff03e240bcae88eb304ba21c20ffc1ff0a6226b428286b3102e4294797897883ff05e412f81ff0482103c28286b310421f6c298826304da26c4a46892a84db1acc40c918f0fc64ca430c8cf303d642a411c93a90a8e248c48d82af1a9d098e3598817214a20644e482630c324ea44918f2f1235098e49589590aca1bf212fc1ff09320e8c31385b5074e4c5c119c3a30ada14c46c881290822344c9a6966f26564674a5741ff8a0a1acc40c87e303fe12b46c8868b03d64ca44cd9353138107fe35988190fc609540f59329133624ac30f920512f907c60f88975288226aa0f8c817214a20643e490971e5e25da0f1c5db100a4c8a0ecc633190220fc9eb41ab83563ae49b841c5930e26342098980836b33844e241ab925a286c2918a2e834f19d484941a1abde17220c8c23f04c5063630e913282a31a4c97341398b56173209bc6931bd9046e2b586230dd904364ce9651125903ee19f8ae681ef07fc1de40e9a88a20fc85840df81ca444206dc5af16f1035e09f863481ab1894981837b2375032e6ea889a816319ec2e284dc80d3589c0349154815f12942a94097a68e003204ad2570a724c9a03dc107226501ce7bd8dc080db0cd4159806b86824b9a033c3cb00b600c41b6868d00ce0034172803109c20224045807d010e02342208ea11c1e407c8278f5d01aa0a34036806b1e52415c0d080fd08e501b60458441011a5424035938126ee13cc42e852b20a501ae06480c7079618f2033c3cb00b600c49c29169018e0db4346405b80625314af694c70c4a0eb402d806700d62314173814103c501ae02d95ed0b5a531ca62803100d621e4ad380de80d7016ca848105298e1704af686750cf600c4795806b018e0324489863d0c66225a035d4c72bda19ec33a8f2b00ce00c4a6283ad00b619bc33e8d2d02820c541e3907f1121019e018805b2bda16b4a63821d118a542418c405b820a542456194c70b821a4c319910f14f90156aea92b48087010c02a8e37045e3f8202ac2350462378a021d03b1c0a08cc7e7403180620ff4a62403b9f563eca01cd59f1f1900c61e5804300e20d2c07695ca805f30c428f802a805b323c7d2400f81820a7cb4c400d801e00347fd400f80623fcc01c83f900760c8a006cf7700aa109c0188ff300720fe47fb91011fea10bc74492c3009600b40078de707ba0034769802f01ba019c380917902ea4a8c7a880fb02363ff4220846b00763fe407481b3090a034487d82830a0e02ba02ac02d001e379c01c83dd001a3b4c01780311fe60fe47fb80dd00ce1c243d5910115f23fd2018c03b1ff200e41ee800d1da6003c6f3802f1eee44047fa802d1a520da425e80971fee3ff40188fb700aa1c04990806b04be3a2445c804903b101560068ed300763fe425e802d001e379c8808ff506d200e401783dd1ffa00c47db8f7701d21dd48bc838f084e10cc744940b02ea06140d388b2807700e41ee800f1bce44047fa802d07fe0fec7fb80cb1fe500e60078de700723fcc61a80551ff600ec01c8ff3001a3b4c0078de7005e3ddc0168d2900b602c487887052c22571c9908ff701b63a249978fe708ae01b202dc03b00723fcc0068ed3005a3fe46b5815080ab00ec01c8ff3001e379c0068ed3005a13bc27b8ff909b6063201dcf7700aa3fdc02d803b21b23fea02dc0391fe6003c61a8de6807701547fb803b07a6006c0068ed3001e379c0178f77005a34a402d95c72642036c7448fe71a0e01b6641825e80b708dc8808ff508e2016c01c8ff306d21bfc3c5841680b701547fb80e901ad01568808ff500723fcc0078de7005a584437f878b0b0e4d8c2bc8ffa807700e47f9800f1bce44047fa802d08f212147fb8ffb07c6584411b86ff0aee043201cc36f007213841e984851ff64d947fb94972aba003c6f38f7722023fd401680f7007606d47a885491ffa0fbc4c3403b890a3fec0078de709c24d947fb80dd1ffe11a42e891011fea02140168f150352015401d8fe705161b7c2308ff105ca249a02ac00f1bce03747ff91011fea02147f1923d052249ec3d0863680773ffc2428ffb1eee03a462a80cd019e32dc9ae826d04f900e60078de722023fd40068ed301d23ff401d8ff708f24d940368f1518d23a2406a805507e23fe404a8ffb08e206a4058805b0e4a3d448d8803880ab003476980f91ffa) (ReplayFast.packedGroup 6 0xb04345868321521d94b56855912490ece16087e3027e0e9c99481eb0b4a16ec1c0820d0d060ecc355900d129234ac7b443a7858208343558683074e21244aa83df0516041c3b2832f12910f7e160820d074e1a0c1d9d2c113921d921d3c877058204fc34183a70eca0cbc4bc43a790ee1b241c8d46312f10b06345813f279508360bc86832406094c1528817214a08340f3931512350836129813f0582471430e86ab0d060cc417a8765020e38e42ac88a710ae259c31989b705161a9c10689b485831a2c341857912a618741988d5713420b0440c87651c723da482642c18d161a0c15286ad12ce38e48bb41e78af21a0c4e4892512a6079c2b2861d10321d84152922d05ea259a0f3c9252406254a0e2c1f50501003e007898c817307f480d400f87221ba41d38631001e18a41d9829f0d0a1864319898b0e4e1934282896f091602e433a88d5123a3b546608987038a25344c140b9874e18c4007862907221ba41d9863313161934245864f058225bc393850525da1a7c14f86190d0a17b423c83c72d5202e40f38c6719be235448e43c7a3823f621d9c00f074e18ccae9898a801f0e9c31883910dd221441d9829f0c4a003a1d9c94b006207bc4b781918c3a0642007d4190c9e18cc4c59415259a57ac34f85a9001d0e9e1d3896f067e0cbc14f86190d0a261c2ac857929910e9e1c88031074e252c4b7806d22da257a1d3d5d313161a4c887896e87230e444c7813f10a200c43bb881901361f8c8c7829f24c65a0430c85a511a20e044a581eb22c2180c4c44391923a263c09f839112de1ddc34588230f124a944b78337027e0acc4a58877053e1864b56439f8d164f9a107c543211900c64998031128a05e4037820f28c500c61078031127e1a144a1893d0c3239548b68930872300c449f8685122a097c767839122da24c449989430c3254ea1c8c25f1d9e083c018893f128a05e403791330c32250a12fc39103e2097c018893f0bf61ddc411878924f224ca12fc031128a0e7c1d3873704bd0e9e4a28931073e0e4449981f1122a1cdc508893b12820d042b2857b0a1e4b421cfc39104ba376a1c8c391073e251418b893312622454018893f0d0a476c49b861f06824eea1cfcebd041e00c449f86ab02f201bc3bb91331042187c3ed893718fe24ec89493b887230e7c4a2817900de0e421cfc06910110e4675e806902f20b243bb88190d16083c018893f108e4a34a24861f125e24dc6a6933a850b3644833963102520b4c142420f865e24ca018c0310dd218941079257073e0e4449d847b0b8e16ac76c420f87020e7c282820f12720e9c9a4893c874f00c43de8789074e24548b68931281224ca1d3c7bb041e24e434381071d9224bc19887730c3a250a1cfc20f020e24e4018862528521ba449d86bb0946141c33794470b8e49b467f420f8062083c12e893a841f00c42bd820f0d3e25041cf8942841f00c41c891448063211c018820f225237e40f881ff1ad9083e4a28d37103200c44a28683108e21dc145820f122900c64a280312482041c4a28937074e21dc49743a7928a188c19891f680630e9c4a292411a6e206434180310136245443b820f925e480c4a14031841e0e9424c893b006210321d3c945248234dc40f87e70d16150c9e68941027e395c2d085d91285083e4a2813f041e24f21cfc6250dd20e4435d866f288a171c41d8841070249b43ed839f2c4e17dc0f889370a1e3c3a1cfc939020e128c9c8425f84be284416fc31705bd0e5699983fb1b250e4631284e10dd215ec1c89333298e1a7c2d48051073e586caec912b0992364ca758f83072a23bc326439f87224ccc1c0857b0c4a138428286e9020e511c93687c925f20e7c4e18d92873f036c9ce4391a2da0e421cad4e925221c7434081db05a2207487780bd093d0e4631284e10dd20e4429b83db07650e4634a857b0c4a14143748107288e49b41c8885b25f2044c1c084190f46122c18f87cc8723141452f8a710682543a1c7c4ab03b6446a191ceef06450e0e31584b880db1a5c036437f822e2bb21b8c56709850d762b793b486b314a4ace4221803e08821a7c48d07050c9631783ec86471a9c6a9432184024c92173c3dd1c550b3e28f8c7d071654aa0f8ca6d067e0c8c16782e703e254341a38351064907c6536832f03e20a7c1918a7f064207ac540917515150d1e374874723d6002c12c432581ea5622191c2e706420b3ca838cdb06da1b6c18b8350864329b416782e7203637f4190950706a2455c93486da864307c414f8a7f0c3e2a2c1738a6d059e406c6fe8a5b150a0c948c88a890e4e28442828b831502392443141f1859e22342a282cf03e20b9c190812683e329b40fe8a47066a0b9c167832115020c8c18b8a5b03e22a240838a85094a2a2c30e82c721710c8e16782e70d0a1a1c14f8a810643429c1909014859f0c8c52d82cf20360b9a191cd330af22a12167c9cd05ce0c8c54082cf062e0b6449a81c7022e29b46fe83511d890c8e1738321059f071c1674321862e0b640058303aa261b548fd42e7926a2a349218a6c857718640cb41f19b261a7c2d4888d0c4a0f443939413034202548c581f085530b4c27842a580de1dda14fcb87067e0cbc14f8bf117ea284a14fcb87065e45b45a28be522790a4666d84a0815f49b43e480ae851f4b5424c8639016e))) (q (ReplayFast.packedGroup 6 0x3aec6a58e06811312ac1b7966c8077402c80383e91bd500e61a88038802b02241d58531002612ac20d8015003a02f40628071028a00ec05e80c5038600740a283191b3e05e44304015802a004c0fa8089073259c443f81090631005604483ab073223a4acb88e9002900ee35094ec802b00ec009841b002a14c463f84ab06321a8435d86d308c502260098a93271e1b5407e8121063201340fa8351078602244ef412185b2398a07ec0fd02131a8468540fd80264e3c36b8a93109e0c6401dc12b260e0b6a00ac01318fe1b449c7948b0a01004e25586a9059211cc009801518fe14c401d839901fa19d42f1841f00ba0f2c354916b1de60144354814109020bf47dd40fd80260b24239801500761aa425583cb0ded00ee35484ab271e1b441e583c3198d005625586a9059211cc0098015071e00ec942837b198d00ee2638cdb0c69005600981fb0076074c00a90eb05b2004a00ac2c9002a4a1435480130956076c07e81d30076050418a856d0212007426e8e5f036e488c317941b04f90426317856d0592048408441d3802a03f4317856d05925a2c59f86491a3503f601d84ab0592005448786a9002611cc1dd80fd09ba048c31481d281fb12ac1648015121e00ec00986a90dae03f409181d3a2820b640628d1b234a0c3207ec0150d520b242b784ab121e11cc1dd803b1ad603f4b458dd509e60c5207ec6a9028236148cc83148077005435484ab08e60b2401d9284802b000c368801305ca12ac27083cf07a24404aee801509ba135c9be91b909e6479c66d91d70dde1ca41b6871d0dba0bec23880fd021e1c340b9826f18ca4cdc38b9227246100560e98441002a18d20e9c4ab00261b44a2a84730776440433a82c9267607d4af1810f05b2028c96c40138026106c00981d30a6231fc16484ab03ca135c9d783991962091c94281f305a216c444242478d521b3c3358d3b2916091c02e843b05fa21aa0f9cc7f08e60b2435484ab250a18a423541e58026074c63f86a909561b5c368846283a714c463f847305921aa42559535064a2a4c9e1954d0dae1b441d58457109e5a2c23540eb9d5259b2009c2c905c218a4009403b997a45742f585b280270b2409880eb109e59c401d86a90592004c94280eb06ea12ac2d881e52a460f0465c827f04f6134422e83692d41073683e908907c638d2075c2c900260dec9424013807603ac1ba82e509c21be438c86ef007a015c0e6802706ce3a448fa91e70dba4abc07e8725002607440e9870d252a1c4a0e6c6cd090a12341a9805d26fa07cc0b981cc891b1aa470091011a3212260b98716890b1bbc1b682e509c21744880805d05f646e438681730dba074438b828721c10dd642782c90956134c484836f090a198c168937d2bb90b4625592851c7a49cc168403b909e11cc1c782c90d5212ac0a081430912134c02780eb09020dd471e83bb00520794aa7827f0a96114c2638663007512068808480891312ac24486d109e6135a244c3690d5212ac23184f32249118e231866a89030db4441805c88e70b246c382c911ca4a1431681fd109e288a03ac36d22ce01d21c7c4730592544c29984ab275e1aa451f831720361c7c1c744738a661aa46a3446b8b66331c231c019094d0ad64858c89056903ae3ac80eb00e90c961cc8a92821312ac26e80a32aea235c084943724564a64192846288af05041688d850d5212cca3d886a85a3115c0a086a907fa12cc1e582d108d60b641b6906e88d7115c35483fd09660f2c02d81c7023222aa234ca7d2776277222bc02508ae048c48f44679f5e2934785446189660b44875836d0bd5115e00b80770966050416880250d52115c62490eb06da42641354457802e12cc1688025003a008c35484571a223a4c6f8890c88af0c5c9694449aa7e0db2045c4410a8639dc12140898882022c0448828888b168c2f98a2486e3427caa642a185424e2c13d40a798fa19941b840a5814a151c05344399c7e39cc6c644358da23dbc38d403f8e1a00fc5ee442d8a261f3220ecc452242314220cc0f52bb90a1620c8505027e1aac39c828515b25524811887710b2251c30e8d30850b2b6430c87390a0a04fc4c2841d0eee20643f18284883b186420c813f22660ccc42c44198d56156496e441790f200c2208c1fd05b5102e29985371bb5100619793fc80e701cc77f41539f4e37240a98f0687e337447d88f0c87db144c6d443e7862e342c299800a87bf143c6624369a3f2180a121d05309c2022404582431e720bf4ad142438116022482982e506d23bd412182fb2b45090e0448f67255e1cac121808b205a403c3a782d91fbd0da617280891ece4abc39582430e4a485c07e808d210a021c758808b205a414c01a8d7b210e568c17d900f268219541b485d10b1641ea1d9c7332b450e9e044808b1baa568a1c8c2630c6908360348a3a83cf5a04018419787220b04106813f032e079c6a18948832f065c30c813f10ee1ddc411878924f225e21c8c1970c321b1c09f83a71d920e421d3c2c1041a065c30c83a70d56255410589570c66252419f8bde874f186c30c851510ee265a0cbc2c1074e1f8c09f83b307be4ca40f588e90b4a16ec1c081970c06041a0cbc2c1231e0e9c3f1868b027e0ecc1ef8197265207ac2d285bb07021a0c3b2900d07ce47fc197897287cf0cbc4b843df827e) (q (ReplayFast.packedGroup 6 0x17fc4ad942d0fd6079c4e2410990c20a2c4df81290062267430f8109001e0e1c2ff958503d6437c2b190ec8213218414580e3021101a603484fc81c7364483382d301c504264ad833100fa00c44ce8563137e27142d286190d0a217c3ab87610fa61e9c3f687c7021226a4090895b03de48bc412898f07020e340349631137606d4a96892d021a42ec1468d45087e12a411d823d02be0d3a090c9bf138a267408489a90c321a142b187610f8e001c4d9857b23de26ea084c5630c321a143ab87d31e9a1e0c01891752d3a08c4952897e81fb0e041c5943d1339038e0988d1503ea0832041cbdb0b0e4234841813f17d5020630e861280ff0e041b4407d80fa05e403f8819054901fe03f80810106471421e40858d4e040c1be802880ff02140f5807d119201fc40c918f0aa20414461408580fa021404188c9027e038c461810510ee57a4880902680ff01fc42640e3a65220042a8407f80fa14ac85f86b300de22b203ec07d0102021403f88751a8a1f443be80e280ff0ccc2b28081010a01fc07e88c11a8a1f443a1817c81fb33ec084873a81f31a1493f40e380fa0204041843d10d102ce283944680fb01f44668081010603e203ec0b3062e02cc03e8081010a01fc74e81451eb502ce07e807d01660d44040808500fe0cfc7af8ea3030a3e72059c081010a22744568331238e1dec3e78d45118101f607e808101c615d403e80b3113a22b419891c7252e4ec2059c07d01c615d40408085010610f4acc877b0cc21a5c3e78555116901f605980e323561a8c8f3807d010201fca6e811f062e0b2480d8e692552430489d40b381c646ac04080830166048418b8f52824302040418351115a0d247aa40b381c646ac2ba80810106566419f86930d2e1a547aa8351037e0d541538f531e9e0bf40598efa81c703f4040808301c6227407cd62f0879038e090817f01c602040418331065647143c187790fda1df4198869f0dd2048c07c810723f6342c3914123a4f2232207cc0850106187430a865b0d95038e07c80e30692048c09e814583125372090c0e3024206240a2834929ba04f20a2c0e30242062407c8185010653741a88f7e8243038c07c81210d42174403f808302463a3c0db93611d1a4d7c28185350781048e1a48123027b0cfc456412380fe020c18b8e8c824317449fa40f981f2038e07e80e3049a093c06793ce81c702040418f5701c6020c0408f590dbe3d548b6835081c71ba407e84832632479c04080831e82038cac0844f2c6602a207ec0fd0242021403f8e6d194a5aa40c38e7e824303f4090807f01063274a839102824347549e891b301f2048c07e808100fe39bc0908e70824703f4040807f255a06e40d98e6482431b7c73540fd81fa479c37491eb020e028c08487b30242237446088eb065e1a1c3b0861b120104863748081010a35142bc87cf1082048445e93b1094a45444564121810202146a287d10efa020c21e41098102020c9168109087a2302084c7c7010202146a240fd83165aa4042807f0106479c07e8c9d01f2329207ed1e72bbe028c929816f2b26094402e80cf1a4103e69f0860e81d745b42e0964d038e01bc7cc40d9850a414a069c01d004a4cec689409fa2da170204cc01305bd015e00981290a82534a026c0570c42094c355804d013201bc15288190fc6034c2b785b5025256140f58d131f82170c04f83812c6208cc96740d380ae01342b782530b6a1aac09490e92b090266026805704a61aac046c31904b101360bc86210d1601bc1298e95251a013404689cb287e2822046c179054a205c85280899ed2164c98a405782f20cc403781070c4244ca026c1790c420ce403787d88097012c0bc806f0c3e1a2c2b18e952519012e177804b13d62b8493c86830f065a9c590404b8c46109ca2c82ef0d061b2c3b287891032012c50389d705720a944fd404ba4f22ecc47882a51bad00d62828023002e048c96283a91439001e0038045038d001e0098319000e012c0228015002634040268057053e283401a81790c3e47c202bc01528ce023402b8477093e03b415a8629038a0ddcb38404d809639e4003801500263e440268f93085e00d402bcf931f7e3e3c1f08f98809b012c00380150026094c63380f322e203b43148f8505023e346e28289009a470c7c78ce51f3100d60bc8bce800f004c0448319009601140e380150026138412984f309de440c7818f9703523b0c07c8e7900fe3e44238800718ce034c079917101da3e147c692f3051233d2003cf911e063e5c0d48ec301f2015c73c8035000e3e4c06c82e9085e0a0c04c870f23be04f41a692591f1902260228015002612ac6b5808901fa042407540fd802a35acb0e84ab0026012c04480fd0289042649390f706de11e41dd805104aa567c7cf40fd819a53a495c80eb19ba06bc18c800791fa3b0c7c98f971cf23d0c0038f9081d7322c28140898096011400992ad036606e40df831911fa357c7c6404b80260c6402280150026338c0e3804b1426242c0738c668097021cb0e8a5d00960dbc0144045895604a4022856f0336028c00a80fd1d3e03aa022c12900263374044801302f215bca89959f01fa011431780a311ae36b466193ab249503f62b79513002a026a022c01306a215bca898319095659b40ba801504a60eec0759455008a36b474d95431bf6) (ReplayFast.packedGroup 6 0x22c391935700ba1adc04580fd014b0c5c2a0408ba6da0b2402984f309d60c5404583d12bba0122045c3c107aa0174067826a80a7011c07e831721420f92023c0fd26da0b2423c8c6d1972067c27080e700a6022c0248047018e085cb4684fb02824b5c6648029055a0a74b584049859213cc27885e52d19011e07e8c6d197202f423c819f09c2039c029808b008e0c5c02480d10882090cae7889a809303f46368cb9017a11e40cf84e101ce014c16480c502865a3410a85e50bd217acac687fd096213dc05282d9009204040e08125038d040618b819f27661f0402b806f1cee56ba052c2c911523502023c479062e0b243148d1b01a2050cb4682150bca12c40fd96bf008e5612045c0fd18da0c5c05296010026022a052c05301fa11e465c8c6d017a0b240529415259a191c10b968d09fe13cc0cf8317093e072c3488100814b014c07e84791972067c63684e101ce0b2405283132b1a13ec2ae829d0051040673b95af1f4e0fa46e540a5997231b423c82c90bca5a340a18d1c80a703f465c8c6d062e375417d82fd00a657c4323842300263984ab24053817a11e46ea80fd1972067c63684e101ce0b24052805302da06dc080818901f6008c8ce41898c5209f2080c479017a05b468b8dd500a603f465c831703d200a4080958482db03f405e80a51baa32e4636816d03120b64ad981e9236656e42b894e88313361491c94e682db014c07e80bd014a11e46ea82fd1972067c63684e101ce0b24416816d05b2361472f802909e2088474a818a82db014c07e84791baa0bf465c819f18da138407382c902da13c472f9119032905b605e84791baa03f405296bf1d2a20b417e82fb1972067c63684e101ce0c5c164818b2232394c0d5841680a703f405e80a508f2375417e82fb1972067c63684e101ce0c5c164801902da0494416818900a644640ca84172d7e06ae69c833b049234fc0d5806f14ad06ae69c8d3f05ce271c52b8aff1489065618b85428313062407e80bd059211e40528c6d02da0494416819f062e0b640fd8e95031613ac26e854283170bf419d83171ad610e43e081ab0062015c48b891b00de086a0c4c0fd017a0b2423c80a518da32e46ea816d024a20b40cf84e101ce062406882ab2d89062636b82c9024a006417e82fb1baa0cec0cf83170312014c1408113223209242a18e77181a3a145278a4519b2271a0c4d333033e0b640fd8e9529d2155c18b93390a8639dc6e1843900ae510c97b4125824a22a472081950ae2200a0b6c0172339029616480a5036e05b400b8049115205aa0b6cc6d014a06dc13884791baa32e40cf84e101ce0c5c1648c672b0a467401180fb0146468a07dc4b10b52080a052c4791baa0bf417d8cb9033e31b427080e7059203ec0b68189008e0b64ad984b1054602920c4c2c9062e067c23c8cb918da138407382fb05fa03ec0b68dd51b0a00a4024958482db46bc65c40fb9baa32e4636912d0bc213c407d8c671a0e115498e40fb8092011c43c87c10061039e2e882e50e520f1caee80bb0e1a0bf438b86ef050e039c36e90e11a32073c0ea95690e25039e9128d18817b067c23c80e701e602f437595dc817b32e463682c901f602f40a091672d1902f605e8cb918da0b240b680291c7a13ec8b3855c82db03ec07880e7017e02f40cf8cb918da03f418b82c902da0b649e991672d1a32fc8c08d6b02d610e40d58faf214601bc6ec85ff1a0505b607880e7017e030405e819f197231b407e8317059222a402991192666125412a85431cee305c7d340fb81e6039c05f80c1017a067c65c8c6d01fa0c5c9b682c9042a17942f582fb2b1a12c43fe84f109ee0624454816d2a86092c0c58e85214603ec03783b28317363c173418986020bec07880e7017e067c18b82d903f61f0402b806f22ca065421c81ab076503f60c4818b26da32e4636819f06da03f46ea8461059208542f285eb00521ff48578e5c83174db465c8c6d033e0db407e8dd508c20b24a1784fb29b6450416d4189a6da22bc3ac807901860f541e9818922ce03f61648d7101fa0c320c4c0c322ce2bc20c3d385054106161ec9665204a474406780c3289505fe30c863303c505f6342868716b905be0fb86252b1e599c15f864e82bf59245b241318262427a0a2c6270ae20e4485e413d88164bb209bc137045208d480741379fd640e2086c22d1e2503f627d85ea81ab299c5558133222a15ec33484e6815f149434e80af0c12212a057c1ff075235b419481f904024b7c96286d70daa58641ff80d480af03f44bf833f015e26a402b810d150626ca086c01306a20c6450740af938a1a1c07e897f067e04344df8619015e4eec496410d81fa07f4a6385c10c6604da07ec97f067e437c018895b056604344d48687138a187407e90c2821b25fc018895b021a26fc0f7813c821b04344ad897f0062358c0f5813d83222712086c97f0062256c958878905660cfc86f899d0c46048c4d48057021a099427a89c482471a1c63c4121866a1112084c339088903f67828057020d02be4bf8057020e02bc76489bf135203f4343803121be0cfc4e286190b4a52ac8618231104902be76489bf00ae26a4018800f0bfe041c86f88f9138901a60578cf70fae349a02bc86102520a2c084881100d20b7418c805702520424034897f10c20a2c4df8031001e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc13a8b8d15ea2fdc2a18e77020e187468694e28093071c55f82d9267a150c73b8fae808f45b401081eb003a0a7c5f7804711a25a3c00e81f1054a234441185a50f124ac45794047809e07c201dd16d0042336c023805322da00ec037801d03e200840288021003a07c466d88b905b2003c02489191ad20bf46974053804245b404d84c7007601bc00e81f100a2003c8808053045a003416c805917d63b5c0aa804920110166353801d03e200848b6809b00760144164805c80a745b404d84c700a61104726867b0d4e00740f8802100760144164805900bb189c85e85710c9601246b08e4480b345b401d806f003a07c4010805117d6008466d80492a9a39dc7134053a2da026c26386a7007601bc00e81f10042014466d863b0bda44049408cd50c82191c9048d9711ed014666d86350e1a08ac8808488807745b40108cdb003a00ec02e836c807700748b6809b053e01440108cdb008e110402481d703f600ec09483708077008466d8047098e085c353806f0882012400e800f0592362473b803b05ba3a64778830117b2387c0a78f3280771a9c1648d8905b24a2c8244021803a07c4164805320360b84934806100b218a401d8d150136150c73b84c71fbe00848ca908f04f6191485b403b80a618a402c82c905c249a480d801d03e2019450b81f71ca6131c01d4065838e2242030c2c905c249a480d8cb1003a07c4821805d8c6a470436d806f1ad101660298629109e0074ae9829f05920b84934901b1962003c0f8805d038e0464448876906020854b38891f0a8639dc02c405d85920b84934901b003a07c468a85431cee10d402e8215235e21e466a818f1121017602995d30d4e0b241708d15203639dc2a184351c9618a44278e4d1152007479a808519be020a02ccccf08cd014600e800f00a207c2029c053003a07c480d800f00ba531c14f805180a201bc02c405d803a07c416482e124d221e480d800f1926225c67e806f020a016414f405385920b84934901b196200740f882fb00ba2e3457a82b31ad2014c028829f0c4a531c14d405d803a041414f806f001e0166838804d15ae0cfc96d4053832640da028ce75009f2e345fb819115e9011e00e800f0c6a07c40248047143a44d473b40498a82150c35484ab00263bb408a9532808f38cc82982d92aea31dc7d7830119864af4183813680430b2416d901b05c2008401dc01d001e0b24170901b05b607c400981290a8228740e38fdf0602119a010c01d001e07c42a18e771c663f7c6f0830105f640e4233910d01de072c0d986df041d007ea9982e0803b011c00f80212bc60dbc9b682c9009e007401d8dd519e25b64014403b80420dbc164936d003e011c01d805907aa0074af1804f062a0c3c02485e52c2a17ac18b87fd09ee01442498d892032574c065852d0a422152028c36f07aa5a0ca52403b803a0dbcaf1804f26da0b245648051007500761b795e3009e4db4164801d002e014c2c7955d292e033c06180cd0c860c542f296bd077a0ee4ae992a71d7d014e1b7936d0592014c02cc0cf0c860f44447405386de578c027958d002e007416483d50b52181400980fb249d013e9b682c906da0f1c18a864307aa0f4c27080e6808f00841b7936d0592011c02781410216163c39186810c860172027d5e300a613ec2408312808f19d433d802106de4db416480470b1e557402986430bd616a400b80ff2af218140528c6e808f13cc010801f0282011c1b783d50b520b2433d86750bd6578c9b6804f22a616a433a867b002654cc4ec960127b9013e8a986750592247c6c49584808f19d41b7936d0592032402390ee803f00841b7936d0592006400f8023009e19d42d88d2d03ba0f5c1e083d5197231ec52e8d150186004c2b686272999013e01195e306de4db4164804f00a613ec240868080a7163c0668146809f008c00f801906de4db4164804f00a60ef48608cb1062e14fc278910100ba05cc38b88e525c5014e011836f0992134c880868104420174087919d02e61c5c8b386431a324d640f082ab233d013e029804f038e15bc89a812909b2163caae86430ab9013e1b7801f009d014e029801906de4db41648d9f19661f0418b868105b2133c90f809b0779014e00f801906de4db4164805907aa0f4c10a84e106220c54073805329f10166011801f00320dbc9b682c908fe190c02e8315061e165c10a831707ae015c94281050779014e011801f00320dbc9b682c907aa0f4c10a968b06220ef418b80571ca20412027c023003203dca5f404799e200ee027934e804300ec0138025059200841bc801b06ee011c02e8e3d06f63cd41ec80c300f2599465e86a30a820f92023c03b06f60de400d80250042009c1648077008e01d479a8e3d0481011e1bb802105920bfc65e817322ce190c38b8d1900ca046201dc08b2712014c07e808b05fa0bec023831705920b9432183d507a6174427084eb09de02f40738313199200ec15180c700b23cdc1f48db280b301841f4805903520732030cbfd1bee075432890e10ea636ea02cc05907d20734845902b08ea19543a691e921e23244030813a818f01f4172907720f2387483a8f3100de0a5423a822d0352015c03087fa817b014c045864307a613ac1ea80fd008e0c5c16480bd19921944af880c58026150a05ec71907c218d2045d36d0592) (q (ReplayFast.packedGroup 6 0xacc5748af32d3a08c49ba40c795ae2dfc5c581ef26e9031604a916d0dae1b3ca7e8fc5068e376c50740c3812a45b45068347020d02f605c829f0d0a41c430b90c30d962b5c3b18b8a81731b5c367949b0129029657582b300b1027e0108178812b00840bc809515ea008491b8a12812b00840f88b8d16960ae43c191c505ea2fda045c4c1029e46a4136408989a24bca042c1070ec901d604286870c4a574c03a961907962a9458794cb0af63092042d333070218940448085020e5864895809b28bd0226ae994a1279a44ac044861d2b622c3c4318b1c8113574c5948ac32782532a042c089066a02143658ac30f120ae2044d5d3277627c404d83cb218e2b9458a4085866a1d849169330810748dc2e08a5714d63d1c3198ac280eb026c01081c700730c6401c405da2da021403a95eb0dd2189404193330b8e19bc77286bb07fe020c04286e926660172041c08500ea02249668d732bd659cc041858a8113021403a92cd1ae657acb39808901071ba40418727298e16a4154921a8113021403a8c932831021e5778862810b189437486570c9e11f404290f90e4e50a435d86c30cde1a8c2e38a2d05b2002c20391c91aaa2bf40a581cb0f8200c40158d2e810b1894374865719a2193c8b68a2d010a021c0448405001614ec1d784d3202a4b2ca74814b11724bcc12f40898dd218940d385c6810f189437480850c9e45b432b847d0a6a0d4420c9092810b18943748657010a14d42998087012a114492b40878c4a021c2288e66810f18942e385ab2b15021631286e90c9e45b4516865719a2020c04288b90016472457e88a4810b01d437486250c9e45b404185570cae3344282848b08fa1aac2da8031010a0f748e4882b080a173c2e391490cde2bf431e86bd0296072c141831f08ca0b649ef84e90c0e43343ee8767057a0cd48a64085a2da5994041c3950e4d01d63168d7d0dd218b42d4816f01063d140fe85452b3601d477c40838dd205bc33a862d2b36112c22c8ef880fb0a64703407588a6037c674406780ce01d4620862d11f607f443b85c100fa38ec2928053099a376c99d407d98461a1c5d680751882019c43b85c101722da41a0807d180a3b2451982f9188d01f603a8c4100ce23ec0fe8877070617042088eb51bb501d603a8619188d01d65d6868500fa45b403a85c1102e49f419790a501121bb203ecb69175a1a1461d832f1ca901d6152809e80cf019c5898075188218843428bad066a45b45558b6905660ae403694530f0618c403e85ff046e4b542b18c0480fb1f8c589807518825a0462340678b8201d46208b1300ce236c94e4075962626bc03a85c1247e019a03ac9af175a2c4c19a8aab05661ba431283650f0a1e1c3c4872d0fb601d411b94eb0a52018c8ac835902b2044c602812f267a14ec4e18351067e09e203acbad066a32a406d8c23180a188c091406795564ac45d6405d8c4a061476c83cd23164c3c772405980b22b6c0338ba7020e2e9430e912f15c501660338ba700b207ac02e405980ce2e9c03a8059278e2e940338ba70d06041c5d185ef27ee20648c7861929f643f418d876480bb017443b8ba080eb04145d0406780ce15e45cf406780b22e8c538916d165e082461882c7168101863b2944680bb01645d1805d0be629c202ecba526521f843b5805d00b22e8c5978a7118623ef202ec0591746168c5d2861922da49445d34059917e29c402c86e90e4e14145d2897300ba2e040318061174216942ff879b171e189c0a281c71b9e214c0cf865680c328448b692ed0c4a16a4a6381f92ba6068404a83d105a603ec8c5930d0a01017602c897322da2cbca849193173901665d3810700b246f45ce405982f20f2c0104053874204e201dc27301ca46242e740298b5200a4b138020805316a403786ab020a00840fc88c700760b6429e879d1dea0e9c6c183c50b0e00a4846877f29fe36d40b08fae80a307bc0f58685158e2cac0298679058a0cfc19786292d52155c0288239064e1df436580558c322d22028c69304f60abc0284053965607bc56381eb0ba20cfc1978629054207ac17092692c4a2cac3498051a5ce18cc5a4404f80fa0982024c07d22fd011e9798056807716a498186a719620ff41b6839b007611041d6881d121a01bc2d483fb21aa011c860403b8b5200ec1fd9302807700ec02493cd2206413c02790511aba1a9c2d485e925fe435402881bb010e2f8c4734051a66617441fe8e0f07ba01242f4800d05ca013c82880dd034a3f4c1d4905321aa0f2c2d4863b10160b0c68488b9203e4a0432a8ea1236e1bfc990404f8b52013a024c03b0b521a9c2f691af042e0124027c3f92605012682883c50b5217b49e69103009e0fec1fe8048809f413c9e685a92a3a171c82587330da610a49bb921b183901262d485ed1aba435420683ad260a015492480478216040c3a880568077019c9e683c9078a00ec828828507ba16d482983fb0806412c70784210066037465d904e80770ffc06c4021803a008402381fd053e1a1401d916d19b6003c0e38049009e01bc5c68a1b17ee0cdc2b286191ad22052027cf991b9e3ebc16c81551d9501260628540808f007401d886f22da00840f581f1038e011ca0e94ef141a3c5c5c68a1b179e2bd491d8268808f007401d8047038e00840fc820122da07c48c580490882) (ReplayFast.packedGroup 6 0x14202ac0550042003c02d80d3011228d45b68bb3136a309c0318523022e056ca7994088113045407e80551342034c0449047001e23e44dc411580aa034c0078063022a2814500811d00b10456007805501a6018c010811513f22fb45ad811d8712148c39841158682003c02a80d300c6022407e83610f0a1e5c08a8a290712148c1fa4115801e14a402a8107001e0154069806301fa0d041b087850e5a056c08b808900a22c1c14881c71b9d034e010800f00b627545588a75153a21f453180310712148c08b929f28110226010800f00b603f42ff8a3516da2ecc4da8c270682148c08b8063284e0d8202ac00f00b6034c22080890bfe17e4626805525d90226044802100b6293c5588a7514c6188434285192a15034e37491fb1bb62afa044c00f00b602244da80310bfe1ba48fd858729fe376c82a40898522008402d86e90c5247ec05e8ddb18ba034c3d481c701110156010800b0606015416a911881a7102c2998149059a034c927405b822a0f6c08a805b0042017491b405b80ba04540fe8101147230b402d8057018630fa08ac10101fa017458e8a39156e51f408a800f00422dcca408bb90d2e532c15c91d30afe52ec3c187850f0e1e243b787db023a048461686872406315a090c10100ba44ac6ba8d6305b22a9c04b411d8eba1cf458e82b31822153c0498e5b02460d6471481810cbe07b408e82f2822b040402e8a39015e30b43438b1d0216304472d8783156e4ac45dc410b9d6a126409041018202042c0bc8021093204540828121a79a0e941b98004822b05e415288230f120404074804d24f22b7a074cab101d22c5a085ca1f021603f4571410b821605e206bc0d72125042e15288230f12040493c8508820305e40808103a8ba0a92080c2a510421f6c397881924da1cf4172825301fa04040838a0500b214744bb8d951bde045c1ab817b0302055c3858cd682030a9441087db002628144bb8def1751013e1a2804e81ff177c2ee86df230903f6197882681ef018c3cd40f5827e0cc40c640ef80f6490c5d940e9a5622eca073c57109324404937407b8c32039c074807b2486281203dc13f0d161abc40c87e3265207ac30c918f013e0aec6c894f1065e01ea074c13f0d161abc40c87e3265207ac757809f04aa3644074838b24862e4a074d24300b1039e345813f0d5e20643f1932903d63abc1c0809f0d0605d412a80e70aae5902073c6270932440422e404b80963f92072d2331ab6188457d40df883a28f206cc0af0041020e010808314f903461c584ba819b07441128cb5199903162378176807f147c01f40c3822e452a05dc8cf01763b1c5059465018a2e6c2b683a318fe2ec48ee808f01862b9cb3b811300ae238c6f740c3818a2e6c63f8bb10176282c0578bbf0d0a1884b4f87d70185031605d8a0b015e2efc3428a7d018a2b9c0f785d7047e2f12062c0af177e02ec7638f4d0fae282c00a8bb1018737bc02b40bb88362ec48338d9105a604a42b788cf017607d41ae80e3026250dc2c2815d08b62ee205dc0bb1b2204a42b780af21d102ee20d8bb1025202bc5df868513c613f48638ae70a0a2ee43108e4680d3015c007802113ca018cacf83511c0d01568808500801f0084007403f8af201a2007c0551656003c4fe8a151709003e02a800f007e0162007c56f2d66003a01fc05516561a5c01f96b3058e02ecae9829f171616945c286870af2036205dcad7246a2e2a04ac50101ea1ac4986400f812a1d1c0948f6f001e376c0a684f880ab025401f805d1422031414f868500aa0296197887280ab0254052805d00aa0a7a052c0a5012a01745f740a5807e574c363829f0c32039201fc03f168e2e241a080cd053e1a1434b80bb065e029205dc03f0c322fca052c03f25fa2f9a028c6850c4219da01fc03f012a008405287ef00ba0a7c0f885f30176320402889f5066e2caa05dc0a50f06008401f8b49143250245c54051812a017414f80a5107607c42f987ef0042030c31993f11902425419d8050814b00fcb30809500ba0a7c342802101861d9430c80e7169100fe01080e9168615e404a80a501a203a45a1803f0c6607c402e829f0be6168c06f86c70d261ffc92d84130176541c59e40e9807e02540f8805d053e17cc10481d92d7203a201fc0950ba203440f8805d053e17cc2d180a5030e1ba45a48be9041200fca8391eb179a2f5c167800e81bf07c406f8b490c66169c06880c3012a017414f8b430be63b8c20988b11679037e05285d101a2061c0f88209001a037c073cb8b01cb44f42bc8be881bf02942e880d1030e07c4104803f018602543198ddb008a0174a83829f2cbe2f4c3da85da809f15f402740db8c3e20da06cc4a50fe5034604a805d03e2030c14f80d10242008456385f303b22bca068c0cd053e2b5c06181f120e21112066c05d0129030e2ab8095018603340108ac72d66033e1a886e9089619e436d829d17b903361728557014a025437486d92d660d447e586da8193168c34982090be63694063c7710fce1772062c6e923f6041a061c0c303e2025402e829f106a008459540c383e20254061805d053d030e9c687e10ed6369205ec6bb0d861a846ed40a5814a025436786d72d5102e60f78190814b1b5c367809529fa07c405c829f0d0a41c430b916d2d660d440618757017a1f4c06280a5018e))) (q (ReplayFast.packedGroup 6 0x103c368806100f60d0402a8ab501c618648c88ab281133dbc36d406180f618a417280610ba2061c2f9820906820d44802406180d60b941a0807b00c218a437485570f52033c685810680c3018462986190d0a1002030c07b00d60d0417280550d3e4bb43938505011201841f380e3185615c46078f75187a542400785ff1db901862d2806b0e4e1414976869f00f60d0417285b500aa0f9c071857100c254240078d970bfe03944d080f717f103965e3835120bd018603587270d3e4bb41f3850500f61a1430c862900c207ac72740618c3201ec314806b0dd2018475387e10fd242943ed93d72842167a030c0550ae201ec314806b0dd20d0434280e9071603940308c0281d30d0434b8c1f2a1d039602a857107161f7c60140e3ad520254147811481130224035407b80d601ec0718a4f163603940448b1881cb17cc0ec40e380f601ac02a80e305721e0c3ae9247011e041c094825908163bf2071c07b00d60154083812904b21d1c98888ff1bb5022697687270816041a03dc06b06820b9402a807b2a12003c04480510bfe254c3a38529160e3b7457d85710c4e098c90094fc8113293c342963680f70d0434b868500f60cd431080512b06484a03dc95316220c24289950e80d701ac0bc806b0d16039404480e3287e01ac03d803081c70394044806b00aa03d4071809b0d3a041a071c08904a601ac07482a481130224072806b054a20648c787e300de1a2c02a8877004203bc15d807b10ae038c4ca969d134103be03580ef136902260448ade81d3208c3c480e881cb2edc044c10300d701aca4180e5163a0cc40448c51156e07bc0358c110c3e1a143ab87d30b22315c11f939f1d4e10cc13340f98042002a072c05501f20394616804501fa30fa072c06b1822159c31480f916e603940358c110112314430f86851c9e2ee207cc0e500aa01ac608808918a2187c34282c91a2a2ee4aa880a481cb315c03580f92aa230b40f58c110112314430f868526ea1f4c07240f983f607d448280550ade04a4b3d850501f103f65b98bb9065e01ac608808918a2187c342948315c903e602a804500d630440448c510c3e1a145dc948329764a82072c5cb1771022602a8ec90111030e28387cc811301aca418625163a153c4828055066202242e085a926662f840d0809b05160e6c6168c570d0e08fc91a877316e61eec1fe8713079657546b2920a81132ee458e833100d6520c4828055067e0a2c616868722f6315a035c90500aa01ac628809b1d92241c1058c57163a30b408385c10c3a08fc31983310d0e4732035c0550ae21a140358b730d2e0b1c1a48bb9065e022458e80a3156e030c2e892790b0644f48878fb50f06057423a8207238a066c84e8129048a041c064c6190149030e0358b7317720cbc1a482c70d2e2a9c7da4089977201ac5b9808905ea315a044d1c50f060ae455b406b97721a1402a806b163a00844f18107014a186462b406b9772015403581070042106c5418c3e80d718845dc833f0d0a19dc55b405b8712003a02ac0f900aa022434f8d0b00b60154080812f01120324342806b01fa041c07280c3024a29d2061c0fd00d6040409780f900aa022402d80c9020e0394084950901850426083834100a22c1cafc9509162103965318acd16660acca2494908193048c5b64089825e01ac07c805500b603f404480c915622c5c5d996a516da309c159806d0d0e514c31892d501c90326044810100d604c40648bb51402042456f40c982620224097810100d603245668b6f17da0422064c1310112040403580c90ad2279c3aa8c2881930d04098806b00a2032458c41318d0a04bc080806b14ea298c092ca4f068218849dd4089825e040403580f900aa016c07e81250ce21a2493280e502621a140448a7514c62feca9d408981fa016c080812f01f2049434480550ce2499403580e5026204dc5b78bb516320c14044413781fa016c080812f01f2049434480550ce2499403580e5026214dc28d85f3026e2ccc5c98adf29e208240498e87270a3a2a09bc05b00d603940978101026e2b34a7a8108826f1a1403580fd0eaa0d04288881482632ac45d98c4d16da302c1a08209110e197c7da412581f2342c02a410181f22814080916d13f104064ea806b13d2016c51a805529961d5451b83cb082901ae07c805501fa0404092812f02621ba4a84933510ce476c39382af0c6214140358a0513f21054975406b80d604dc061c05912ee030c5d4413786ca4bac3c08e8116c901ae083836b183e53fc30c81171a7a057c41c806b04b504c608080f900aa04c450289772a12476c5d480c300b104c6097810101f2015407e933525aa0abc3188131292a2dba098c69301fa0cfc973412fa2da03e2092c0f900aa016c07e8124820303e402a805b01fa0404092cab1146a45b45b68697024631341048bb306820b1c7da41239766474c1e58c388243006c0fd87ad276e0b8208ec765107620dc9cc8aee8203287c07c86e902021a14657811d091603e402a80fd2a1245b42ce949d0af64ff45b2411d8c5219342438ee4822b18a48b6915f22061402080c0f900aa1a7c8b68d0b0c5215cc8af85010d62348207cc10117720cfc080805b18a228e462b86190d0a4eea02ac1010042015455b831900d1034e342861f01f2430c8f090ed0df6199c11140898682) (q (ReplayFast.packedGroup 6 0x2e9201bc9d3059222dc05181152a9e580c88280370166043c9e89298806f0314aa780a30c5e3a4494a85712b72580c0ba83dd05ca109c66a8499235e00dc066846f08da1b9a01bcead1c5e402c01b822527050336066803702ed03367528d9b1d160a4c06e80cc818b580c051857102ea0f7421386f919aa12647438fe11fb600dc0624115814615c40fa82d926fe36b466191ad2495040e02582a510321f8c037862f109e07ac994885d2486232a042c6d51055013622b812d2745012e08182c100961a0c02691070109013602681030582012c34181070eca186492189588207040c00e85b5182a05e4152927d00961a0c64b41098ade345409490e88207084c04f404b809644bc08a8103054a2064164806f0d161f8c08482e10226456c00e4115865e2c12084c1eb265240d2081cbc31649012e2da809f0426012c6c881291485040630f888081ef1c34006800f0c0217e42e083af076a189407b831881fb0e842d484412bda07f4ae192070b1e31b4a4b889e81ef0c8c63040df870a003a059c6d10d9e3a44aef8198812f2efc0598097147902ce0598057003a157c0ba9519223a0dfc5bc8c330042084ca5a800701bd02ce00e855f066e54646ec80fc812f025c05980f6812f025c59140b381660114083917d1c860292059c045137e02cc00e40fd86c220546a8878081ef0cfc622857b24ba210c42087890fb626fc289913081d31e0c3c087c9214a453a072c5590af24bf43b086610f8e42b2071c1292c623f74aa6849b1bba0bb42a640cf894a158421840b3820e30cc1bf803f1479025e5df833f066a094c55e82b3296e353c3c18c45238a02cc06791e50eca28f4083841b012e0962067c253296102ce5df865f10ca426a035c06b0041025e010831880ab028c109812900aa3bf2043c1f5243d00466dc85491c35002e0059379019e45b402e8bab012e00445c8808715de0d442c3949d20d5025e07b800a8023002c36380cf26f20cc42b88add29fa45b42808aef01c62ebc207919100cd002e0678101002202cc0748bab0d0a033c17286970016019c5088baf25aa1864318811c801729cc05980e91756168c2f9800b15ba188407e400b94e608240748bab0be6174417280110c4e033c374801d030e025c4ba800b042634d402c90bd06fe280a008c0e917562e4430f80b30d0a033c8b68a7316621d5c37687e70f6e2ebc008869f25da1c9c081850507ce039402c401180ce0044640410387160e1c02c8d0b001d04068b68b3081fb4dbc53940b38166158c5c840b381fa02cc00740fd8426041a059c557019e1ba40748bab07ba45b45088ddb14e62bbc1a88b3100ce35647de90d10eda02cc56e40e980ba033a072d3490039033e5d889750d56033c0bc82a500de20643f1918f01d22eac07280592ada1a2c8b98b9114e602cc56e82bb175d02ce3f181ef271a02cc03340e581d203945d540e982f21aac06780ef2ada21dc56e806f020e03f407495d081fb21dc07bc33115b903be34e809e81cb033c04f8d9114e6084c09f81eb0eee2e4440c861f016650d4033408781de04fc5d880e522da007409f8bb10b6a01641c58087002229ca043cb310dd22444282808681df3d2c00740b38fc602cc8c787e30d0a17fc2fe800f17621a7c6858059020e2ebc30c8ea726ea1d941c08b9109324b5431386310c22103c481937881d318745d740cf9406033c02c868b277e0072067c09f1406084c12a8b9102f20a9440c87e324fa01bc0f5868302362b7443b8bab01674ca45d740998d0a5aba044c319038e3e5a01cc179007101ae29285372a36026201ec6c7030100ce019803d1b7d0186a2a88ba80ab01142a0401d80d60174059801d00c2003c02a848f1725015603586e900c200740448b3300aa189c1a883490ae242f413186da816700745d98a7512ee03a405980ef0702033a077c089003a2ccc4bb8061001e29d403586e901d202cc5d481330a2e01542b7951515be0a448f5814d0ddd03a6030800f00c617fc00e80590712148c1fb87950fc6498c5db40cf803a25dc030800f00d601546ed8a7513ca486403192fb00b102ce035874700a901860359509003a25dc00e8ba900d645b400e91931665007600e808900c22db40678c27016630e49f993e50a0e49c44da40b380d6542405940cf80d602cc00e808900c22db455880550e8e03949f294cb162d02ce03580550166033c12c87471bb5033e00e8061184e1a1c0448b6d156202cc58b8341020e19dc30e8c4e8167003c00e808900c22db41a08ab100d601540598c27019e327c2b88d97136a302c031848f070a38749658dc881670074044806116da0d0402a806b0ade1d1c09482911bb6053471889b480c30174035401d80d645b4030801d14c62b340f7819116e10076035916d003902268b6806a803b0154035801d001e03940308089020e02cc30c8b70816701ac19f868516a65a12044c05500d6007400780e500c22d6c1978685169e2f2c30f87650dd218a4a8480b316c9007603083dd003a259c03083dd003a01ac1a88a63065e0cfc02a80630a5249e43c18f4d169e15c431782630112381c35c8e14811315c40448ed481cb04a429b835d095e553203dd25d0e7e3d22030c06100d60cbc02a807b0dd2039476a8a910c3e5aa42ab86850c52330454e93731569039603582e50a02) (ReplayFast.packedGroup 6 0xcd41a09350808303b40388cd121ce010435a40d181a2542414840d199a21ba406884990179034607686e90d86478c20391450ce2136c339872700ba376c0908070818b0e1c007409f950e003a025c8330095025e247800e80ab03c4610809b039100a61ef800e8013025c00483db013e040402a802901c1015604b80550011027e04b8009084e001c04f80c4819b37bc02b409f95060372004c0cd01c20024014c123012d002606880cd01c2027c08080290012003a068c0cd01c2027c06b81010ad603440078029812e03740578029000a0acc69240d7812e084c06680d701c1048e10980d782be0374091911c81a3037419a80971f86123c342914d000a0d0406c80d0819b027c04b80cd0516001409b8685003a156406b4097812e00720afc02101a1035e06e83350eca1e0c9588028812f035c34380dd0ab6029406b855b012e04dc0a0815f007e015a0afc15f01ad025e04b80d71d92057e07080e786fe015a04bc123023e027c06e80292996034401080e702150016002809681b3001406c4069800a01a2041c005010502ee00280ba80eb001403a40af800a02ba0adc0051cf9011e002804680af001402b4159800a11a2056c0050159032e00280ca82af00142e04155800a340a0a6c0051935052e00293c4828f00148df4143800a4a1a0a0c0051c8504fe0028ec6827700143d24137800a52c2098c005218d04be00295a4825b0014a5a4125800a5702091c0052781047e00294a0823b0014a3e411b800a23d208ac0051801043e0028b56820b00145814103800a3022080c005183903ee0028b9a81eb00144ee40ef800a289a075c00513e103860028a4081bb00145e240d7800a30da068c00516f903360028912818b001462540b3800a2cea054c00516c5029e00288988147001458740a1800a2b9a04fc0051651021e0028ad4810b0014505407f800a2a62037c0051629017e0028aae809f001452b403d800a29f201dc00514d500de0028aa4806b158c28f80d08053001456140258be2003a004c0050a52015a002c0050c4a05e4002887700121b542ab802500523c5c43b8e95206a362c077804f225d00a60bc82a50a121a2c19f84c4804b21dc04f8571021500260028877013e00240858009000a04140fc803710ee027c01a80251d2a21dc0bc82a510461e2478b850900be490c28a402591c200f2004c1790592001408281f9006e21dc037800901c20584a9f90e726fe067405f9167004a0b641854009801252a403781790592001408281f9006e21dc04f813f0642127431a811f00524aec328803b1b590026a54806f000a21dc0828037013e02a419080d7026a047c0048169039501be002809f0932027c1d289ec80bf04fc958833f26b5012e469800e800b012c002813f0eee208c3c492791779012e025801d027e15e49228196809704fc02580052946281a026c8930039012e0bc801d054a20843ed8893000a14141429135183100d6026804b10ee03bca07809f042603bc5fd813f10ee041435591330eee228441081ff06421f6c6b680350a163f3400e404b80960136002804d14ed012e43b804b065e0cc4522404f99f20072026d2430061012e025851d1a6e208c3c492790a3a041c8fb887727d1012e0838005153e21dc52580f5154500f608381ff07524b7a014c0fb005100de1008104800b05e403782a510321f8c002803704aa07ac994927d003a00f43418e972c7d00de01b81eb009900de01e8179054a00dc02588190fc601bc30f807f0b850136026960f006d01360bc803d0c3e00dc002804b00de0a9400988190fc6027c164804f04aa07ac2de887b0b42017c8aa80eb0d4e01346f2405f809600dc01e861f00de0a9440c87e3013e013c002825503d6170c1c085bd0b4221ec16488170f7e004c16c8c5909b61b4400e85050d021a9c2728066809f15bc6c88c592c9901362248680807b00f401b80050096013402284ad027e2e445cb8777102e42942bd964b173101360bc8005006e012c01e82a510421f6c00989ff172237bc4b8403d827e1ddc40b90a510321f8c00280370b6a1aac0258007007a3cbc603403da4c64ca41c081eb06d2095201bc17900de0a9440c87e3006e07ac01e8101265200145cc9243133500f602c832f00b2027c1ee806f054a206441087db000a041c7a6928311b21cd45478991056e0ac42cf92db009e0e7a01bc005003a00dc15288210fb61cd4449403780de0b241708113003a0a9440c926d0fc649f4341861f014e58341978058803749ac02f8280800b05e4025862f013e00141cb801b006e12641bb845f08ba483c0424037872e50f200dc01b004e084c16482e113c22b3a002c1790592012c03782a510321f8c002932903d60b848c786190b4a498c1c09161013e084c0898107003a3c5c9bd832d21510016025809f04261aac0bc806f054a206440b90a5020600dc00280a1011e0b2439e8107010e0134051828505c23a5c089839f1e2e00f420a40878d56012c04f821302f201bc152881924da205c8528103006e001416488230f12126400e8e97220210ac36a882b055e483c1b282e128fe0162002c09f0426012c317817902061aac03782a5102e429401b80871d22028c24c80048147012c0fd81eb013e0a944118789103249b43f1806f070201342df85c3050a199436284bf24f2)))) (q (q (ReplayFast.packedGroup 6 0x24c042811d025e1a1c3b9874101ae0602034c11d025e01463438872809b0474a7040138076033c098804d05ca37fc02886250196026c305928f064204d400e815d243a004a028c049000a01448be8005007601341728dff0d2e04c402481070eca1b2c3b687830efa0184a5b90c3020a0e2c885822b01a5018605082f50011013602680490d0e45f408d80a300b202a431282c9251e0024027c1eb032101360988049009e00140288107009901460518059024a041c028404f8262012431280cb0136041c305928f001201340f580a303220162026c03b0eca1f5c02b851f009900d60f78034809300ec01e803700fe1a1c2b380a4807700ec08f803b0c2e0504023c1f703fa3b243358ede807700ec022c0050c32002201dc03b007200846ff92370d8e002430e80a1009e021c34b82c700ea04f47da403b8c2e03c4444849913d900e61d295ad021500560b794aa8027197402c400784ba004c0038045038e00e2003c0070ada09740348047002a02b426386a5000a004c255831906a237fc6ac80611fa216e481e803b010605dc2048e06800f004c12e8015008e02b400380a7000a05bc0468048816302c40044049829a01fc024803c814f029c0024069802a09740238005015a05bc034807f018a03940278685226a03d40a6925480d3097400a801309564c6c892812900d1039612e8047002a004c2558045000e01a489240ad84ba02b40228013178102b612e8013063209645e0408384ba004c18c808280a73d9484485492101011e3128053002a12acaec80472666137436a8ed8808f005412e8013015a0ed404d8077008d02b6279801504ba004c04d8069863202b2029c01504ba004c029809b00d2134c16c80ad838e3e647ca803b02ea02b2034c6252bb2026c9998319038e3e3c7cc8cb902da02b2029c12900d2005412e801300a649a402340538c4a014c12e8d49019659c2056c319038e3e4a041c3511bfe4102034c01304ba0c6416d8069002646d49a240699b6e004c8da80690956135c0728a2309d901a600984ab0dae1354268808300d2382c09c85ad236a59c2034c6d105ae005412e80688107097400a84d121ba135436b85cd09a215bc16c89e5038e03f2034c2d900d2020a00ac0af0796097400a8531226a04bc12e8531226a047400281570b461a141098015025a004c08a81eb015a1b2c37687430fca1fc409591e11e4211042989135002a084c12e814305da03a417041438a6244d400a821304ba35ac074c11301d104ae12e8531226a1a4c00a8213070235ac08980e904121092074c11d01d203d208cc11d1049045612e8531226a047400281570b46084c00a812d256609742989135023a00140ab85a30d0a084c00a812d1ad6044c36590730e8617cca9780e98296060200fce250a9238b2009c013003e32a401040e58d9e194a00fc0d900271aa400984ab003e04ac07480050026008420d84ab0d52007c09580e9025e12ac00986a9003e008409580e9042604b400483cb02ae1a1420d811d0ec21f1437687e501ca4e3c1c08f212742013a074ca3f1176406a073c33f105d007e354801309560b24010953515261b4400f40cf81ee03a400e856f0ae2155c067811901ce045403f81050d0e538a073c01d0ae215bc07480f7019e046419f80e70d0e196401b80a30dca4b9495840cf80b203ec3438143019d046619f855701d215bc764917d1029039e2ab92130cc2039a07bc579003903a609880e91d920012074c571065e03ec2b78059003a0e2c02b851f0f96104c00440e7a1760022072c15701ca00742b8856f023203dc01b8155007a15e430f8693065e21b2072c157003a039400e86d10daa1b5c0738c8701f603bc2bc9279067e058c07440e782ae00740738085067e40cc67340e7803a058c0738059024a15e4074927881cb04fc342861f02b2055407a816301c905662f9861f084e04fc2ab85732452031405d861f0d0a1a4c19f92fc823317cc00e85710ade03dc2d18159023204920acc6930c3e1a1497e8ce7065e20ec02c87e3202d03de08a80fb0af20cfc07b8ce68287147c02b413d8412055a07bc8410fb603da08cc2cf00ad03f66cf805681ef461c02b40a7818a05bc03f40919c6a11346de40558076162c34f813d2289011e02b81c70632367c269804680770fe402a8005088205bc048800500fe187c01e8685004200ec1978e550039024601e80050d0a0e041ce83b100121864ad5802100760d0404881eb1d4e1f8485296070039024601e803b068234540ac4055880e162cb0d83af29d232240488625088200f402a8119064600ec1a080748123162cb0d83af191253a4a6383b5080e024407b822b1d6e1c5c07e40918b1611040eb916f08f210dc1aa96728093187c2b180a70d0a03d40ac814324aa0d141a184431e9a167404887830afa01241b24133838e0b944bd851302663c240de8fac82ff29842f98b6682f705ec012817314c905ee533816f16e9003e1fa800e82f30f8c007417787de003a0bac3eb001d018e031800e82e717e4007416f8bfe003a0b6c3e1001d05a61f4800e82bf148c00741378a1e003a071d02301c5048e2f9817e82430cbc64c410188f220c2078c05d0135032e7a280ca815f32a405740ed94620eda070c6790c7d03760108dfe81af045c02b40718d0e2dd458f8bbb1826) (q (ReplayFast.packedGroup 6 0xce07c800c80530014006840b0011007e016801f000a001c0058537001232a4109802900661ba468587270ce219b426b844b07020bdca2b8037007200ec8c9897880771a1479081230fa63cfc3ab4039801615ec0994037838e001c00583ed04bd00ce0028213165a29646548b35001a14dc00486e91a161c9c338866d166e136422585f305b202ac6428ac4803f007c00281c70aca0cdc29b80091952084c00386e91a161c9c338866d09b2112c08980ab0db2185c388928900661a14686851316cd00ce19f93ba802f016400b802d23a600142bd810700b20cdc52f89630a2637bc2cd87d5055e0acc8528acb273218a43749488805b45b40024021800a017454f4017800a45b40e380172a1200041a88c311b8e008452f806312c5005e002916d00b20cdc00b8b588043016400fc337002f03dc89e40118d261a54033400f801e005c008802102d2007c6dd4021a0da15247b0401182ee05b40084017802e05dc0b68e20802f38b40b49074801f02447b1817900a50036002916d06a20014010802d043e003400b800f2a1200dc0168033001e00c4033851301a9005e00292ed06a2003c0008e07002e40f40b49044802f003c1a880011c0e162c00b4033801e174401c800106a2381c01d955d2cca00cc81e403b80720014003812680730014a848005101200842e8821f001e0d4400685d1006e4fd41fd8101080640fc81e807d208100861a88cc3004100de8228205044e08acb1d8fd1069640c2019c179208100b6976800480433e34007c00522da001402e800500420014016800106da375c18f86e9001e001c35f8c310056016c0318e09076e189c85e8d5f23b2071c08b8d9c801f174401680011bae0c7c007802b00c655741ec8dc5243243da007caef0d3204dc2d1816f020e30c402d84a3097e1ee43e987990fce16fc0078225084900b60028033005a00147738a4900560b8c16e82cd02923ca40a78e0f02c23e62019c00514922bbc01981291862044c9844033800a2afc016c01300434bb46e94017a08205dc822400193ca00143ac802106a203e466d8c9f24d201dc03c8fcb257e214c00386a10032005c06080bf043205ac170867f1e4a595c0008e7b1d0600b44e34001805630c46af8da1022e0002014c00923e6539426c4009800a1b5405e80050dae1b5400486570d7619c4af3910500510026002800900ba15bc0e386d50d761a8c34f86c3000e1b5cb44804101f2125c24e936521c6137c65691f3006632ac0328031063e02d2019c0050daa1aec351800709be47cc34f86d72d1201742b781c710f200c42338f8902a6366403982870b7200cc3a491931551002600280070daa1aec33986710d861b5c00484d501f20b840d193650053001436a86bb0d3e001c36b864d090e2252009cdd70be60c7a004c4d7224a136c96480090026001439380d10036383436b800700d60b648f98187038e59e432380650062366423383f102a601cc2dc85d31571006e02e80048013135c0048013800a1b54361400980120b6426d4009800a135c36a86d709b6001c35d869f0012006c2064009a4d2027a002c013000e00140048f45015e38ec26680f9082100260028009002602bc06c80070632287401d400980260014057803e800b001401b8005008a00a2002c04500120014342803d002647e4004804706d20fec0714037806e0022014c0050d0a04bc08e87650fae004c003802900de0334075402980920014342812f023a1d943eb8013000e01340a3400981ba011c0098007009e047400481030d2a04dcb274009809e047400480050c3e031409f80b080130024002816f008e01fc0278005001216dc0b786850026001c08e813f0052017a004c04f004204fc08e8049008e001400980070012187c08180ef23a6043a004c047000a1a143ab80390fa603149318008809f004c023800723f215040714049808e03ec00980070016158c02487f9012e03743e640498176004a023c013000e00742bc8587008e084c0108088808f004c109800723f204a440880f905b900a604b8028807f096400380f8806f004c6c88d13006d00f600980bb023a029201dc013000e150497740398026001c0818ae5021d00de00980af042636441ae906705a60422009c03900ae0074009803722fa0014083803b014a016428f803f112603eca8887d68073004c01b917d0076047409f87650f0600e493c80848073004c01b917d003a04fc01d811d0eca1e0c01c927900b100e63b087c7144100de91b8ec9006e00e401040378c52011a009c03d026200ec083801300a2028a009c107007a00ec00980370d0e039a009c013007a0024083803b29c61a1c8be8049015200840278eb4809301b41a08075027500f600981310076028402c8687007a001408387610f8a01249998157001208fc04040498d0e04c43b0922d074a008403080b2807b00f402c80a1002604c4313803b03de00242d28049047e023c041811d023201a4451805b0daa1a3a041c01302620024024808f014208fc01e81ef0c4e00ec2b8810700d300249cf80b1081e5412024c5a5014200f40f780590026189c01d823f04ce1d7c3ad87e50f8a3a9c30a96910702016c207863109321f0c4334013802604bc024803b00d2028c02c815b056601344229091259a3252034c013007601a407d80a1010a) (ReplayFast.packedGroup 6 0x19c402a84d6804700dc011401f806a001402080290c4e18a400f89bd157201c461780072326019a00fc0290dae010401a80050d0a00cc022806700a600dc03f867109b204a400f8039067a24a2029c053000a374a029c00500ce041c31486170d2e00144e79430806718a401940298c62001401a8041005100ce01983510002001c6e9810700ea014c02c8099161501d63428a7914a61884073405380b605bc0408e1920be08945848fd68053014c5dd8341005230bc4de8697020e147c07b950e80a700a4083805706a2374c02980450c9a019c24580c3085a2692029c029020e015c01980010db61b64042864f0c9a1414157848b17fe023c53c8053010500a602b8029006e1ea4037404180ae00d431880730a0a00dc083807900ea0d0402083410d0a041c30b832f102901d603c8631006a0d24039803700b2041c1a8800f00ae1a5c04686170c4e18a403d800b00ea014c048407b8d0a15ec03d8d8b242502461db8f9a811b01cc28280570c9a122c760801c80f301cc01b83510a0a003c02b80351bae01e44bc8a772326002c03a800100c6371a03cc631020e015c03c808d02ce18a4020408d820e341203cc0570c2e0106327864d055e122c0474035800a18c402b803516ea2cd40398505006e375c0be8107065e0294891914c806b1a140028631008201cc01b8107006a296418f8a69065e186440a40358c6200140208073006e041c282868500ae01e436f802b1862023459c8619006a024432640358c4e18a40b28b25006902462458599100e1f5c18e87c924ea0072046c33f00f301cc01b81070a0a015c03c864f0c9a0abc245808d011f4d0c2cf408d80ae01cc01b80790c9a122c0838505001e0d443428b390c321f341c9800b13e601d41e7805301da020e0b7905e80f3041c30b86270c522c9403c895d00b22cb401ac035158901e634288148083299c59b8dd3008218a45bd80b915a1010659b80570c9e1934157848b254a1e043c390a50fb6010428280372bfa2d7a020c05700d2018434487b10dc9001601680410c6629a4318808d00f2011431980410106006c02b8b771b022dac4b68b550be6023c32680050c6a144c36c81df00522d82046c01b0106010431985d102f60d440008a6912da018c046408f80362ddc314883515a5023619f8e18810701042e8802d2b290206802938b270a111a02fc0631c31010602f863300362ef453d85a3041217cc1729261058e010202fc05f0c6602040188083008a0cf455640838c66017c0408057066a0d04172835100021b6c0418621004a00cc0038aa300b63dac9148a970ad2189c85e89da810718cc02f808100362aea040c69329960ae410487850ede1fc407f82b90f0242943aa805702e601d4a42801b1885017e197805f06820b9431985d10c62015c04086292d12193c32682af06be1e048528083041217cc01e90048107122c1a080830a0a00dc083914c810701bc0309485155902063188a550d0a0b942e882090be6020430b86271602221c7b589ef161a04a401b849a8103015cb44864f0c9a40140798caa80bf006c3198b2100ae006c31986310c52193c15781211575014e003804500b60162020c693018e0bc2011c00900821364338806e801b343c006400f805a01cc007922b0362071c1ff92bd083201f4965400f801a01cc0298cc30122445c926802d001a01cc95e8cc3038e017c04194a9011a003c10c80190046009c2d882cb2bba05c427884b4801f0034039808d1986024488b92bd0036014c126800f00ea3db40408183035a494c1088af10db20f14047408b8982022c0a782350219023e00686170106041c03b930b07f6024c4a88d2f006223cc6c5808e810300340398053001e01d47b692bd21ae02340e38cc30122445c04091fd21a50206a54809b078a020204dc05f01c217b4726811126ce237c0cd4081801a014caee86d90106017c2f08627026a007404f8081199221e416a80310af20c7c7968e17029e3baa007c00d00e6023404192bd0036014c01992bf08320f3c36c809b0c4e4c2c1db90f3001d026e006807300660f3c95e808d08324afc04181c7003633740c1925300fa0edc210809a813f13ac25a4091801a01cc041800d00e6071c95e8053005a023404f80a10122028c13b95808147003403981c700be4af4016808d00a6027c0508091116e434c00d93d91a42112c3148657031e00745939299052e06bc04985791b9a418c830905d0532385a04ec0310af23732048c00d038e0b2c16982d52aea0244ad5809d25e102461e7809081433484280409fa62e59cc76a409b86a2024c04bc097013605b40bc8e188137384c0b49064812f4164708817720bd024e22f802b11e60592048c3c50065023e40a8a6e801f003c00e408da2e24882044cc3100b6375a043c05900b6037c5ca40418252071a002c0410009021605e80048107102c002408198d6001203fcd0b000901f6a83800480f34b540024077a66a001203ac47b000901ce393800480df4514002406b8a6a0012034c6bb00090196351800480c31a84002405f8d3e001202ec5370009015e374800480a71ae4002405185b20032027c00500ba2d7430c8b60802f005c515404d802e2742024c01713ed011e00b8920808b5424002403f800a54247b6403d805a0d4201dc007006500de00280070a6e))) (q (ReplayFast.packedGroup 6 0x400d80452a0201cc282802080070004001804500ce00540084013803600e2008ca8300b1000e0008005000600c4008803b008a1c84017800a8023000400d8003006200142f9804500ba1c844d640038002006c0168017008a004c00185f302fe0054025400380020044022802d000600f47b681bd1f4a00cc7d940038002001c0098005008a009400c822500064f7c0288f728007000400380450026001495e90d7000600742bc8ef7029e3cea001c1c7000e000c0898051031e00a466a889680330004022800320223fbc00c8f1b029e3df476d8257038d00660168018804b00b400382af046a08a40148113011600667b68f7c802f00040028007008a004c00b8059006e1bcc0054017800a4f5c1a08027108608d41f940138002011401680350a3e0092008c001008a00b4002938b270a35dc02180170049001e000801b00221414039802d002600f40228077002e00649c280071a5d00ee016805900ea009c02a4017805a00c428f8034802700b41a880110a0a01cc016938b002e001e000801b000e00b4008850500e6011401d803124ce004c2f982eb12ca141c02a403b8a26147c01b83410101005e00080110a0a01cc016938b000e36c46f48045002e144c28f8067014a0824040401780221414039802d2716371c593809d0039001e000803d005a0044003803f1b8d004e016897b068225aa008c01b0002004c0358011002d007e34a80208023006c016801f0022003c01e833f1b8d0046000801300d60044010401580360052004c001003601ac00480590076002a017c01b005a26b44b285f3004d0026000806b005e002201dc6f3007300b400f402f803600b400f802f0de626b2017c0a3003600b400f809b0de625944d883410d2e186404940098002006c051806b0012017403086950af601a404885a5005a007c02a86e11b5e1ffc036883b0916103c03c87c9016e00748f78070805701ac012c01b005a00c401a801f0e422984011c697004335fc00e401780b2002c00ac02d003e1c82009c01300de019403983511ba63852009c01b00de019471980150026385200ac06f00ca0d42000c01700b200b400d801500420004018897912f6008c4ae4001807a000402c801500421b6c00d802b00fa020c0438e1100c629dc53c802520bd00ae02c815f002a008400d8049139629e405083570d2600149064021803600040168dd3063e004c015808900c6388c04180571abe026408b8da6802b006c000802d001e005418f8dd7005605bc0318dce802b00b404a801b00b2008400a805b010e25e4313808500910056010802d012a006c01e8001002a01f40418e1120be018c0b78978802b0084051801b009225e44be90a90029008601c801b00b200b40508a5910c6007200bc03d0002008400780170036020c0178097191211e4987803b011e3e6a01dc03d000200b4223916f1a5d00be000802d063e00ac04480631b91005e010800f005a006c3138095014600e40428017005e0c7c01580891abe018c398402f8072028c01e8001065e3e946e381772299005e01e802d011a005c026816f1f49008601e8001005a00840178dd30db6006c3138085008e0124533801f0075011e00d802d003e011a024c03d0002018c0e38dc6808f00b44b5803b8d2e443a017c02f005a00ec18f8693000a5584421832f102500ee0b9801b007a000401680270076375c02f8968807705cc313802d00b600ec015806302be028c39880571abd00ee2d18173004e0014349803d000200b436d86e3010a20ec41e84910fc61fc40a893c90b7d00be01e8001005a023436d801b0c4e02140248017009a008e0028022804300b401780470036013c010803b011e01fc2d180250d3600149aa92112ac1013e0b9802d011a1a4c00286e3004e20ec025807b009e1f8c0629322808f00bc000802d0036020c023831f002600ac04480631c45011e00d8083007a011c0b9805300b6417a029c173004e020c01e8001005a25a45a8806301be3842023c01b010600f4000802d00621a4c002815f2ac2210404b80a30fb6347a017c02d1ba600bc0238a67152a006c343801f0d2e0cbc2b380db157100be0168dd3007a000401780750036018c0298083013e3842017c02d1ba600f400086870036020c0178e1100c626f44b58999003e1a5c30f856701270cbc41b402f81be024a003c007005d005e00380168113001c0444087800e021a027c007009d012600380488043001c010404d800e013202bc0570289029600389608147001c08340a1800e37d204fc00717a9026e00390aa8133001c8d04093800e348a048c00727b5023e0038e48811b001c618408580ae42f2041c007076d02060038b5880b3001c02c407f800e2a3a03dc007169901e6003894e80eb001c4d24071800e2642034c007134d0186003899e80bb001c4d14055800e258a029c007185d012e0038b5c808f001c550403b800e297a01cc0070a0a2f44030806e804f0014104834127ae2f2441e86671f0100660038879043a006401383bf009500de00380590a1a002a01ac00700b2297c19e8a9a805313040288878804717cc2d187f48013011c003c02d0046001c2c3803b00ba0d440048029000e00ce2bd8aee805300ec1a88029005600ec1a8800700ba00a457785131f5900a602e80099f3e002402b80691f4a) (q (ReplayFast.packedGroup 3 0x14000857b0d81000600080030d260014022910f0015000e0018001008a001c00a8067080601ca004c001000e141428f850700e60114033800b005e00c2003c001003600b4003804100e61414022801100460202003c0010022001c0228066800f01640028693221d000e0008003005a01cc282804500260024003801f01010026000801d005a005c34280a3008a005400380c916d5001e0008009003a000c0098019008a003c003834127ae210c3c4836106c60abc11a822f004a0d6c0068f72803b00040228059002a002a00cc00100e614140154009800601cc2828008802f005c0014009801200c200bc02d0026) (ReplayFast.packedGroup 0 0x5180090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39462 : (runProg 6 (evenMask 217) (s39462,get4 s39462 0) p39462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h29 h48 h63 h64 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39462 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,Z7601,(R u1 Z4 1)⟩,⟨(R u90 Z910 90),(R Z4981 u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u99 Z1851 99),Z5715,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2686,Z6836,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4121 u84 84),(R Z7835 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5128 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z6008,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6942 u16 16),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4635 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R Z5264 u117 117),Z1375,Z1375⟩,⟨Z2234,(R (R Z6309 u16 16) u28 28),Z2234,Z2234⟩,⟨Z3352,(R Z7191 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R Z678 u16 16),(R Z4838 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1712,(R Z5588 u96 96),Z1712,Z1712⟩,⟨(R u63 Z2413 63),Z6692,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3614,(R Z7428 u16 16),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,Z7654,(R u65 Z30 65)⟩,⟨(R Z969 u67 67),Z5006,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1920 u117 117),Z5755,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2790 62),Z6860,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨(R u71 Z1167 71),(R Z5152 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u121 Z3047 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z473,(R Z4741 u76 76),Z473,Z473⟩,⟨(R u29 Z1459 29),(R Z5299 u117 117),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨Z2256,(R Z6396 u116 116),Z2256,Z2256⟩,⟨Z3413,Z7244,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4860 u76 76) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1746,(R Z5611 u96 96),Z1746,Z1746⟩,⟨Z2507,Z6737,Z2507,Z2507⟩,⟨Z3670,(R Z7457 u16 16),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7736 u28 28),(R u65 Z63 65)⟩,⟨(R u29 Z1038 29),(R Z5052 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1949,Z5802,Z1949,Z1949⟩,⟨(R u120 Z2908 120),Z6888,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4439 u96 96) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5185 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2159,Z6160,Z2159,Z2159⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7071 u16 16),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z535,(R (R Z4763 u76 76) u84 84),Z535,Z535⟩,⟨(R u63 Z1560 63),Z5445,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6476,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3456,(R Z7295 u16 16),Z3456,Z3456⟩⟩,⟨⟨Z754,(R (R Z4894 u76 76) u117 117),Z754,Z754⟩,⟨Z1764,(R (R Z5643 u96 96) u117 117),Z1764,Z1764⟩,⟨Z2585,(R Z6780 u16 16),Z2585,Z2585⟩,⟨Z3719,Z7503,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,(R Z4044 u76 76),Z7784,Z159⟩,⟨Z1089,(R Z5093 u84 84),Z1089,Z1089⟩,⟨Z1973,Z5890,Z1973,Z1973⟩,⟨(R u57 Z2940 57),Z6911,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4532,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5241 u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7126 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,(R Z4802 u76 76),Z606,Z606⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5469 u117 117),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6572,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3531,Z7372,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),(R Z4924 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R Z5676 u117 117),Z1830,Z1830⟩,⟨(R u99 Z2651 99),(R Z6804 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3775,(R Z7566 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,Z7619,(R u1 Z12 1)⟩,⟨Z926,(R (R Z4987 u96 96) u117 117),Z926,Z926⟩,⟨Z1859,Z5723,Z1859,Z1859⟩,⟨Z2722,(R Z6840 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4132 u84 84),(R Z7846 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5133 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R Z6024 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z427 65),(R Z4680 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,Z5271,Z1384,Z1384⟩,⟨Z2244,(R Z6328 u16 16),Z2244,Z2244⟩,⟨Z3359,(R Z7198 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4843 u76 76),Z683,Z683⟩,⟨Z1726,(R Z5593 u96 96),Z1726,Z1726⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6712 u116 116),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3619,(R Z7440 u16 16),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3873,Z7678,(R (R u65 Z34 65) u67 67)⟩,⟨Z976,(R Z5013 u109 109),Z976,Z976⟩,⟨Z1925,(R Z5763 u109 109),Z1925,Z1925⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6872 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z296,(R Z4240 u117 117),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5159 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),Z6088,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3060 121),Z7023,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4746 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R u29 Z1470 29) u61 61),(R Z5308 u117 117),(R (R u29 Z1470 29) u61 61),(R (R u29 Z1470 29) u61 61)⟩,⟨(R u48 Z2260 48),(R Z6412 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3427,(R (R Z7255 u28 28) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R Z4866 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R (R Z5617 u96 96) u109 109),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z6749 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3679,(R Z7465 u16 16),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3984 u76 76),(R Z7744 u28 28),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R Z5062 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨(R u120 Z2920 120),Z6892,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4455 u96 96) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5211,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2164,Z6180,Z2164,Z2164⟩,⟨(R u62 Z3193 62),(R Z7078 u16 16),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4771 u76 76) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5450 u117 117),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2310,Z6492,Z2310,Z2310⟩,⟨Z3500,(R Z7301 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z4906 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u99 Z1797 99),Z5657,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6785 u16 16),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3735,Z7513,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z164,(R Z4071 u96 96),(R Z7792 u116 116),Z164⟩,⟨Z1102,(R (R Z5098 u84 84) u117 117),Z1102,Z1102⟩,⟨Z1977,Z5956,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6922 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4556,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1355,Z5247,Z1355,Z1355⟩,⟨(R Z2213 u35 35),Z6260,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7141,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z626,(R Z4807 u76 76),Z626,Z626⟩,⟨(R u1 Z1666 1),Z5476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2367 62),Z6592,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3550,(R Z7398 u16 16),Z3550,Z3550⟩⟩,⟨⟨Z859,(R Z4929 u109 109),Z859,Z859⟩,⟨Z1834,(R (R Z5683 u109 109) u117 117),Z1834,Z1834⟩,⟨(R u99 Z2658 99),Z6809,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3782,Z7579,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z7632 u116 116),(R u1 Z17 1)⟩,⟨Z942,Z4993,Z942,Z942⟩,⟨Z1876,(R Z5730 u109 109),Z1876,Z1876⟩,⟨(R Z2740 u61 61),Z6848,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z262,(R (R Z4160 u84 84) u109 109),Z262,Z262⟩,⟨(R u7 Z1145 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2045 48),Z6036,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u57 Z3022 57),Z6978,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,Z4704,Z436,Z436⟩,⟨Z1391,(R Z5277 u109 109),Z1391,Z1391⟩,⟨(R u48 Z2248 48),(R Z6340 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3376,Z7204,Z3376,Z3376⟩⟩,⟨⟨Z693,(R Z4849 u76 76),Z693,Z693⟩,⟨Z1735,(R Z5599 u96 96),Z1735,Z1735⟩,⟨(R (R Z2453 u109 109) u127 127),Z6719,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3637,(R (R Z7447 u16 16) u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R Z7688 u28 28),(R u1 Z38 1)⟩,⟨Z983,(R Z5021 u109 109),Z983,Z983⟩,⟨Z1930,(R Z5775 u117 117),Z1930,Z1930⟩,⟨Z2825,Z6878,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z306 7),Z4324,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1187,(R (R Z5166 u84 84) u109 109),Z1187,Z1187⟩,⟨(R u121 Z2123 121),Z6104,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7032 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4753 u76 76) u84 84),Z499,Z499⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5434 u96 96),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2270,Z6436,Z2270,Z2270⟩,⟨Z3439,Z7267,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4872 u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1756,(R Z5623 u96 96),Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6755,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,(R Z7485 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u76 76),(R (R Z7761 u28 28) u116 116),(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5067 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1961,(R Z5826 u109 109),Z1961,Z1961⟩,⟨(R u120 (R Z2927 u116 116) 120),Z6897,(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4480,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1277 121),Z5217,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2175,Z6200,Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z7096,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z550,(R Z4775 u76 76),Z550,Z550⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5458,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2319 u61 61),Z6517,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3506,(R Z7322 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z814 1),(R Z4911 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1808 99),Z5663,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2613,(R Z6792 u16 16),Z2613,Z2613⟩,⟨Z3741,(R Z7522 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4084,(R Z7806 u116 116),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1112,(R (R Z5117 u84 84) u96 96),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R Z5972 u16 16),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),Z6931,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4571,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),Z5253,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2223 99),Z6284,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3322,Z7148,Z3322,Z3322⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4827 u76 76) u96 96),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R (R Z5484 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z6656,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3577,(R Z7408 u16 16),Z3577,Z3577⟩⟩,⟨⟨(R Z888 u26 26),Z4935,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1838,Z5696,Z1838,Z1838⟩,⟨Z2669,(R Z6816 u116 116),Z2669,Z2669⟩,⟨Z3787,(R Z7588 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R Z7643 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4998 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1894,(R Z5743 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2777 62),(R Z6854 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,(R Z4181 u84 84),Z270,Z270⟩,⟨(R u71 Z1158 71),(R Z5146 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2068 120),Z6048,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3032 57),(R Z6990 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4736 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5287 u109 109),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2252,Z6356,Z2252,Z2252⟩,⟨Z3384,Z7223,Z3384,Z3384⟩⟩,⟨⟨(R Z702 u94 94),(R Z4854 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1740,(R (R Z5604 u96 96) u117 117),Z1740,Z1740⟩,⟨(R (R u48 Z2475 48) u64 64),Z6726,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3656,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7728 u116 116),(R u1 Z42 1)⟩,⟨Z1023,(R Z5034 u109 109),Z1023,Z1023⟩,⟨Z1943,(R Z5790 u109 109),Z1943,Z1943⟩,⟨(R u120 Z2857 120),Z6884,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4348,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z5178 u84 84),Z1203,Z1203⟩,⟨Z2141,Z6124,Z2141,Z2141⟩,⟨Z3116,Z7044,Z3116,Z3116⟩⟩,⟨⟨Z517,(R (R Z4758 u76 76) u84 84),Z517,Z517⟩,⟨(R u62 Z1520 62),(R (R Z5439 u96 96) u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2289 u112 112),Z6452,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3449,(R Z7288 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,(R (R Z5630 u96 96) u109 109),Z1760,Z1760⟩,⟨Z2576,Z6771,Z2576,Z2576⟩,⟨Z3712,Z7497,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4028 u76 76),Z7771,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5089 u84 84) u96 96),Z1082,Z1082⟩,⟨Z1968,(R Z5853 u117 117),Z1968,Z1968⟩,⟨(R u57 Z2933 57),Z6903,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4513,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1328 90),(R Z5236 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2185 u122 122),(R Z6228 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7103,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4780 u76 76) u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5464,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6536 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3525,Z7342,Z3525,Z3525⟩⟩,⟨⟨(R u65 Z843 65),(R Z4916 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5670,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2634 u35 35),(R Z6796 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3760,Z7553,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4100,Z7811,(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5122 u84 84) u96 96),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5988,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2960 121),(R (R Z6936 u16 16) u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4603,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,Z5259,Z1370,Z1370⟩,⟨Z2228,(R Z6300 u16 16),Z2228,Z2228⟩,⟨Z3337,(R Z7173 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R Z674 u16 16),(R (R Z4832 u76 76) u96 96),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5497,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6672,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3594,(R Z7414 u16 16),Z3594,Z3594⟩⟩,⟨⟨(R u90 Z899 90),(R Z4958 u109 109),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u99 Z1845 99),(R Z5709 u109 109),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2676,Z6828,Z2676,Z2676⟩,⟨Z3799,(R Z7593 u28 28),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7602,(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z4982 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u99 Z1853 99),(R Z5717 u109 109),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2689 u56 56),(R Z6837 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4123 u84 84),Z7837,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5129 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6012,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6950,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4636 u109 109) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z5266,Z1376,Z1376⟩,⟨Z2238,(R (R Z6312 u16 16) u28 28),Z2238,Z2238⟩,⟨Z3353,(R (R Z7192 u16 16) u28 28),Z3353,Z3353⟩⟩,⟨⟨Z679,(R Z4839 u76 76),Z679,Z679⟩,⟨Z1718,(R Z5589 u96 96),Z1718,Z1718⟩,⟨(R u63 Z2415 63),(R Z6696 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3615,(R Z7430 u16 16),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,Z7656,(R u65 Z31 65)⟩,⟨Z971,Z5007,Z971,Z971⟩,⟨(R (R Z1921 u109 109) u117 117),Z5756,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2792 62),(R Z6861 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z293,Z4216,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),Z6068,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),Z7003,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4742 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u29 Z1461 29),Z5301,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2257,Z6400,Z2257,Z2257⟩,⟨Z3422,(R Z7246 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z719 7),(R Z4862 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1749,(R Z5612 u96 96),Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z6738 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,(R Z7458 u16 16),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R Z7737 u28 28),(R u65 Z64 65)⟩,⟨(R u29 Z1041 29),(R Z5058 u84 84),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1950,(R Z5803 u117 117),Z1950,Z1950⟩,⟨(R u120 Z2912 120),Z6889,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4447 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5188 u84 84) u117 117),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2161,Z6168,Z2161,Z2161⟩,⟨(R (R Z3123 u116 116) u122 122),(R (R Z7072 u16 16) u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z538,(R (R (R Z4764 u76 76) u84 84) u117 117),Z538,Z538⟩,⟨(R u63 Z1562 63),(R Z5446 u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6480,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3458,(R (R Z7297 u16 16) u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4896 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u99 Z1793 99),(R Z5645 u96 96),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2586,(R Z6782 u16 16),Z2586,Z2586⟩,⟨Z3722,Z7508,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z161,(R Z4052 u84 84),Z7788,Z161⟩,⟨Z1098,(R (R Z5094 u84 84) u109 109),Z1098,Z1098⟩,⟨Z1974,(R Z5894 u16 16),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z6912,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4535,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5242 u96 96),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2196,Z6248,Z2196,Z2196⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7128 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u29 Z609 29),(R Z4803 u76 76),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5471,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6580,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3534,(R Z7375 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z5678,Z1831,Z1831⟩,⟨Z2652,Z6805,Z2652,Z2652⟩,⟨Z3776,(R Z7568 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R Z7625 u116 116),(R u1 Z13 1)⟩,⟨Z938,(R Z4989 u96 96),Z938,Z938⟩,⟨Z1862,(R Z5726 u109 109),Z1862,Z1862⟩,⟨Z2729,(R Z6843 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4140 u84 84) u96 96),(R Z7848 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5134 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6028,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6969 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5272,Z1388,Z1388⟩,⟨Z2245,(R Z6332 u16 16),Z2245,Z2245⟩,⟨Z3372,(R (R Z7200 u16 16) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z687,(R Z4844 u76 76),Z687,Z687⟩,⟨Z1729,(R (R Z5594 u96 96) u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z6713,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3620,(R (R Z7442 u16 16) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3874,(R Z7680 u116 116),Z35⟩,⟨Z977,Z5015,Z977,Z977⟩,⟨Z1926,(R (R Z5764 u109 109) u117 117),Z1926,Z1926⟩,⟨(R u126 Z2815 126),Z6874,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z297,Z4248,Z297,Z297⟩,⟨(R u71 Z1175 71),(R Z5160 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),Z6092,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4747 u76 76) u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R u29 Z1471 29) u61 61),(R Z5431 u96 96),(R (R u29 Z1471 29) u61 61),(R (R u29 Z1471 29) u61 61)⟩,⟨(R u48 Z2261 48),Z6416,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3428,Z7261,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4868 u76 76) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1753,(R Z5619 u96 96),Z1753,Z1753⟩,⟨(R u121 Z2541 121),Z6751,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R (R Z7481 u16 16) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3992 u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z5063 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1956,(R Z5812 u117 117),Z1956,Z1956⟩,⟨(R u120 Z2924 120),Z6893,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4456 u96 96) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5212,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2166,Z6184,Z2166,Z2166⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7080 u16 16) u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4772 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5452,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨Z2313,Z6500,Z2313,Z2313⟩,⟨Z3501,(R Z7303 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z4908 u84 84) u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u99 Z1799 99),Z5658,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6789 u16 16),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3737,Z7518,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z165,(R Z4072 u96 96),(R Z7794 u116 116),Z165⟩,⟨Z1103,(R Z5100 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5960,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6923,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4559 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,Z5248,Z1358,Z1358⟩,⟨(R u99 Z2217 99),Z6272,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3318,Z7142,Z3318,Z3318⟩⟩,⟨⟨(R Z646 u93 93),(R Z4808 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1677 1),(R Z5477 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2368 62),(R Z6596 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,(R Z7400 u16 16),Z3572,Z3572⟩⟩,⟨⟨Z864,Z4931,Z864,Z864⟩,⟨Z1835,(R Z5685 u109 109),Z1835,Z1835⟩,⟨(R u99 Z2659 99),Z6813,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3783,Z7584,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z7634,(R u1 Z18 1)⟩,⟨Z943,(R Z4994 u109 109),Z943,Z943⟩,⟨Z1879,Z5738,Z1879,Z1879⟩,⟨(R Z2741 u61 61),Z6851,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z267,(R Z4171 u84 84),Z267,Z267⟩,⟨(R u7 Z1146 7),(R Z5142 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),Z6040,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6980 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z440,(R Z4716 u117 117),Z440,Z440⟩,⟨Z1392,Z5280,Z1392,Z1392⟩,⟨(R u48 Z2249 48),(R (R Z6344 u16 16) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨Z696,(R Z4850 u76 76),Z696,Z696⟩,⟨Z1736,(R (R Z5600 u96 96) u109 109),Z1736,Z1736⟩,⟨(R u48 Z2455 48),Z6720,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3641,(R (R Z7448 u16 16) u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R Z7693 u28 28),(R u1 Z39 1)⟩,⟨Z986,Z5024,Z986,Z986⟩,⟨Z1931,Z5777,Z1931,Z1931⟩,⟨(R u63 Z2836 63),(R Z6879 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4328,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1193,(R (R Z5167 u84 84) u109 109),Z1193,Z1193⟩,⟨(R u121 Z2125 121),Z6108,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7034 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z503,(R (R (R Z4755 u76 76) u84 84) u96 96),Z503,Z503⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5435 u96 96) u109 109),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2271,Z6440,Z2271,Z2271⟩,⟨Z3443,Z7268,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z740 71),(R Z4874 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R (R Z5626 u96 96) u109 109),Z1757,Z1757⟩,⟨(R Z2556 u117 117),Z6759,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3707,(R (R Z7486 u16 16) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z87,(R Z4008 u76 76),(R (R Z7764 u28 28) u116 116),Z87⟩,⟨Z1076,(R Z5068 u84 84),Z1076,Z1076⟩,⟨Z1963,(R (R Z5828 u109 109) u117 117),Z1963,Z1963⟩,⟨(R u120 Z2928 120),Z6898,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z334,(R Z4484 u109 109),Z334,Z334⟩,⟨(R u90 Z1316 90),(R Z5218 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2177,Z6212,Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R Z7097 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z555,(R (R Z4776 u76 76) u109 109),Z555,Z555⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5459,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2320 u61 61),Z6524,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3512,(R Z7333 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z817 1),(R Z4912 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5666,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2620,Z6793,Z2620,Z2620⟩,⟨Z3756,(R (R Z7529 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4088,Z7808,(R (R Z189 u67 67) u76 76)⟩,⟨Z1114,(R (R Z5118 u84 84) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5976,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z6932 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4576 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R Z5254 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u99 Z2224 99),(R Z6288 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4828 u76 76) u96 96),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1694 65),(R Z5486 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2396 u109 109) u112 112),Z6660,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3579,(R (R Z7409 u16 16) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z890 u26 26),(R Z4953 u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1840 u35 35),(R Z5698 u117 117),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2670,Z6817,Z2670,Z2670⟩,⟨Z3789,(R Z7589 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R Z7646 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5000,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1895,Z5745,Z1895,Z1895⟩,⟨(R u62 Z2780 62),Z6857,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z288,(R Z4184 u84 84),Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z5148 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2072 120),Z6052,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3033 57),(R Z6992 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z462,(R (R Z4738 u76 76) u96 96),Z462,Z462⟩,⟨(R u29 Z1449 29),(R (R Z5288 u109 109) u117 117),(R u29 Z1449 29),(R u29 Z1449 29)⟩,⟨(R u48 Z2253 48),Z6368,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3385,(R Z7225 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4855 u76 76) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,(R Z5606 u96 96),Z1741,Z1741⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z6729 u116 116),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,⟨Z3658,(R Z7453 u16 16),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7732 u116 116),(R u1 Z44 1)⟩,⟨Z1027,(R Z5043 u117 117),Z1027,Z1027⟩,⟨Z1945,(R Z5791 u109 109),Z1945,Z1945⟩,⟨(R u120 Z2858 120),Z6885,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4356 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R Z5179 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7068 u16 16),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z518,(R (R Z4759 u76 76) u84 84),Z518,Z518⟩,⟨Z1553,(R Z5441 u96 96),Z1553,Z1553⟩,⟨(R (R Z2290 u76 76) u112 112),Z6457,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3451,(R Z7290 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4881 u76 76) u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,(R Z5638 u96 96),Z1761,Z1761⟩,⟨Z2581,Z6774,Z2581,Z2581⟩,⟨Z3713,Z7498,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z141,(R Z4031 u76 76),Z7772,Z141⟩,⟨Z1083,(R Z5090 u84 84),Z1083,Z1083⟩,⟨Z1969,Z5855,Z1969,Z1969⟩,⟨(R u57 Z2935 57),Z6905,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4516,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5237 u96 96),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z6232,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z3228 63),(R Z7105 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4782 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1608,(R Z5465 u109 109),Z1608,Z1608⟩,⟨(R u62 Z2354 62),(R Z6560 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3527,(R Z7356 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4917 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5672 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2635,Z6797,Z2635,Z2635⟩,⟨Z3762,(R Z7559 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4103,(R Z7813 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R (R Z5123 u84 84) u96 96) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5992 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z6937 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4604,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5260 u109 109),Z1372,Z1372⟩,⟨(R u99 Z2230 99),(R Z6304 u16 16),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3339,Z7176,Z3339,Z3339⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4833 u76 76) u96 96),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5499 u117 117),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6680,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3595,(R Z7419 u16 16),Z3595,Z3595⟩⟩,⟨⟨(R u90 Z907 90),Z4960,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 Z1846 99),Z5711,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2680,(R Z6829 u28 28),Z2680,Z2680⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R Z7603 u116 116),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4983 u96 96) u109 109),Z917,Z917⟩,⟨Z1855,Z5720,Z1855,Z1855⟩,⟨(R Z2691 u56 56),Z6838,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4124 u84 84),(R Z7838 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5130 u84 84) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6016,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6955,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4644 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,Z5268,Z1377,Z1377⟩,⟨Z2242,(R Z6313 u16 16),Z2242,Z2242⟩,⟨Z3355,(R Z7193 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z680,(R Z4840 u76 76),Z680,Z680⟩,⟨Z1723,(R (R Z5590 u96 96) u109 109),Z1723,Z1723⟩,⟨(R u63 Z2417 63),(R Z6704 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3616,(R (R Z7434 u16 16) u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7663,(R u65 Z32 65)⟩,⟨Z973,(R Z5008 u117 117),Z973,Z973⟩,⟨(R (R Z1923 u109 109) u117 117),Z5759,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6869,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z294,(R Z4224 u109 109),Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5155 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3058 121),(R Z7007 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4743 u76 76) u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u29 Z1464 29),(R Z5303 u117 117),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2258,Z6404,Z2258,Z2258⟩,⟨Z3424,(R Z7248 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z720 7),(R Z4863 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1750,(R (R Z5613 u96 96) u117 117),Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6739,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3674,(R (R Z7459 u16 16) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u76 76),(R (R Z7739 u28 28) u116 116),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5060 u84 84) u96 96),Z1046,Z1046⟩,⟨Z1951,Z5805,Z1951,Z1951⟩,⟨(R u120 Z2913 120),Z6890,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4448 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5209 u96 96),Z1235,Z1235⟩,⟨Z2162,Z6172,Z2162,Z2162⟩,⟨(R u62 Z3191 62),(R Z7073 u16 16),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4766 u76 76) u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u63 Z1563 63),Z5448,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2302,Z6484,Z2302,Z2302⟩,⟨Z3489,(R Z7298 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4899 u76 76) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u99 Z1794 99),(R (R Z5648 u96 96) u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2596,(R (R Z6783 u16 16) u28 28),Z2596,Z2596⟩,⟨Z3729,(R Z7510 u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z162,Z4056,(R Z7789 u116 116),Z162⟩,⟨Z1100,(R Z5096 u84 84),Z1100,Z1100⟩,⟨Z1975,Z5918,Z1975,Z1975⟩,⟨(R u57 Z2945 57),(R Z6917 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4540 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R Z5243 u96 96) u117 117),Z1341,Z1341⟩,⟨(R Z2210 u35 35),Z6252,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7133 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u29 Z615 29),(R Z4804 u76 76),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5473 u109 109),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6584,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3545,(R Z7390 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R Z5681 u109 109),Z1832,Z1832⟩,⟨(R u99 Z2655 99),Z6807,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3778,Z7572,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,Z7627,(R u1 Z15 1)⟩,⟨Z940,Z4991,Z940,Z940⟩,⟨(R Z1870 u116 116),(R Z5727 u109 109),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2731,(R Z6844 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4144 u84 84),(R Z7849 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5136 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2032 48),Z6029,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4695 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5273 u117 117),Z1389,Z1389⟩,⟨Z2246,(R Z6333 u16 16),Z2246,Z2246⟩,⟨Z3373,(R Z7201 u16 16),Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R Z4845 u76 76) u117 117),Z689,Z689⟩,⟨Z1731,(R Z5596 u96 96),Z1731,Z1731⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6716 u16 16),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3633,(R (R Z7444 u16 16) u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R Z7683 u116 116),(R u1 Z36 1)⟩,⟨Z980,(R Z5017 u117 117),Z980,Z980⟩,⟨Z1927,(R Z5766 u109 109),Z1927,Z1927⟩,⟨(R u126 Z2816 126),Z6875,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z298,(R Z4319 u96 96),Z298,Z298⟩,⟨Z1177,(R (R Z5161 u84 84) u117 117),Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z6096 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),(R Z7029 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4749 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u29 Z1472 29) u61 61),(R Z5432 u96 96),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2262,Z6428,Z2262,Z2262⟩,⟨Z3434,Z7262,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z733 71),(R Z4870 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1754,(R Z5620 u96 96),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R Z7483 u16 16),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3999 u76 76) u96 96),(R Z7755 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5064 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1957,(R Z5823 u109 109),Z1957,Z1957⟩,⟨(R u120 (R Z2925 u116 116) 120),Z6895,(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4463 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5214 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2169,Z6188,Z2169,Z2169⟩,⟨(R u126 Z3195 126),Z7083,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z545 u67 67),(R Z4773 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u63 Z1571 63),Z5454,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2316 u61 61),Z6512,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3503,(R Z7304 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4909 u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u99 Z1802 99),(R Z5659 u117 117),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2611 u122 122),(R Z6790 u16 16),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3738,(R Z7520 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z166,Z4076,Z7803,Z166⟩,⟨Z1105,(R (R Z5115 u84 84) u96 96),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z5964,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4560 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1361,Z5249,Z1361,Z1361⟩,⟨Z2219,Z6276,Z2219,Z2219⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4809 u76 76) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1678 1),(R Z5482 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2391 126),Z6600,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R (R Z7401 u16 16) u28 28),Z3574,Z3574⟩⟩,⟨⟨Z876,Z4932,Z876,Z876⟩,⟨Z1836,Z5693,Z1836,Z1836⟩,⟨(R Z2661 u116 116),Z6814,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3784,Z7585,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,Z7639,(R u65 Z20 65)⟩,⟨Z958,Z4996,Z958,Z958⟩,⟨Z1885,(R Z5739 u117 117),Z1885,Z1885⟩,⟨(R Z2744 u61 61),Z6852,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z268,(R (R Z4175 u84 84) u117 117),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5143 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2059 120),(R Z6041 u16 16),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6983,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z441,(R (R Z4733 u76 76) u84 84),Z441,Z441⟩,⟨Z1393,Z5283,Z1393,Z1393⟩,⟨Z2250,(R Z6348 u16 16),Z2250,Z2250⟩,⟨Z3380,(R Z7217 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4851 u76 76) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1738,(R Z5602 u96 96),Z1738,Z1738⟩,⟨(R u48 Z2459 48),Z6723,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3653,(R (R Z7449 u16 16) u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R (R Z7695 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z989,(R Z5030 u109 109),Z989,Z989⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u63 Z2839 63),(R Z6881 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4339 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1194,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1194,Z1194⟩,⟨(R Z2131 u109 109),(R Z6112 u16 16),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3104,(R Z7038 u16 16),Z3104,Z3104⟩⟩,⟨⟨Z514,(R (R Z4756 u76 76) u84 84),Z514,Z514⟩,⟨(R u62 Z1515 62),(R Z5437 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2276,(R Z6444 u116 116),Z2276,Z2276⟩,⟨Z3446,Z7278,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4877 u76 76) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R Z5627 u96 96) u109 109),Z1758,Z1758⟩,⟨Z2560,(R Z6762 u116 116),Z2560,Z2560⟩,⟨Z3708,Z7490,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4012 u76 76),(R (R Z7766 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5069 u84 84) u117 117),Z1077,Z1077⟩,⟨Z1965,(R Z5830 u109 109),Z1965,Z1965⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z6899 u116 116),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4492,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1317 90),Z5220,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,Z6216,Z2180,Z2180⟩,⟨(R u126 Z3202 126),Z7098,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z561,(R Z4778 u76 76),Z561,Z561⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5460 u117 117),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2321 u61 61),(R Z6528 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3515,Z7334,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4913 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5667,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2626,Z6794,Z2626,Z2626⟩,⟨Z3758,Z7535,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4091 u109 109),Z7809,(R (R Z190 u67 67) u84 84)⟩,⟨Z1118,(R (R (R Z5119 u84 84) u96 96) u109 109),Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z5980,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),(R Z6933 u16 16),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z386,Z4584,Z386,Z386⟩,⟨(R Z1366 u28 28),Z5256,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2225,Z6292,Z2225,Z2225⟩,⟨Z3326,(R Z7168 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z652,(R (R Z4829 u76 76) u96 96),Z652,Z652⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3589,(R Z7412 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z895 90),Z4954,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1842 u35 35),Z5700,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2674,Z6818,Z2674,Z2674⟩,⟨Z3792,(R Z7591 u28 28),Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R Z7648 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5002,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1897,(R Z5748 u117 117),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6858,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z290,(R Z4203 u96 96),Z290,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5149 u84 84) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2075 120),Z6056,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3034 57),(R Z6995 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4739 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u29 Z1450 29),(R Z5290 u109 109),(R u29 Z1450 29),(R u29 Z1450 29)⟩,⟨(R u48 Z2254 48),Z6380,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3386,Z7227,Z3386,Z3386⟩⟩,⟨⟨(R Z704 u94 94),(R Z4857 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,(R Z5608 u96 96),Z1743,Z1743⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z6733 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,⟨Z3661,(R Z7455 u16 16),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R Z7733 u28 28),(R u1 Z45 1)⟩,⟨Z1030,Z5045,Z1030,Z1030⟩,⟨Z1946,(R (R Z5792 u109 109) u117 117),Z1946,Z1946⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6886 u16 16),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4431 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R Z5181 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2151,Z6136,Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7069 u16 16),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z519,(R (R (R Z4760 u76 76) u84 84) u109 109),Z519,Z519⟩,⟨(R u29 Z1554 29),Z5443,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6460,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3452,(R Z7293 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z749 71),(R Z4889 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1762,(R (R Z5639 u96 96) u117 117),Z1762,Z1762⟩,⟨Z2582,(R Z6777 u116 116),Z2582,Z2582⟩,⟨Z3715,(R Z7499 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4036 u76 76) u117 117),Z7773,Z152⟩,⟨Z1086,(R Z5091 u84 84),Z1086,Z1086⟩,⟨Z1971,(R Z5858 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2936 57),Z6906,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4523 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5238 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),(R Z6236 u16 16),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3229 63),Z7107,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z599,(R (R Z4800 u76 76) u96 96),Z599,Z599⟩,⟨(R (R Z1627 u16 16) u28 28),Z5467,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u62 Z2356 62),(R (R Z6564 u28 28) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3528,(R (R Z7360 u28 28) u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,Z5674,Z1818,Z1818⟩,⟨(R Z2637 u35 35),Z6802,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3763,Z7561,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z194,(R Z4108 u117 117),(R Z7815 u116 116),Z194⟩,⟨(R Z1126 u94 94),(R (R Z5125 u84 84) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z5996,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z6938 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4628 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z5262,Z1373,Z1373⟩,⟨(R u99 Z2232 99),(R Z6305 u16 16),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3341,(R Z7188 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R Z676 u16 16),(R (R (R Z4834 u76 76) u96 96) u117 117),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1703 65),(R Z5504 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6684 u116 116),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3596,(R (R Z7421 u16 16) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u90 Z908 90),(R Z4979 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z1848 99),Z5712,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2681,Z6830,Z2681,Z2681⟩,⟨Z3801,(R (R Z7595 u28 28) u116 116),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7607,(R u1 Z7 1)⟩,⟨Z919,(R Z4985 u96 96),Z919,Z919⟩,⟨Z1857,(R Z5721 u117 117),Z1857,Z1857⟩,⟨(R Z2692 u56 56),(R Z6839 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4131 u84 84),(R Z7844 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5132 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6020,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6957 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4675,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5269 u109 109),Z1381,Z1381⟩,⟨(R u48 Z2243 48),(R Z6316 u16 16),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,(R Z7194 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z682,(R (R Z4841 u76 76) u109 109),Z682,Z682⟩,⟨Z1724,(R Z5592 u96 96),Z1724,Z1724⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6708,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3618,(R Z7435 u16 16),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R Z7676 u116 116),(R u65 Z33 65)⟩,⟨Z974,Z5010,Z974,Z974⟩,⟨Z1924,(R Z5762 u109 109),Z1924,Z1924⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6870,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z295,Z4235,Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5157 u84 84) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6084,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z7012,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R Z4745 u76 76),Z484,Z484⟩,⟨(R (R u29 Z1469 29) u61 61),Z5305,(R (R u29 Z1469 29) u61 61),(R (R u29 Z1469 29) u61 61)⟩,⟨(R u48 Z2259 48),Z6408,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3425,(R Z7253 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4864 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1751,(R Z5615 u96 96),Z1751,Z1751⟩,⟨(R u57 Z2518 57),(R Z6746 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R Z7464 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3980 u76 76) u84 84),(R Z7743 u28 28),(R u65 Z66 65)⟩,⟨Z1050,(R Z5061 u84 84),Z1050,Z1050⟩,⟨Z1952,(R Z5807 u117 117),Z1952,Z1952⟩,⟨(R u120 Z2914 120),(R Z6891 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4451 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5210,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2163,(R Z6176 u16 16),Z2163,Z2163⟩,⟨(R u62 Z3192 62),(R Z7074 u16 16),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4769 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u29 Z1564 29),Z5449,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2304,(R Z6488 u116 116),Z2304,Z2304⟩,⟨Z3498,(R Z7299 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z4904 u84 84),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u99 Z1796 99),(R Z5655 u109 109),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6784 u16 16),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3733,(R Z7512 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z163,Z4064,Z7791,Z163⟩,⟨Z1101,(R Z5097 u84 84),Z1101,Z1101⟩,⟨Z1976,Z5942,Z1976,Z1976⟩,⟨(R u57 Z2946 57),Z6920,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4548,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1352,(R Z5245 u96 96),Z1352,Z1352⟩,⟨Z2212,(R Z6256 u28 28),Z2212,Z2212⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7135 u28 28) u116 116),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4805 u76 76) u109 109),Z621,Z621⟩,⟨Z1659,Z5475,Z1659,Z1659⟩,⟨(R u62 Z2365 62),Z6588,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3547,(R Z7393 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),Z4927,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R Z5682 u109 109),Z1833,Z1833⟩,⟨(R u99 Z2656 99),(R Z6808 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R Z7628 u116 116),(R u1 Z16 1)⟩,⟨Z941,Z4992,Z941,Z941⟩,⟨Z1871,(R (R Z5728 u109 109) u117 117),Z1871,Z1871⟩,⟨Z2735,(R (R Z6846 u28 28) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z247,(R Z4148 u84 84),(R Z7851 u116 116),Z247⟩,⟨(R u7 Z1143 7),(R Z5138 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2041 48),Z6032,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z3021 57),Z6973,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4703,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,Z5275,Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R Z6336 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3375,Z7203,Z3375,Z3375⟩⟩,⟨⟨Z691,(R Z4847 u76 76),Z691,Z691⟩,⟨Z1734,(R Z5598 u96 96),Z1734,Z1734⟩,⟨(R (R Z2452 u112 112) u127 127),Z6717,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3635,(R (R Z7445 u16 16) u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R Z7685 u116 116),(R u1 Z37 1)⟩,⟨Z982,Z5019,Z982,Z982⟩,⟨Z1928,Z5774,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R Z6876 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4320 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R Z5163 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7031,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4751 u76 76) u84 84),Z493,Z493⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5433 u96 96),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2266,Z6432,Z2266,Z2266⟩,⟨Z3437,Z7266,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z736 71),(R Z4871 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1755,(R (R Z5621 u96 96) u117 117),Z1755,Z1755⟩,⟨(R u121 Z2547 121),(R Z6754 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,(R (R Z7484 u16 16) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4000 u76 76) u96 96),(R (R Z7757 u28 28) u116 116),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5065 u84 84) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1960,(R (R Z5824 u109 109) u117 117),Z1960,Z1960⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6896,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4464 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5216,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,Z6192,Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z7084,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z548,(R Z4774 u76 76),Z548,Z548⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5456 u109 109),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2318 u61 61),Z6516,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3505,Z7320,Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z4910 u84 84),Z811,Z811⟩,⟨(R u99 Z1805 99),Z5661,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z6791 u16 16) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3739,Z7521,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z180,Z4080,Z7804,Z180⟩,⟨Z1108,(R (R Z5116 u84 84) u96 96),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5968,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6929,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4568,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1362 u28 28),Z5252,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u99 Z2220 99),Z6280,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3320,Z7147,Z3320,Z3320⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4826 u76 76) u96 96),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5483 u109 109),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2393 126),Z6616,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,(R Z7407 u16 16),Z3575,Z3575⟩⟩,⟨⟨Z877,(R Z4933 u117 117),Z877,Z877⟩,⟨Z1837,(R Z5694 u117 117),Z1837,Z1837⟩,⟨Z2668,Z6815,Z2668,Z2668⟩,⟨Z3786,(R Z7586 u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7641 u116 116),(R u65 Z21 65)⟩,⟨Z961,Z4997,Z961,Z961⟩,⟨Z1893,Z5741,Z1893,Z1893⟩,⟨Z2772,Z6853,Z2772,Z2772⟩⟩,⟨⟨Z269,(R (R Z4176 u84 84) u117 117),Z269,Z269⟩,⟨(R u7 Z1149 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2062 120),(R Z6044 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6988,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z453,(R Z4734 u76 76),Z453,Z453⟩,⟨(R u90 Z1424 90),(R Z5286 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2251,Z6352,Z2251,Z2251⟩,⟨Z3382,Z7218,Z3382,Z3382⟩⟩,⟨⟨(R Z701 u94 94),(R Z4853 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1739,(R Z5603 u96 96),Z1739,Z1739⟩,⟨(R u48 Z2465 48),Z6725,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3654,(R (R Z7450 u16 16) u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R Z7703 u116 116),(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R Z5031 u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1940,(R Z5784 u117 117),Z1940,Z1940⟩,⟨(R Z2848 u56 56),(R Z6883 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4340 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1199,(R (R Z5170 u84 84) u109 109),Z1199,Z1199⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z3107,(R Z7043 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z515,(R (R Z4757 u76 76) u84 84),Z515,Z515⟩,⟨(R u62 Z1516 62),(R Z5438 u96 96),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2282,Z6448,Z2282,Z2282⟩,⟨Z3447,(R Z7285 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4878 u76 76) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1759,(R (R (R Z5628 u96 96) u109 109) u117 117),Z1759,Z1759⟩,⟨Z2573,(R Z6764 u16 16),Z2573,Z2573⟩,⟨Z3710,(R Z7491 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4020 u76 76) u109 109),(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5071 u84 84),Z1079,Z1079⟩,⟨Z1966,(R (R Z5833 u109 109) u117 117),Z1966,Z1966⟩,⟨(R u120 (R Z2930 u116 116) 120),Z6900,(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),Z4495,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1322 90),(R Z5235 u96 96),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2183 u122 122),Z6224,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3207 126),Z7101,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4779 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5462,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2348,Z6532,Z2348,Z2348⟩,⟨Z3519,Z7340,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R Z4915 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5668 u117 117),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2631,Z6795,Z2631,Z2631⟩,⟨Z3759,(R Z7537 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4092 u109 109),(R Z7810 u116 116),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1121,(R (R Z5121 u84 84) u96 96),Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z5984,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),(R Z6934 u16 16),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z387,(R Z4592 u109 109),Z387,Z387⟩,⟨Z1369,Z5258,Z1369,Z1369⟩,⟨(R u99 Z2226 99),(R Z6296 u16 16),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3333,(R Z7170 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R (R Z4830 u76 76) u96 96) u109 109),Z657,Z657⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5495 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u48 Z2402 48),(R Z6668 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3591,(R (R Z7413 u16 16) u28 28),Z3591,Z3591⟩⟩,⟨⟨Z897,Z4956,Z897,Z897⟩,⟨Z1844,(R Z5703 u117 117),Z1844,Z1844⟩,⟨Z2675,Z6824,Z2675,Z2675⟩,⟨Z3795,(R Z7592 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R (R Z7650 u28 28) u116 116),(R u65 Z29 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5004 u109 109),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1919 u109 109),(R Z5753 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2789 62),Z6859,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,Z4208,Z291,Z291⟩,⟨(R u71 Z1165 71),(R Z5151 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u112 112),Z6057,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3046 121),(R Z6997 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4740 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u29 Z1455 29),Z5298,(R u29 Z1455 29),(R u29 Z1455 29)⟩,⟨(R u48 Z2255 48),Z6392,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3388,Z7232,Z3388,Z3388⟩⟩,⟨⟨Z705,(R Z4859 u76 76),Z705,Z705⟩,⟨Z1744,(R (R Z5609 u96 96) u109 109),Z1744,Z1744⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),Z6735,(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,⟨Z3663,(R Z7456 u16 16),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R Z7735 u28 28),(R u65 Z62 65)⟩,⟨(R u29 Z1032 29),Z5049,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1948,(R Z5794 u109 109),Z1948,Z1948⟩,⟨(R u120 Z2907 120),Z6887,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4432 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R (R Z5183 u84 84) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2157,Z6148,Z2157,Z2157⟩,⟨(R Z3120 u122 122),(R Z7070 u16 16),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z531,(R (R Z4762 u76 76) u84 84),Z531,Z531⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5444,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2292 u76 76),Z6472,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3454,(R Z7294 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z751 71),(R Z4892 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z5641 u96 96),Z1763,Z1763⟩,⟨Z2584,(R Z6779 u16 16),Z2584,Z2584⟩,⟨Z3716,Z7500,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z158,(R Z4041 u76 76),(R Z7774 u116 116),Z158⟩,⟨Z1088,(R Z5092 u84 84),Z1088,Z1088⟩,⟨Z1972,(R Z5864 u117 117),Z1972,Z1972⟩,⟨(R u57 Z2937 57),Z6909,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4524 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5239 u96 96) u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2188 u122 122),Z6240,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 Z3231 63),Z7124,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z603,(R Z4801 u76 76),Z603,Z603⟩,⟨(R (R Z1628 u28 28) u64 64),Z5468,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2358 62),(R Z6568 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3530,Z7364,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,Z5675,Z1829,Z1829⟩,⟨(R Z2638 u35 35),Z6803,(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3764,(R Z7562 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4116,Z7833,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5127 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6000,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2963 121),(R Z6940 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4631 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,Z5263,Z1374,Z1374⟩,⟨(R u99 Z2233 99),(R Z6308 u16 16),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3351,(R Z7189 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z677,(R (R Z4836 u76 76) u96 96),Z677,Z677⟩,⟨(R u65 Z1704 65),(R Z5587 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6688,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3613,(R Z7425 u16 16),Z3613,Z3613⟩⟩,⟨⟨Z909,(R Z4980 u96 96),Z909,Z909⟩,⟨(R u99 Z1849 99),(R Z5713 u117 117),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2682,Z6835,Z2682,Z2682⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39462 ok39462)
