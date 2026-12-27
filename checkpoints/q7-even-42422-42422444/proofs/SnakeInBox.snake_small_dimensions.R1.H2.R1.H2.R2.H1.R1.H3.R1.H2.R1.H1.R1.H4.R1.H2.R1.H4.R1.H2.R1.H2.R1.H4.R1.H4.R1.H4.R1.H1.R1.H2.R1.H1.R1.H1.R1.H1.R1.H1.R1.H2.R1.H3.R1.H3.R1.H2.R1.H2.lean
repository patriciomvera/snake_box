import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s27488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12483117114) (lf 155653) (lf 155653)) (node (lf 12282290339) (lf 9150539925943575281722) (lf 12282290339) (lf 12282290339)) (node (lf 182524098199620) (lf 792710504392294412) (lf 182524098199620) (lf 182524098199620)) (lf 1121531563521933528)) (node (node (lf 1155085) (lf 9150422815860589019164) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1117015860944126048) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 52232775720983) (lf 3309867)) (node (node (lf 10182836931262867980292) (lf 8264961094718503436332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134152566636692) (lf 1130500273559961622) (lf 134152566636692) (lf 134152566636692)) (lf 193520556818464) (lf 3506547)) (node (node (lf 6375596059) (lf 8855392017465150701620) (lf 6375596059) (lf 6375596059)) (node (lf 1441185969645944864) (lf 1130522265537675312) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 131957436039342) (lf 7114276871))) (node (node (node (lf 1597579) (lf 123159664394326) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 963882477154910284) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 8560181050895361425440) (lf 6375989323) (lf 6375989323)) (lf 210014103650366)) (node (node (lf 647215) (lf 8855446047466539712540) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1130484879457419272) (lf 16040468655) (lf 16040468655)) (lf 5973401685) (lf 3227975)) (node (node (lf 10256777031044682629126) (lf 954857685714108460) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 450613) (lf 1130514567479771162) (lf 450613) (lf 450613)) (lf 13134604255219359170596) (lf 3539325)) (node (node (lf 123156108132496) (lf 9150593965840568942644) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 1103509465208782916) (lf 1613893) (lf 1613893)) (lf 974947) (lf 94569274638376))) (node (node (node (lf 11074084997) (lf 16107044970) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915941000) (lf 1117009263874228308) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16174932173) (lf 972870983906476074) (lf 16174932173) (lf 16174932173)) (lf 3195149)) (node (node (lf 7600842271574581133446) (lf 837761895707918376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080961229026328744) (lf 1130484879725854732) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 136354006221012) (lf 3391835)) (node (node (lf 85231410240267290920763402) (lf 94565114347564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834534455804051482) (lf 1130494776941264932) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1908841) (lf 1138778)) (node (node (lf 15235080355) (lf 7896125297933001785398) (lf 15235080355) (lf 15235080355)) (node (lf 14430101703) (lf 1130531064717836382) (lf 14430101703) (lf 14430101703)) (lf 2056403) (lf 112161729380396))) (node (node (node (lf 1122313) (lf 810733701544968220) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 1080981565830152278) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 8560181070686570725444) (lf 14430134467) (lf 14430134467)) (lf 3195163)) (node (node (lf 1319057) (lf 92366091092008) (lf 1319057) (lf 1319057)) (node (lf 12282388643) (lf 1130488178797658132) (lf 12282388643) (lf 12282388643)) (lf 14832738461) (lf 3391851)) (node (node (lf 18143888187405) (lf 8264979113515059462196) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094074909) (lf 1130525563401519142) (lf 4094074909) (lf 4094074909)) (lf 61030076801067) (lf 954862086109429812)) (node (node (lf 774711505958748292) (lf 1008906378532306998) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829174317131) (lf 7969741112153366380552) (lf 58829174317131) (lf 58829174317131)) (lf 974935) (lf 12080414772)))) (node (node (node (node (lf 548899) (lf 13690945612) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 1116994970223067194) (lf 2751782949) (lf 2751782949)) (node (lf 14832738507) (lf 8191237155624174780436) (lf 14832738507) (lf 14832738507)) (lf 25502318652)) (node (node (lf 81000833945388945089052676) (lf 954848890023739420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1117024657037197412) (lf 1433647) (lf 1433647)) (lf 119311441748119) (lf 3424565)) (node (node (lf 99516339626117) (lf 7822257251347178405932) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691307031) (lf 1130514567211335702) (lf 3691307031) (lf 3691307031)) (lf 123710025179297) (lf 3424633)) (node (node (lf 10805829787) (lf 963869283015376948) (lf 10805829787) (lf 10805829787)) (node (lf 5570650179) (lf 138001863180350) (lf 5570650179) (lf 5570650179)) (lf 1657386792662138928) (lf 1117015862219309152))) (node (node (node (lf 7158066364012550996100) (lf 15033172058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1117004865827717196) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449862223) (lf 792723698531827748) (lf 7449862223) (lf 7449862223)) (lf 3252619)) (node (node (lf 1302673) (lf 1116978477548732444) (lf 1302673) (lf 1302673)) (node (lf 1071953480082866342) (lf 1130493675550572552) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 8120901719) (lf 3490121)) (node (node (lf 118209782145171) (lf 963864884297777196) (lf 118209782145171) (lf 118209782145171)) (node (lf 991287) (lf 1130534358689366042) (lf 991287) (lf 991287)) (lf 16040927431) (lf 3441023)) (node (node (lf 2885984291) (lf 1080962874132480052) (lf 2885984291) (lf 2885984291)) (node (lf 6778691653) (lf 1130522267014070342) (lf 6778691653) (lf 6778691653)) (lf 679987) (lf 112161460944936))) (node (node (node (lf 13221601413) (lf 756690506016423964) (lf 13221601413) (lf 13221601413)) (node (lf 58827831877675) (lf 1080980466318475348) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429406412) (lf 972874282441359408) (lf 131956429406412) (lf 131956429406412)) (lf 3162383)) (node (node (lf 3288473613) (lf 7896161319033439420456) (lf 3288473613) (lf 3288473613)) (node (lf 1080961228892078224) (lf 1130493675819008012) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 52232909840411) (lf 3318163)) (node (node (lf 102815008792731) (lf 9150666019036560490540) (lf 102815008792731) (lf 102815008792731)) (node (lf 137451504287914) (lf 1130512369127571492) (lf 137451504287914) (lf 137451504287914)) (lf 8121032805) (lf 16644104312)) (node (node (lf 29140078370853) (lf 918834386655871030) (lf 29140078370853) (lf 29140078370853)) (node (lf 4765294601) (lf 7969624018563054534664) (lf 4765294601) (lf 4765294601)) (lf 1728691) (lf 123156845821996))) (node (node (node (lf 756683911430455428) (lf 6863008536317934354460) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 24741897609229) (lf 123152416637018) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308436063486623764) (lf 8560289168072744091736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178785)) (node (node (lf 1812111379) (lf 6715425585324827770924) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 1130500273425743892) (lf 1482805) (lf 1482805)) (lf 6510338135) (lf 3211631)) (node (node (lf 86322065875085) (lf 9150422829054728552500) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 138000118300714) (lf 516155) (lf 516155)) (lf 1630363545429098538) (lf 1116991671687872523)) (node (node (lf 1368103) (lf 1008906379203444790) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 882780298319216648) (lf 58829979639883) (lf 58829979639883)) (lf 16712130775) (lf 102266795671606)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 1080966172667314234) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871693) (lf 891795194289569814) (lf 130305886871693) (lf 130305886871693)) (lf 137455329968348)) (node (node (lf 6346382602072256233604) (lf 9150548916650155622428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 137999716098084) (lf 3154468903) (lf 3154468903)) (lf 118211661586583) (lf 3473723)) (node (node (lf 810733704834072708) (lf 7896125292435443646508) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65425170161703) (lf 1130491477735243802) (lf 65425170161703) (lf 65425170161703)) (lf 15101272225) (lf 3187075)) (node (node (lf 14966579355) (lf 1008905279020679220) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 138003205521470) (lf 14161584323) (lf 14161584323)) (lf 132507192074417) (lf 94568469331996))) (node (node (node (lf 2483101701) (lf 16643981402) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 1117004865827848268) (lf 97318121808009) (lf 97318121808009)) (node (lf 1958095) (lf 7453250308979743342630) (lf 1958095) (lf 1958095)) (lf 3482023)) (node (node (lf 1433739) (lf 6641602578033813061672) (lf 1433739) (lf 1433739)) (node (lf 7583703085) (lf 137997836599304) (lf 7583703085) (lf 7583703085)) (lf 8120967257) (lf 3490125)) (node (node (lf 963870385950048390) (lf 1008900880974168108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991273) (lf 1130500274231050272) (lf 991273) (lf 991273)) (lf 15235342503) (lf 10470121500)) (node (node (lf 3422904355) (lf 7822257256844736544822) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289221) (lf 1130522267282505802) (lf 117111747289221) (lf 117111747289221)) (lf 2007267) (lf 123156577386536))) (node (node (node (lf 73735) (lf 7822194192156302082076) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 9150666041026793046100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429389968) (lf 972886377069330494) (lf 131956429389968) (lf 131956429389968)) (lf 3293455)) (node (node (lf 9731940489) (lf 8855392010868080934952) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 137998105034764) (lf 3959873587) (lf 3959873587)) (lf 1558297154224209946) (lf 3514795)) (node (node (lf 837755303000948874) (lf 819754094268170292) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 499771) (lf 1130534359360454692) (lf 499771) (lf 499771)) (lf 7584161833) (lf 92368305684520)) (node (node (lf 95119098552483) (lf 8265096208204882935862) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159877) (lf 7969714090555602108424) (lf 7047159877) (lf 7047159877)) (lf 958565) (lf 136350985551916))) (node (node (node (lf 106507) (lf 7527109337371195686940) (lf 106507) (lf 106507)) (node (lf 11068316684945203691532) (lf 131948912345178) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 121510599237781) (lf 3162407)) (node (node (lf 10134659219) (lf 810742496966901804) (lf 10134659219) (lf 10134659219)) (node (lf 4094074901) (lf 1130525562193559572) (lf 4094074901) (lf 4094074901)) (lf 123160269340878) (lf 3441009)) (node (node (lf 990878240020267148) (lf 918833287144243252) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516157) (lf 1130522265135022122) (lf 516157) (lf 516157)) (lf 16175177901) (lf 102263641817146)) (node (node (lf 10846892702916925472774) (lf 1116992771199893558) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99740291233317385855918090) (lf 8560172030501967134728) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16577650871) (lf 12214550582)))) (node (node (node (node (lf 1335431) (lf 14227947604) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 9150666026733141884986) (lf 2751766537) (lf 2751766537)) (node (lf 130305886822541) (lf 972862187813453850) (lf 130305886822541) (lf 130305886822541)) (lf 7449862207)) (node (node (lf 7527046286980775231620) (lf 1080949679992815644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 138002266234954) (lf 7449468967) (lf 7449468967)) (lf 9076770979996205891734) (lf 3522881)) (node (node (lf 954862087519248516) (lf 9150503889449974857772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135252212596886) (lf 1130500273828397082) (lf 135252212596886) (lf 135252212596886)) (lf 1859779) (lf 3416479)) (node (node (lf 6509830173) (lf 1116991671688183860) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 1130512371275055172) (lf 15235342531) (lf 15235342531)) (lf 16175145137) (lf 10469802012))) (node (node (node (lf 2483200005) (lf 136354475212896) (lf 2483200005) (lf 2483200005)) (node (lf 1044931881915957412) (lf 8855401042256591503444) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14966972615) (lf 882796790993633318) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 1695879) (lf 7896017203845363302440) (lf 1695879) (lf 1695879)) (node (lf 132503030849705) (lf 1130522262853320712) (lf 132503030849705) (lf 132503030849705)) (lf 136904298930389) (lf 3473749)) (node (node (lf 50029725442067) (lf 1116987273641672748) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576115739) (lf 1130514567882424352) (lf 34638576115739) (lf 34638576115739)) (lf 1071984269831225510) (lf 12214919222)) (node (node (lf 12013838499) (lf 837769593363054646) (lf 12013838499) (lf 12013838499)) (node (lf 116561924366468) (lf 1130534361910591562) (lf 116561924366468) (lf 116561924366468)) (lf 2023651) (lf 136350717116456))) (node (node (node (lf 1122439) (lf 6862999529118679597084) (lf 1122439) (lf 1122439)) (node (lf 837765199746654346) (lf 1117010363385856086) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6107619411) (lf 1044953867785797694) (lf 6107619411) (lf 6107619411)) (lf 3162391)) (node (node (lf 10805715081) (lf 9150548923247225389096) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 1130525561656688652) (lf 12550840499) (lf 12550840499)) (lf 15101305037) (lf 3457381)) (node (node (lf 18143888236557) (lf 8855256909476329340980) (lf 18143888236557) (lf 18143888236557)) (node (lf 499765) (lf 1130511269750145062) (lf 499765) (lf 499765)) (lf 16712016041) (lf 837764092583575559)) (node (node (lf 95119098552453) (lf 963870382527004726) (lf 95119098552453) (lf 95119098552453)) (node (lf 1477237858288320580) (lf 7231862342004387381256) (lf 1477237858288320580) (lf 1477237858288320580)) (lf 2007253) (lf 116560312827956))) (node (node (node (lf 1155211) (lf 8264979100320919928860) (lf 1155211) (lf 1155211)) (node (lf 130303739125925) (lf 1117024657037197402) (lf 130303739125925) (lf 130303739125925)) (lf 9002984002601856041108) (lf 3309863)) (node (node (lf 10403111059) (lf 8855247897879028072492) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 1130493676490096662) (lf 99517816152213) (lf 99517816152213)) (lf 122609909481630) (lf 3539313)) (node (node (lf 2214846487) (lf 954862083089530932) (lf 2214846487) (lf 2214846487)) (node (lf 516129) (lf 138000520953904) (lf 516129) (lf 516129)) (lf 7584211051) (lf 102263910383674)) (node (node (lf 100616656707747) (lf 918836584605384762) (lf 100616656707747) (lf 100616656707747)) (node (lf 113263389532298) (lf 666609714825691148) (lf 113263389532298) (lf 113263389532298)) (lf 136905775456473) (lf 131953610063926))))) (node (node (node (node (node (lf 286725) (lf 136351925076026) (lf 286725) (lf 286725)) (node (lf 12282355879) (lf 963872580879171642) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 972854491232059404) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 136905574121688)) (node (node (lf 24740152582149) (lf 954848888949997596) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062946280693907596) (lf 9150666047623862812768) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 48934106488855) (lf 3457325)) (node (node (lf 99516339626131) (lf 819749696892747820) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 137998776123414) (lf 1499191) (lf 1499191)) (lf 193520556769312) (lf 3252619)) (node (node (lf 4228112407) (lf 9150539922645040398388) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1130525564072607792) (lf 1597507) (lf 1597507)) (lf 1974385) (lf 9060565082))) (node (node (node (lf 1335443) (lf 14362116182) (lf 1335443) (lf 1335443)) (node (lf 7046766601) (lf 9150548943038434689100) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 8191327234213792120864) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 81605370723245044590002182) (lf 9150593952646429409308) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1130485978969063432) (lf 11745452199) (lf 11745452199)) (lf 66526426882133) (lf 3260743)) (node (node (lf 10256777044238822162438) (lf 954857686116761644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691421737) (lf 1130522264061280282) (lf 3691421737) (lf 3691421737)) (lf 13134604253569890156580) (lf 3359103)) (node (node (lf 123156108116112) (lf 98963160858676) (lf 123156108116112) (lf 123156108116112)) (node (lf 55531042021443) (lf 1130531062973005892) (lf 55531042021443) (lf 55531042021443)) (lf 974931) (lf 98967321215016))) (node (node (node (lf 13221568645) (lf 16643981418) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1008922871877861460) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 1044928579018145834) (lf 16175079631) (lf 16175079631)) (lf 3244301)) (node (node (lf 1187857) (lf 837761896781660200) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 1130485979237498892) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 136354476007638) (lf 3440987)) (node (node (lf 85232590831888008332066826) (lf 1116987273641754668) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584834534455803985946) (lf 1130496975964553252) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 66528037642341) (lf 15033491552)) (node (node (lf 12013887651) (lf 918834385582129206) (lf 12013887651) (lf 12013887651)) (node (lf 963883583311200390) (lf 1103512765488545886) (lf 963883583311200390) (lf 963883583311200390)) (lf 2056371) (lf 116559775957036))) (node (node (node (lf 2751537157) (lf 810733701947621404) (lf 2751537157) (lf 2751537157)) (node (lf 33538393350187) (lf 1117010363385987158) (lf 33538393350187) (lf 33538393350187)) (node (lf 14430134419) (lf 8560262135479863541828) (lf 14430134419) (lf 14430134419)) (lf 3244315)) (node (node (lf 1450129) (lf 1080956277062664232) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 1130491477332590612) (lf 12282388627) (lf 12282388627)) (lf 1826911) (lf 3441003)) (node (node (lf 10478020867438799962132) (lf 837768493448773684) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094009373) (lf 1130531060959739942) (lf 4094009373) (lf 4094009373)) (lf 61030076604459) (lf 98965106933812)) (node (node (lf 810740302977712260) (lf 100062672404534) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 50032947060803) (lf 7305703361494888349704) (lf 50032947060803) (lf 50032947060803)) (lf 974903) (lf 12080463924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691027532) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1008908577824047162) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906480331) (lf 7969741119849947774998) (lf 15906480331) (lf 15906480331)) (lf 2056429)) (node (node (lf 81000834017446539126980612) (lf 8855392004271011168284) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1117024657037197418) (lf 3288719403) (lf 3288719403)) (lf 122610110881991) (lf 3522869)) (node (node (lf 117108525670533) (lf 837764094731173932) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 1130525562327777302) (lf 34638307680295) (lf 34638307680295)) (lf 15101321377) (lf 3449251)) (node (node (lf 10805829783) (lf 963869283418030132) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 138001997414462) (lf 6644392003) (lf 6644392003)) (lf 202317723713584) (lf 136348770959466))) (node (node (node (lf 1089541) (lf 819290) (lf 1089541) (lf 1089541)) (node (lf 97318121824393) (lf 112157300392012) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695947) (lf 7231916400593078714404) (lf 1695947) (lf 1695947)) (lf 3260675)) (node (node (lf 1433745) (lf 1080949679992946716) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1130494775062216712) (lf 1450033) (lf 1450033)) (lf 6510288981) (lf 3195211)) (node (node (lf 118209782210711) (lf 8265105209906579554348) (lf 118209782210711) (lf 118209782210711)) (node (lf 434217) (lf 1130493677161185312) (lf 434217) (lf 434217)) (lf 16040927399) (lf 3473791)) (node (node (lf 2886000675) (lf 1116991671688314932) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1130525565549002822) (lf 55531042086981) (lf 55531042086981)) (lf 13651122103079349665842) (lf 116559507521576))) (node (node (node (lf 11074183301) (lf 6715389547731715719196) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1117009263874310228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159128408208) (lf 999895880608235568) (lf 123159128408208) (lf 123159128408208)) (lf 3211535)) (node (node (lf 2214731785) (lf 954855486019764264) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1130494775330652172) (lf 1466419) (lf 1466419)) (lf 50033349713947) (lf 3408225)) (node (node (lf 102814874558611) (lf 7527091336166825705524) (lf 102814874558611) (lf 102814874558611)) (node (lf 137451504287898) (lf 1130514568150859812) (lf 137451504287898) (lf 137451504287898)) (lf 66527500738601) (lf 16644137080)) (node (node (lf 55528357437477) (lf 9150503894947532996662) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047159879) (lf 6493929528659879837704) (lf 7047159879) (lf 7047159879)) (lf 9224480056518695862450) (lf 11543543852))) (node (node (node (lf 79174032212100) (lf 819740900128636956) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538393350181) (lf 1080987063388209242) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308434414017740820) (lf 8781650096957661364312) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211553)) (node (node (lf 1812127763) (lf 7527082324569524437036) (lf 1812127763) (lf 1812127763)) (node (lf 4094074931) (lf 137998641905684) (lf 4094074931) (lf 4094074931)) (lf 6376087639) (lf 3285391)) (node (node (lf 720662262378037388) (lf 7822338320538517733428) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228309039) (lf 1130511270018580522) (lf 4228309039) (lf 4228309039)) (lf 1630363545428901930) (lf 837769590141796359)) (node (node (lf 30239321546787) (lf 8855446061760190873654) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 972852292208803848) (lf 58829979607107) (lf 58829979607107)) (lf 16712130743) (lf 112162400469046)))) (node (node (node (node (lf 1597573) (lf 14227816532) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1116994970223149114) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906480325) (lf 972859988790198294) (lf 15906480325) (lf 15906480325)) (lf 7986864223)) (node (node (lf 7526974222789667537028) (lf 1008892084881145884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 138000118751274) (lf 4228243499) (lf 4228243499)) (lf 122609976533143) (lf 3506491)) (node (node (lf 954848892909928580) (lf 918828888023990316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65425170161687) (lf 1130493676758532122) (lf 65425170161687) (lf 65425170161687)) (lf 1013431976714764448) (lf 3219847)) (node (node (lf 14966579351) (lf 98962758123572) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 138003608223806) (lf 15235326147) (lf 15235326147)) (lf 16175194289) (lf 98966515908636))) (node (node (node (lf 4630585349) (lf 15033204832) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 963886874530332756) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893198023) (lf 7231916401692590342182) (lf 13893198023) (lf 13893198023)) (lf 3514795)) (node (node (lf 1695883) (lf 774711501595705384) (lf 1695883) (lf 1695883)) (node (lf 7583703081) (lf 1130511267736879112) (lf 7583703081) (lf 7583703081)) (lf 123709622509781) (lf 3375445)) (node (node (lf 963870386419851398) (lf 94564711612460) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638710399003) (lf 137999447212064) (lf 34638710399003) (lf 34638710399003)) (lf 16040648871) (lf 11275395112)) (node (node (lf 6644129827) (lf 7896044233139708969014) (lf 6644129827) (lf 6644129827)) (node (lf 116561924366530) (lf 999910175803162698) (lf 116561924366530) (lf 116561924366530)) (lf 2007251) (lf 11275108392))) (node (node (node (lf 188423) (lf 7895981168451274506268) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 117654455795798) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 972888576092618814) (lf 1728595) (lf 1728595)) (lf 3178773)) (node (node (lf 10805715085) (lf 9150539916047970631720) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 1130511268005314572) (lf 3691405347) (lf 3691405347)) (lf 1558295504352788506) (lf 3375461)) (node (node (lf 837756402512576650) (lf 8264961099116549947444) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124085) (lf 1130496976098770982) (lf 4094124085) (lf 4094124085)) (lf 8121032745) (lf 92368037298216)) (node (node (lf 99517145063587) (lf 954863183674900534) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973254153) (lf 8560009900915381501960) (lf 5973254153) (lf 5973254153)) (lf 958549) (lf 100067638165556))) (node (node (node (lf 221195) (lf 7822257242551085383708) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 136347495727194) (lf 97318390292645) (lf 97318390292645)) (lf 119311307415701) (lf 3211559)) (node (node (lf 10403094675) (lf 8264952087519248678956) (lf 10403094675) (lf 10403094675)) (node (lf 3557072917) (lf 1130534358286712852) (lf 3557072917) (lf 3557072917)) (lf 123160269340830) (lf 3457393)) (node (node (lf 990879889489035404) (lf 8855355988668131672116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228358193) (lf 1130525563669954602) (lf 4228358193) (lf 4228358193)) (lf 15906480301) (lf 102263910252602)) (node (node (lf 10846928731713944436742) (lf 1080963973644107830) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 99740291233317385788735498) (lf 7969885227341442498568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2039929) (lf 123157516910646)))) (node (node (node (node (lf 1597575) (lf 131955623329876) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 9150539935839179931724) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854107422429315212) (lf 972865486348337184) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 210014640652382)) (node (node (lf 385041) (lf 1116978477548650524) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 138003608412254) (lf 7449600047) (lf 7449600047)) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 1237015) (lf 7896161321232462676012) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 137999044558874) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1859747) (lf 3441021)) (node (node (lf 10625756950164884652048) (lf 1008905279289163828) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1103500669115629636) (lf 14161633475) (lf 14161633475)) (lf 1085498367919587504) (lf 10469851164))) (node (node (node (lf 4630814725) (lf 868452) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 9150548947436481200212) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16040714439) (lf 972868784883220518) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 1433759) (lf 810740297943646248) (lf 1433759) (lf 1433759)) (node (lf 97318390276241) (lf 1130525561388253192) (lf 97318390276241) (lf 97318390276241)) (lf 1117015867454570708) (lf 3490133)) (node (node (lf 50031738724379) (lf 1008900881645305900) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 1130525562998865952) (lf 34638576050203) (lf 34638576050203)) (lf 1108013066850189478) (lf 12214951990)) (node (node (lf 15235063971) (lf 8855274924974350483510) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103509466550960216) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 98967589650476))) (node (node (node (lf 1237127) (lf 7822230220953321111580) (lf 1237127) (lf 1237127)) (node (lf 837764100167843978) (lf 8855446079352376918102) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14430150867) (lf 1071975465952673854) (lf 14430150867) (lf 14430150867)) (lf 3227927)) (node (node (lf 11879456905) (lf 92366091010088) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 1130531059214909452) (lf 12148170915) (lf 12148170915)) (lf 15101304989) (lf 3506533)) (node (node (lf 33537319477275) (lf 9150404814656219037748) (lf 33537319477275) (lf 33537319477275)) (node (lf 499757) (lf 1130512369261789222) (lf 499757) (lf 499757)) (lf 136905372803241) (lf 837764098019508268)) (node (node (lf 99517145063557) (lf 963870382929657910) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477237858288304136) (lf 8191093033839028895752) (lf 1477237858288304136) (lf 1477237858288304136)) (lf 2007221) (lf 117659824472116))) (node (node (node (lf 1269899) (lf 837755299309240348) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 123152416669792) (lf 97318390243469) (lf 97318390243469)) (lf 9003002017000365523092) (lf 3195179)) (node (node (lf 12013723795) (lf 9150395803058917769260) (lf 12013723795) (lf 12013723795)) (node (lf 134152566751396) (lf 1103473178237517846) (lf 134152566751396) (lf 134152566751396)) (lf 1843297) (lf 3359091)) (node (node (lf 4228128799) (lf 8265096207105371308084) (lf 4228128799) (lf 4228128799)) (node (lf 4228259873) (lf 1130511270421233712) (lf 4228259873) (lf 4228259873)) (lf 7449960527) (lf 1116994971498381370)) (node (node (lf 11342766243) (lf 918836585679126586) (lf 11342766243) (lf 11342766243)) (node (lf 112163810721930) (lf 693631312589963276) (lf 112163810721930) (lf 112163810721930)) (lf 1121531563521933528) (lf 136351656640566))))) (node (node (node (node (node (lf 286739) (lf 116561923440716) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 1008908577555562554) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 182524098150412) (lf 693635710636474388) (lf 182524098150412) (lf 182524098150412)) (lf 2056379)) (node (node (lf 42334217805837) (lf 8265096193911231774748) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 131948912394340) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 52232641372183) (lf 3522861)) (node (node (lf 117108525670547) (lf 819749697295401004) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309031) (lf 1130511268676403222) (lf 4228309031) (lf 4228309031)) (lf 15101321437) (lf 3375481)) (node (node (lf 6375596055) (lf 963869282344288308) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1130531061630828592) (lf 5033730115) (lf 5033730115)) (lf 62129856913457) (lf 9329000538))) (node (node (node (lf 1597587) (lf 14362165334) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 112157300310092) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 8560262115688654241824) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 1187979) (lf 85769021325340) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1130488177992351752) (lf 16040452267) (lf 16040452267)) (lf 6510288983) (lf 3293511)) (node (node (lf 10256777044239291965446) (lf 8855392013067104190508) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8120623157) (lf 1130525562596212762) (lf 8120623157) (lf 8120623157)) (lf 13134604255219358924836) (lf 3383707)) (node (node (lf 1335331) (lf 1080962874132430900) (lf 1335331) (lf 1335331)) (node (lf 5704884293) (lf 1130534361507938372) (lf 5704884293) (lf 5704884293)) (lf 811091) (lf 100066832859176))) (node (node (node (lf 10000375941) (lf 136355548954736) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 9150593983432754987092) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079629) (lf 1071950177185021994) (lf 16175079629) (lf 16175079629)) (lf 3260685)) (node (node (lf 1140957193) (lf 918826689000734760) (lf 1140957193) (lf 1140957193)) (node (lf 1080961229026328720) (lf 1130488178260787212) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 136354476007636) (lf 3473755)) (node (node (lf 85232590957989897477251082) (lf 1080958476085968940) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11584825526706189451290) (lf 1130500274499485732) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7584161893) (lf 15033524320)) (node (node (lf 15235113123) (lf 8265060179407863906358) (lf 15235113123) (lf 15235113123)) (node (lf 5973270597) (lf 1130534363252768862) (lf 5973270597) (lf 5973270597)) (lf 1859795) (lf 117659287601196))) (node (node (node (lf 2751602697) (lf 8855247889082935050268) (lf 2751602697) (lf 2751602697)) (node (lf 26941055131661) (lf 9150666042126304673878) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 8560289157077627813956) (lf 46734814781461) (lf 46734814781461)) (lf 3391773)) (node (node (lf 1204243) (lf 1116985074618499112) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 1130494775867523092) (lf 12550824099) (lf 12550824099)) (lf 53332690034775) (lf 3457387)) (node (node (lf 88521223397525) (lf 837768493851426868) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 1130534359494672422) (lf 4228341815) (lf 4228341815)) (lf 58830516477995) (lf 98965375451188)) (node (node (lf 810742502000967812) (lf 1080963973643976758) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829040083011) (lf 7969786148149640167432) (lf 58829040083011) (lf 58829040083011)) (lf 7986667575) (lf 131953475846196)))) (node (node (node (node (lf 1138821) (lf 13691076684) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 1008908578226700346) (lf 3288670247) (lf 3288670247)) (node (lf 13758980237) (lf 7453250300183650320406) (lf 13758980237) (lf 13758980237)) (lf 2056413)) (node (node (lf 112711552835717) (lf 9150539909450900865052) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 137998105485324) (lf 3288719399) (lf 3288719399)) (lf 122610110881943) (lf 3359035)) (node (node (lf 117110136348821) (lf 837764095402262572) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307680279) (lf 1130531059885998102) (lf 34638307680279) (lf 34638307680279)) (lf 15101305049) (lf 3473785)) (node (node (lf 14966595743) (lf 8855401024664405458996) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 138002265882686) (lf 13356277955) (lf 13356277955)) (lf 202317723664432) (lf 1117024658312331376))) (node (node (node (lf 872488965) (lf 868442) (lf 872488965) (lf 872488965)) (node (lf 128104984289447) (lf 1117004865827799116) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695943) (lf 7305703376888051138596) (lf 1695943) (lf 1695943)) (lf 3293443)) (node (node (lf 1695889) (lf 1116978477548781596) (lf 1695889) (lf 1695889)) (node (lf 3288719401) (lf 1130496974085505032) (lf 3288719401) (lf 3288719401)) (lf 66526963769429) (lf 3391821)) (node (node (lf 819742003734659206) (lf 963864885371519020) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 991285) (lf 1130494776672829472) (lf 991285) (lf 991285)) (lf 16577798311) (lf 3506559)) (node (node (lf 3422871587) (lf 9150666023434607001652) (lf 3422871587) (lf 3422871587)) (node (lf 55531042021381) (lf 1130531063107223622) (lf 55531042021381) (lf 55531042021381)) (lf 2023669) (lf 117659019165736))) (node (node (node (lf 13221666949) (lf 6862963500321660567580) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1080980466318524500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955221430416) (lf 972885277557686334) (lf 131955221430416) (lf 131955221430416)) (lf 3244303)) (node (node (lf 3288473609) (lf 954855486690852904) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 1130496974353940492) (lf 3691421747) (lf 3691421747)) (lf 1558297154224275530) (lf 3440993)) (node (node (lf 711654513434574986) (lf 7822239241346715402292) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 137451504222362) (lf 1130525563267301412) (lf 137451504222362) (lf 137451504222362)) (lf 7047258153) (lf 810740301231980584)) (node (node (lf 55528894308389) (lf 7896161326730020814902) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973270537) (lf 675614715057192968) (lf 5973270537) (lf 5973270537)) (lf 2007157) (lf 11543593004))) (node (node (node (lf 756683911430455428) (lf 819740901202378780) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055082509) (lf 1117015860944044122) (lf 26941055082509) (lf 26941055082509)) (lf 12544308436063486509076) (lf 3244321)) (node (node (lf 3422773267) (lf 7822230229749414133804) (lf 3422773267) (lf 3422773267)) (node (lf 3557187605) (lf 1130512368053829652) (lf 3557187605) (lf 3557187605)) (lf 6376087631) (lf 3375473)) (node (node (lf 990879889489084564) (lf 918833286070501428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516151) (lf 1130512369530224682) (lf 516151) (lf 516151)) (lf 1630361895557480490) (lf 837769595577647158)) (node (node (lf 30239724216359) (lf 100062672486454) (lf 30239724216359) (lf 30239724216359)) (node (lf 99739700883462732043010058) (lf 7305793433487435923464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023639) (lf 116560447045686)))) (node (node (node (node (lf 1138823) (lf 123159530176596) (lf 1138823) (lf 1138823)) (node (lf 3288670245) (lf 1080966172667363386) (lf 3288670245) (lf 3288670245)) (node (lf 13758931085) (lf 1071939182068744214) (lf 13758931085) (lf 13758931085)) (lf 7986864191)) (node (node (lf 7527046280383705464964) (lf 85768618590236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 138000521404464) (lf 7449468971) (lf 7449468971)) (lf 9076798002144061571270) (lf 3522875)) (node (node (lf 954862087049461892) (lf 918828888695078956) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100617260679318) (lf 1130494776270176282) (lf 100617260679318) (lf 100617260679318)) (lf 1859683) (lf 3375485)) (node (node (lf 999887088878043286) (lf 98963160776756) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13624729795) (lf 138004279394366) (lf 13624729795) (lf 13624729795)) (lf 16175177961) (lf 100066027552796))) (node (node (node (lf 1409392645) (lf 15033253984) (lf 1409392645) (lf 1409392645)) (node (lf 128104984289417) (lf 8265105231896812109908) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966972619) (lf 7305703377987562766374) (lf 14966972619) (lf 14966972619)) (lf 3383707)) (node (node (lf 1302663) (lf 774711501998358568) (lf 1302663) (lf 1302663)) (node (lf 91882494582086001678942224) (lf 1130512367248523272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 136903762043093) (lf 3391829)) (node (node (lf 1269787) (lf 94565114265644) (lf 1269787) (lf 1269787)) (node (lf 33539064487963) (lf 1130511269347491872) (lf 33539064487963) (lf 33539064487963)) (lf 1108016365787955398) (lf 11275427880)) (node (node (lf 11208532131) (lf 837769592289312822) (lf 11208532131) (lf 11208532131)) (node (lf 112163408068740) (lf 1130525565817438282) (lf 112163408068740) (lf 112163408068740)) (lf 2007219) (lf 11275157544))) (node (node (node (lf 319495) (lf 774704904525938716) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 117654858448982) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 1044946171204288574) (lf 5839167571) (lf 5839167571)) (lf 3195157)) (node (node (lf 11879456909) (lf 963862685274521640) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 1130512367516958732) (lf 3959840787) (lf 3959840787)) (lf 12765570287405265141786) (lf 3391845)) (node (node (lf 1286173) (lf 819754094939258932) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 1130500274633703462) (lf 4094124077) (lf 4094124077)) (lf 16712081641) (lf 1080956278606266408)) (node (node (lf 99517413499043) (lf 9150539923744552026166) (lf 99517413499043) (lf 99517413499043)) (node (lf 7046995977) (lf 6125057697579801018376) (lf 7046995977) (lf 7046995977)) (lf 958517) (lf 102266661453876))) (node (node (node (lf 352267) (lf 7896044218846057807900) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 131948912394330) (lf 97318390292621) (lf 97318390292621)) (lf 9003002018649834406084) (lf 3227943)) (node (node (lf 12013707411) (lf 810742497637990444) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 1130488178931875862) (lf 33538661720085) (lf 33538661720085)) (lf 123160269275294) (lf 3482023)) (node (node (lf 1302559) (lf 9150503893848021368884) (lf 1302559) (lf 1302559)) (node (lf 4228358177) (lf 1130531061228175402) (lf 4228358177) (lf 4228358177)) (lf 131957301805228) (lf 102261695397895)) (node (node (lf 10846928735012546469894) (lf 1116992771199942710) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113813212455107) (lf 8560181037701221892104) (lf 113813212455107) (lf 113813212455107)) (lf 8121032793) (lf 12214632502)))) (node (node (node (node (lf 1204363) (lf 136353669906516) (lf 1204363) (lf 1204363)) (node (lf 3288670217) (lf 963882476483821644) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 999887084515213344) (lf 1695823) (lf 1695823)) (lf 210014640652350)) (node (node (lf 385035) (lf 1008892085149630492) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 138004682154094) (lf 11879702699) (lf 11879702699)) (lf 1777753) (lf 3162439)) (node (node (lf 47832446984211) (lf 954857685043019820) (lf 47832446984211) (lf 47832446984211)) (node (lf 135252212498582) (lf 1130511268944838682) (lf 135252212498582) (lf 135252212498582)) (lf 57731139264581) (lf 3473789)) (node (node (lf 88521290514576) (lf 1008905279691817012) (lf 88521290514576) (lf 88521290514576)) (node (lf 15235375299) (lf 1130522266879852612) (lf 15235375299) (lf 15235375299)) (lf 974965) (lf 131951865233436))) (node (node (node (lf 9463472261) (lf 16107044964) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 116555346821204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040845519) (lf 1071947978161766438) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 1695903) (lf 8264952085320225423400) (lf 1695903) (lf 1695903)) (node (lf 132503030833321) (lf 1130531058946473992) (lf 132503030833321) (lf 132503030833321)) (lf 123159866687700) (lf 3424599)) (node (node (lf 50031738740763) (lf 8855446056262632734764) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 1130531060557086752) (lf 32439015923739) (lf 32439015923739)) (lf 1108016365787725990) (lf 12483387450)) (node (node (lf 11476983971) (lf 9150422830154240180278) (lf 11476983971) (lf 11476983971)) (node (lf 12027664488512300269574) (lf 1130531064315183192) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023603) (lf 100067101294636))) (node (node (node (lf 1368199) (lf 810733700873879580) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 9150593984532266614870) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916739) (lf 1071984262045827134) (lf 14295916739) (lf 14295916739)) (lf 3277079)) (node (node (lf 1187977) (lf 1116985074618417192) (lf 1187977) (lf 1187977)) (node (lf 12148170899) (lf 1130534357749841932) (lf 12148170899) (lf 12148170899)) (lf 14832804045) (lf 3539301)) (node (node (lf 15944730714125) (lf 7822257255745224917044) (lf 15944730714125) (lf 15944730714125)) (node (lf 499741) (lf 1130514568285077542) (lf 499741) (lf 499741)) (lf 136355549880488) (lf 94567328989228)) (node (node (lf 99517413499013) (lf 8855401025763917086774) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (lf 991351) (lf 12080332852))) (node (node (node (lf 1400971) (lf 837755299711893532) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 1080987063388242016) (lf 130303739076749) (lf 130303739076749)) (lf 9003002018649834291348) (lf 3244331)) (node (node (lf 1220629) (lf 6863008545114027376684) (lf 1220629) (lf 1220629)) (node (lf 134152566751380) (lf 1130494776001740822) (lf 134152566751380) (lf 134152566751380)) (lf 193520556818520) (lf 3424627)) (node (node (lf 2080595991) (lf 954862083760619572) (lf 2080595991) (lf 2080595991)) (node (lf 499745) (lf 1130512369932877872) (lf 499745) (lf 499745)) (lf 13503521126143666798638) (lf 1117004867103031372)) (node (node (lf 11745435815) (lf 954865382295502906) (lf 11745435815) (lf 11745435815)) (node (lf 113263322349706) (lf 720652910354235404) (lf 113263322349706) (lf 113263322349706)) (lf 136905708437736) (lf 116560715481146))))) (node (node (node (node (node (lf 548883) (lf 117661435084876) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 102261695660090) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 720657308400746516) (lf 13758980293) (lf 13758980293)) (lf 958525)) (node (node (lf 80999653353768227677749252) (lf 954848889621086236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 136347495776356) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 103367511432038939215151126) (lf 3178801)) (node (node (lf 117110136283283) (lf 9150404810258172526636) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 1130512368188047382) (lf 4228309015) (lf 4228309015)) (lf 15101321433) (lf 3408249)) (node (node (lf 6375858207) (lf 8265105214304626065460) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1130534360165761072) (lf 5033746499) (lf 5033746499)) (lf 202317723713640) (lf 136348770959450))) (node (node (node (lf 1597603) (lf 136353804124246) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 1080976068271882316) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 6494001601647080685604) (lf 7449731143) (lf 7449731143)) (lf 3227907)) (node (node (lf 1187975) (lf 1080949679992897564) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 1130491476527284232) (lf 16040452263) (lf 16040452263)) (lf 66526963769431) (lf 3408201)) (node (node (lf 84023517546408279781031942) (lf 9150539918246993887276) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450601) (lf 1130531060154433562) (lf 450601) (lf 450601)) (lf 15638225063) (lf 3408255)) (node (node (lf 2617548835) (lf 1116991671688265780) (lf 2617548835) (lf 2617548835)) (node (lf 6778626117) (lf 1130514570432561222) (lf 6778626117) (lf 6778626117)) (lf 811059) (lf 102265856147496))) (node (node (node (lf 11074117765) (lf 6346436651858344083484) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 116555346903124) (lf 58827026571307) (lf 58827026571307)) (node (lf 16174915729) (lf 891809487940730928) (lf 16174915729) (lf 16174915729)) (lf 3293453)) (node (node (lf 2214731789) (lf 918826690074476584) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026295952) (lf 1130491476795719692) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 52232909905995) (lf 3490139)) (node (node (lf 85232590957989897410068490) (lf 1116987273641803820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 137999715647524) (lf 102816351084699) (lf 102816351084699)) (lf 62129454227497) (lf 1138788)) (node (node (lf 1351717) (lf 918834386253217846) (lf 1351717) (lf 1351717)) (node (lf 7047012421) (lf 1130534363923857512) (lf 7047012421) (lf 7047012421)) (lf 1859763) (lf 11543461932))) (node (node (node (lf 9740061023700435124228) (lf 9150395794262824747036) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 123152013983834) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544308436063486623812) (lf 8560262136579375169606) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522845)) (node (node (lf 1543675923) (lf 9150666016837537234984) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 1130496974890811412) (lf 12550824083) (lf 12550824083)) (lf 6510338139) (lf 3506539)) (node (node (lf 88521223397517) (lf 8855274923874838855732) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341807) (lf 1130500274902138922) (lf 4228341807) (lf 4228341807)) (lf 1630363545429098570) (lf 1116991671687872519)) (node (node (lf 810742502202318980) (lf 1116992771199811638) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 58829979623499) (lf 8191147077034557440008) (lf 58829979623499) (lf 58829979623499)) (lf 2040055) (lf 136351522422836)))) (node (node (node (node (lf 1204357) (lf 136353133035596) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 102261695742010) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849485) (lf 882787994900611094) (lf 121509793849485) (lf 121509793849485)) (lf 1941725)) (node (node (lf 112711552966797) (lf 963856089278496796) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 137998776573974) (lf 4228259887) (lf 4228259887)) (lf 135804250415255) (lf 3391803)) (node (node (lf 117110136283269) (lf 837764095804915756) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 1130534358420930582) (lf 34638307581975) (lf 34638307581975)) (lf 15101304993) (lf 3506553)) (node (node (lf 10671579287) (lf 9150548929844295155764) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 118755108257854) (lf 13624713411) (lf 13624713411)) (lf 16175194345) (lf 92369446043676))) (node (node (node (lf 1409359877) (lf 16107044954) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1080976068272013388) (lf 128104447402121) (lf 128104447402121)) (node (lf 1827023) (lf 8191147092427720228900) (lf 1827023) (lf 1827023)) (lf 3416479)) (node (node (lf 1302667) (lf 9150666010240467468316) (lf 1302667) (lf 1302667)) (node (lf 3288703017) (lf 1130500272620437512) (lf 3288703017) (lf 3288703017)) (lf 8120901717) (lf 3457357)) (node (node (lf 963857191810515078) (lf 9150548925446248644652) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120606761) (lf 1130496975696117792) (lf 8120606761) (lf 8120606761)) (lf 15637995687) (lf 3539327)) (node (node (lf 6644097059) (lf 7527109351664846848054) (lf 6644097059) (lf 6644097059)) (node (lf 117111747289283) (lf 1130534361642156102) (lf 117111747289283) (lf 117111747289283)) (lf 2056437) (lf 11275026472))) (node (node (node (lf 13221798021) (lf 7527046286976412385308) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1117009263874359380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 131956429406352) (lf 1044942872669356094) (lf 131956429406352) (lf 131956429406352)) (lf 3260687)) (node (node (lf 3288604689) (lf 954855487093506088) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 1130500272888872972) (lf 3959857203) (lf 3959857203)) (lf 1558297154224275482) (lf 3490145)) (node (node (lf 837756402579759242) (lf 7896026217641687826484) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1126002723126591642) (lf 1130531060825522212) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8121098345) (lf 837761898727817256)) (node (node (lf 55528894341157) (lf 954863182601158710) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047012361) (lf 7969687068957837836296) (lf 7047012361) (lf 7047012361)) (lf 991349) (lf 131952938975276))) (node (node (node (lf 92368641532038) (lf 8855256896282189807644) (lf 92368641532038) (lf 92368641532038)) (node (lf 11068316686594672508964) (lf 7114358874) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 119311307530389) (lf 3277089)) (node (node (lf 5570256915) (lf 7896017206044386557996) (lf 5570256915) (lf 5570256915)) (node (lf 4094074917) (lf 1130514567077117972) (lf 4094074917) (lf 4094074917)) (lf 123710025162911) (lf 3408241)) (node (node (lf 990879889489084556) (lf 918833286741590068) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341815) (lf 1130514568553513002) (lf 4228341815) (lf 4228341815)) (lf 16175177933) (lf 1116992772475125814)) (node (node (lf 88858040197222780681601030) (lf 1080963973644058678) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 7969876220142187741192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023607) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 14227898452) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 1116994970223198266) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906480269) (lf 720660606935629850) (lf 15906480269) (lf 15906480269)) (lf 7986733119)) (node (node (lf 7527046286980976582794) (lf 85769021243420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 16845283390) (lf 4228243495) (lf 4228243495)) (lf 9076798002144061571222) (lf 3473729)) (node (node (lf 7822230220957683957892) (lf 918828889097732140) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135252212596902) (lf 1130496975293464602) (lf 135252212596902) (lf 135252212596902)) (lf 7181475939) (lf 3391869)) (node (node (lf 1318945) (lf 1080962874132348980) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 138004682096702) (lf 14161600707) (lf 14161600707)) (lf 16175177905) (lf 102265050841116))) (node (node (node (lf 2483134469) (lf 131956428636256) (lf 2483134469) (lf 2483134469)) (node (lf 792726454291169416) (lf 963886875604074580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714443) (lf 7969786164642314584102) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 1433735) (lf 7822230227550390878248) (lf 1433735) (lf 1433735)) (node (lf 97318524526761) (lf 1130514566271811592) (lf 97318524526761) (lf 97318524526761)) (lf 136904298930391) (lf 3424597)) (node (node (lf 32437539397651) (lf 1080958476085837868) (lf 32437539397651) (lf 32437539397651)) (node (lf 33539064422427) (lf 1130512368859136032) (lf 33539064422427) (lf 33539064422427)) (lf 1108016365787955366) (lf 12080734260)) (node (node (lf 11476967587) (lf 837769592960401462) (lf 11476967587) (lf 11476967587)) (node (lf 116561454579844) (lf 1130531063375659082) (lf 116561454579844) (lf 116561454579844)) (lf 2056439) (lf 131952670539816))) (node (node (node (lf 581639) (lf 774704904928591900) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 1080981565830021206) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 999917870841004094) (lf 6107603027) (lf 6107603027)) (lf 3277077)) (node (node (lf 1187981) (lf 963862686348263464) (lf 1187981) (lf 1187981)) (node (lf 12282405043) (lf 1130514566540247052) (lf 12282405043) (lf 12282405043)) (lf 15101305045) (lf 3424613)) (node (node (lf 18143888236565) (lf 819754095341912116) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124061) (lf 137999849865254) (lf 4094124061) (lf 4094124061)) (lf 16175145129) (lf 810742500255236140)) (node (node (lf 99517413531813) (lf 8265105215404137693238) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159817) (lf 6493992579054663139336) (lf 7047159817) (lf 7047159817)) (lf 2040053) (lf 112162266251316))) (node (node (node (lf 614411) (lf 837755298638151708) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 136347495776346) (lf 95119232770189) (lf 95119232770189)) (lf 9003002018649834406036) (lf 3260711)) (node (node (lf 14161191059) (lf 810742498040643628) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 1130491477466808342) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1008928926440472734) (lf 3506545)) (node (node (lf 2214846491) (lf 7896161325630509187124) (lf 2214846491) (lf 2214846491)) (node (lf 516145) (lf 1130534359763107882) (lf 516145) (lf 516145)) (lf 1957999) (lf 102263641948218)) (node (node (lf 10846928735012479320070) (lf 9150666024534118629430) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 927853687049044106) (lf 8560262102494514708488) (lf 927853687049044106) (lf 927853687049044106)) (lf 13872496543863466164312) (lf 12214681654)))) (node (node (node (node (lf 1335435) (lf 14362034262) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 8265105227498765598796) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 8560172043696106668064) (lf 5302214727) (lf 5302214727)) (lf 210014640521278)) (node (node (lf 647199) (lf 1008892085552283676) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1130480481410842632) (lf 11879702695) (lf 11879702695)) (lf 53332287348821) (lf 3211591)) (node (node (lf 10256632915856606773254) (lf 8265096202707324796972) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107986125593821334) (lf 1130512368456482842) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 13134604255219359170628) (lf 3506557)) (node (node (lf 123156108132508) (lf 8855446060660679245876) (lf 123156108132508) (lf 123156108132508)) (node (lf 8338874188302428700867) (lf 1130525565414785092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 958547) (lf 136349911810076))) (node (node (node (lf 10000343173) (lf 16643981412) (lf 10000343173) (lf 10000343173)) (node (lf 1044931881915957384) (lf 1080980466318393428) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15101190349) (lf 909820588183765034) (lf 15101190349) (lf 15101190349)) (lf 3178765)) (node (node (lf 1695919) (lf 6863008542915004121128) (lf 1695919) (lf 1695919)) (node (lf 797232803100295312) (lf 1130534357481406472) (lf 797232803100295312) (lf 797232803100295312)) (lf 1117015867454570708) (lf 3359067)) (node (node (lf 50031738707987) (lf 9150593961442522431532) (lf 50031738707987) (lf 50031738707987)) (node (lf 11584834534455804051498) (lf 1130534359092019232) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1108016365385072806) (lf 14228217940)) (node (node (lf 12013854883) (lf 7822338321638029361206) (lf 12013854883) (lf 12013854883)) (node (lf 14430036163) (lf 1130534362850115672) (lf 14430036163) (lf 14430036163)) (lf 2056419) (lf 102266124582956))) (node (node (node (lf 1630343) (lf 8264952078723155656732) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 1080981565830103126) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7969885260326791331908) (lf 14295916691) (lf 14295916691)) (lf 3293463)) (node (node (lf 11879587985) (lf 9150593959243499175976) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 1130485979774369812) (lf 12550856883) (lf 12550856883)) (lf 14832803997) (lf 3359083)) (node (node (lf 33537051025429) (lf 837768492777685044) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074925) (lf 1103503965637296166) (lf 4094074925) (lf 4094074925)) (lf 61030076801099) (lf 1116987274916986924)) (node (node (lf 810742502202319010) (lf 9150548930943806783542) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50033081294923) (lf 7231871349203642138632) (lf 50033081294923) (lf 50033081294923)) (lf 8121147447) (lf 123157382692916))) (node (node (node (lf 1663115) (lf 8855274910680699322396) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1117015860944076896) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761367) (lf 3260715)) (node (node (lf 46732801187861) (lf 7822239236948668891180) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098977826827436180) (lf 1130496975025029142) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1585320401457315872) (lf 3473779)) (node (node (lf 4228112411) (lf 954862084163272756) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 1130514568956166192) (lf 401441) (lf 401441)) (lf 16175194319) (lf 1117009265149542484)) (node (node (lf 12282306727) (lf 954865382698156090) (lf 12282306727) (lf 12282306727)) (node (lf 1679437) (lf 738667308863750156) (lf 1679437) (lf 1679437)) (lf 136905708437720) (lf 117660227125306))))))
set_option maxRecDepth 524288 in
private def p27488 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x334132806715a218e40b4871315d6195407383211b4519c603d825f0b5e170c30281c705f619c467280bb04b22da41348ad102d22bac17987e28ce3170c2d781c705f601ec12f85b70c0a008c079825b15d62da4179826116f20ca411686538bfa26aa1a1c36916350b5612d8259004602ec672403986d200e2118c1891a2100e61aa834106860b5416882cf048a19c401c4167807a0344654403984be2c6c558823115a2079c58180d11aba059c599817902d22bac029811f0cb2197438886eb0ca619dc6d18cf700722d5c1138b46846309a41328b4704622de2338cb1b1b4a2ccc0c48d1115a203143384da5819619c20f3c18f03cd19c66d0805104be019c31b86390e221c4c338865519ee2d5c6d18ad104d209945a3822516f1368e03d860502d22bac0808155029e0544054800f012105a603d860502d1368603d8605005a00bc5688aeb02d303cc0b481508d1b0b441b783408c6b18d43464d9f962e158c5904d9d8082326264dcc9b1549366e10f8bc09b3316fc2db85810aae14ea6cbc4310181364e145828d16a534f60298d9305160ad469e8bab157636561e78bc09b272ab46c8cb75079e2db269ec42508422ad469e8ba69af700fc64c4d09884a10846bd4217842e2d02677c0a9015e33ba560cd091b222b040ab8ac49b2305840ac8ae09a132b8c588815d158d1a1e0518d090cf509b613686871599363e28384989a7b34f46b74d8d96de10cc5b64d8b87f235bc1ff8d89805a02226c3c1ab03ed361608f8afe9b0703340648a9e84db09b41328b429b032adc2198ab49a1f01541078d0e9aff158c5ae4d7d8846109c6bdcb5d08662d6a6bcc053014634840934d7788fe121427c8b609aeb16fc2db85369ae71c943464d7181c214440d04d6f80fe10cc1fc840d15a935b606780cd154d321e2408a548d0f098456442b58d0e0ad237dc5ab0c12321c37d4d6b8e46187a6b4c5cf19c21c8e3048c870e451b4e63c86d299fb16ac67e86d29acf32c4290471b8e3618226b2c0d71ac7011c0484d1f9a3e19d269fc4391a7d35860bb8159014602246afc6490e2218fa6aec079007a02426adc05b1ab301ac6abc60d007a00fc0b84cf9885633e26aac423084e2e9a314c6290c9a028a6a9cb750bea2dc26a8c1a504b9353e0d581f09a9b2df46a5c387077933e603c8cf89a9307bc0758cb9997219da6a3c3871a8b12141de4d43804609726a0cd11166134fe24984f89a7b00b40334d3b8846109c69ccb7f08662df269bc563070e13241f941e780f6079a69ac03f195534ce2198baa9a632c7c2198b209a5b03646964d2f80ce000408f4c9f8082327a696c04100d934ae32d811e9a5310ac0604d279a42028a692c7030cb5348e2bc87b69a43196c68fc7030c9932e665c811e9a3b0f3c5c24d1b8ac62c2268cc07300ea2c5a68bc0530062032c679c067014633cc31b4d158af6028a01dc1a900ea10542068ba5177200ec1c2800a9a27081c1028303023d34460b38d049a1f00bc033406980b201a2686c2871a1706dc12e4d098e26192a683c03d00d934163028d0380f6053a678ccf102b201e456e46238c4618dc0334d0181e204b267fc11f00ce1964388863699fb1c9437d4cfb807a01aa67cc40d07f133d639386e18e321b820f3c60519e9077e0ef801103cd33de0d581ee99eb03e40a9468781461a1c679c7110c9133c60aa815702b22bcc56e8cef808a0242676c425084233ae5d78433177133a60da82048de71624318c6310de531ee2ee861d18f617da673c0d900d1339630285ff80f6054a0e0c5d9096a17fa0dfc1bf0382172a319c6330e1d338e2ec861099c3177430f4cdf8bee173c317870699b7176c66d46358c6a1c5638a860899bb1c5c27e4cdb85ae0bf266cc5eb1999335e27f87178d9618be31787170c111a2634484fe8bf7175c2fd4cd5837200a2668c5d708b612d46684cd38bc6187a668c10d08ed333e27e86898d6a1c6436541bb8c1206ec3444ccd8bae17fa37ec6fd0b551ade38586b69997175c2aa85e70bf9332636386d10d25331e35986bf8e4a1afa662c6bf0e4a1c122fdc5550bf5330e302834b069a0b9412b4cc18e161a2265fc2a304ad114630d85870e461c943764449889202b42284cbd8ba6128422a846687ef0e541fb443380fe10cc1ca83fc9977176c17d434f8c0a0d3a65cc6eb0cb932de16c82fa996b02cc05c8028996717442928cb18c121b5c0ddc70b0e3506e60dc81bb0b9532be03f8abb086a0ff2656c0d903160672280c4e70a0132ae06c8ca980b201aa0d1c0f10225067e0d180a9033d329e2b986108c07175c3014ca5885e113a651c55d0bce17fa650c05901b608c40364c9f80b208cc03643f780fe10cc1fb450f8a1e1842282c5050c213276217844f015213d264dcab709922aea648c5ed092d13ce03f838f192113c627980bd09e1326602c80dd00d9142e0c6850b192f10bc27a4c9580b2324e06e806a9923101c21583f6991f10b41e14c8d89c21842645c3e7099a322630486bf190f1c9438a4c8587ce15aa641c7070dab1c6436a4c8184de182434186f50e3916ce2e085b30ae631fe26c861098fb0f9c2694c7b8e0a31e6392872290ff0d441ae887e98ef0d6c4924c7588ba117c0144c7385621632638c2d106ca0d4419f4c6f89ca11642664c6d856209ba2fbc5cf0bed) (q (ReplayFast.packedGroup 6 0x6440f381750176014404e81e915ee2c0c58580cb052e18e40f58ded0146193438186751972082c57c82731b0e2bfa65cc0bb015e181467b81ef1aa22bfa0f5c1e703d22c0c0c48af706f62c020f4c18900c207ac0f481ed819635b459841e983d602740f385c30b6e07a418f8189032202ec02881ed041e082c5bc8b8316622d146f286eb0cde37d20f6c09d02ea07b414b863b80a218f4364867903de00140018cfe83d702740c88175017602bc028860503d607b414b8cb90c7618f4364867919ee07bc6a88b728c7b014431e865f1a5d32e60f581ed052e02740c481750176014406580c5158e05a413a8ae3165e039c65c8cf68c7707ac0f68297013a014431d86eb0cee07d26f7c42919d918ee0f581ed013a18ec3378dee9a3f347c0fa4def831202f405d86191b6b36e459f463b83d607b404e81e70b8616dc0f4831f1be907b604e8189032205d405780510c0a36845998b930196019c31b863b0e221c0c32c866d023e049407284e91bdd07ae103821303d636d45ca41eb817602a410382c70312082c10981eb013a079c2e185b703d20c7c0c8805103da37943758df51be606240c88df70cde2f142c88bc09bef2cf42c88b3e9beb18141b489b49be7081c10980bb032202a416386190b322f026f8cb3908662cda337c66f0cba05d405780510c0a047c09280e509ca37be0a88155033507b66f7827316e607b45ba4def969a2d3c30c859116a107b62c8861916ed07ae05480bb019603145958b3d158e09ec2cc82c2813b04d46d68189032205d405e80bb015e01440f5830f013a2ccc5c9820f0416084c0f680cb16f22d1c5ca827316d201d42cc8581172e10a42b180a3171a193421983fd0e062e2c1c186a11a8936d605480bb07cb166416341eb8312079c57b8b0303d60dec6f341eb83ce36d4561802d03222c2c31c8b03052e062457b80cb02ea014405d8ded0146192c38986250c921c4431b863f026a36b405480af0c0a019c10381eb07ca05440aa808704be0afa1f2c1e703122bdc05e80af004a039407983fd00162b7c58483e502c202226dac1e703222c2c31c8b03052e062457b80cb02ea014405d8ded01461924388863702d22b7c0178067040e082c57c8db51ac537b603a807115fe37ae13a8ac28c7310842128b0908662c1a04ec189017602bc0288605061e368459980cb00ce18dc31c87110e26192432c86411bd20274146829116f22da416a827504ba097c5688023010e05540a84de983122ccc0658191172605d40288de915d6039c0908485171610cc5c680770842028a6f4c1891666032c0c88b9302ea02f405780510c0a05a40798ad102a201c40aa80a3084210946c58b8c9bcf2de41878b009b6b079c6da8af89bcb0a440d58d249bc719743758d258cee07da685c0eb02fa01d419d830f0282375469286628d03194412586c90d012d163028b4516ce01f46854273836e09ca13ac0790c0a09d412c4de1883a35f45b282a11bbf16442c04d5f9abe028a118c0cb018a2cb41188aca9bbb2d9c6edc33b16f1376603e8dc284e7181403e827304b5369e2df85b71b4d375e19d81409bab03ac08f4dd388b21394267414f80f61834302829f057e02a406a814f1ba3339407981729b9f182c3028287050a373614e825c9b8718146e14dc58e4e1a3e38c868e9b5b37140f38dad0071372e2e185b7062d371658d86051b89191e36486469b932c4c6e3c0d504f60afa6b1c07901aa09ec6b14dc586d220026e1c1bd054609726e0c3c9163918b6340800b0d9218b26dfc29f040936f6007803d02e605426ddc2a1086236e62c985809b6f15dc29f46338c661aea674c29f19d136d630680bb0152062415f827b02e536a639386c18e321b0201cc039064e1fda384c70b0e11368e58d81e716051ad638c86b480731ed401c83431b52368a6d5c533171536a66d58da91b6336c45994db387fa2e326d8c37f16f136a66d48dab03ce2c0c0298b790c0a06240a9814f1a22008c01280f302aa2b445758071019200d404386410e26192c6d8825d017e0a2415283fd172e2e3421180a30a1606145c94db18b5e170c2db860b05060c6417e8905064223da6d7c25d16d136ae0f38daa9b5b170c2db83189b57170c2db83191b4b18141b48da49b53182c03e807905061d726d1c3430ca72c641bb8b1a8687368c1a181e71b460da42e185b706322c0c3fb85af0b8616dc184832106522d5c112822d05f6194a6d1c5af0b8616dc3028da303ce0c644dc836d16060c241908b5712ca089417d4da78a6e14ec21d85809b47368c58d4da586da26e26d1c5af0b8616dc302836d13720c5c112822d05f617f44b2832d142d00e601c86548e5f094433e87030cea353a32ac605100109162f084e90c3d00e632a83691636079c581805304be0b545b482451b462d5c67b86790d92197c2e185b7063e278c01c8ce502ea06445c984eb024900e61b486551636079c581805304be0b545b482451b462d5c67b86790d92197c01c86950d361cbc072811f024606142f0861e9b47097c16a8b6903ce170c2db83191b462de41328ad106fe08c45994da38b5e170c1128b4705f6255c0e789ec8cab0da41a1865503ce0c245814671971a108c5cb42d580f6181416a465583ce2c0c029807b04be18145ab8671168e089c0da82251562096c5bc8da116d2) (ReplayFast.packedGroup 6 0x66c33687030cb6048423f84f10a0e2e4424183d317162e2415fc38d07850ab63068197000205bc187811b032a02f405484fb09e20afc5c8848b17160f2415642bf89f602f405483d3055b112c20a8b88848f198c33087030e26196c335812103d3066c23f84fb09e1039e04e830716ad0276065811b000205d4028809d01ce2c540398dd50cb2197438886eb0c7e18dc32781e90146091c5a080310432019a123c0cb015202bc028824700ce00ac0168acb1ac602445aa82771b25091e0008b1500e6032c05480bb040e0ab45aa8d63057e2b2c12f81f3805a0d9a0f4c5c30b7e16dc18f8b571bea0dec6d283e916aa2d746f084330a75039e065800102ea02a405d821b01ce2c640f48b1304e62c5c148863b040e084c1638599164d07a6065817500a2082c0d3863d0d9219e40f940e782ea086c07380cb00a2375432c865d0e221bac31b867703d22b3c123802d0416019a10dc0cb041e0a3431d41e980a205d46ea865d0dd619dc32c87110c6e18fc07380cb043607a406580a901760144103820b04260afc163825f0c8a349414c82310b222dd41398b4e8c8b01cc05d80af0c0a0694001825d159a0d9e0ac808684632ddc1398b50843701440ba8dd50cba1bac6f240e782ea02ec02880e71baa196432e87110dd618dc33b821b040e083c105824704ea371c1188b42848f02ec5a2823183560a440fb409d832e0004306816f013a039c039860d032e00040b7805102ea039c6ea86590e2218dc32e86eb0cee086c105820f040e196c381866301d6055405d81410462376c5a24231817609d46e38b431a162d1a10dc0cb00a207a6033800303e5039e065800102ea02ec073863b051a0a4458c8275162d039e00080bb040e083c1058dc9163102763068197000205bc0aa80cb023605d40288b1500e603ac6ea865d0cb61bac381864f0cc605040a1809d19f22d7204ec07302ea170c2db831f16ae36941b383e90145000605e80bb015e170c2db860503ce06440c4809d03d2086c000831f04622d5c5b08b2d15ca34f45a982d504ba097c011802702a20ff40aa8b5d00ee0dec6fa8b550cde09d43758acb0c8a021a000c0bd015e37646fd80e719720002073c07500e201dc566806199f22dba000cdd9043607a40c4817500a201845b48b2f0196091c051864d01ce1c0c0008d2a848f376405e80bb05360a3c5bb81ed9b722d9a073c1e90312376459780cb16d237ec10d8175015202ec05780510c0a192432687110e0618fc31b865b00ce047c10380e506f605445b38155057e039c12f808680c3018410d81e902ea01440f680011b42047c1498d2683db01846fd821b03d205d405e80af00a218140f68151004a03941fe811f0cba1bac32786a301460a4c14a8b8d172e14cc6a38b8a80c3062403080cb1ada03146a28b3083db0624030824703da091c70081551bf6086c0f4818902ea014405186490c9a039c38887031bfe19a432d8265024a2b8c5984e0185260a2c5bc424782aa37ec0ba80bd017601441238d4501ce028c149829502d336e45cb40e7843607a40c4817500a2192432687110e0619a432d811f024a039c0b48ae389d2066a0b4cac702d22b8a6a2c1351b5a062405e80bb01962b1c67c8d451671091e0aa81351b5a06240ba8051018a37fc12f824701461924388863700ce081c0a74dff818a37ec10d81e902ea014404386430c821c0c389865b0c96049405184851bfb0a4c14a8b8b0a662e5a6fdc18903222e4c6fcc379167537de5da84331be70ff45d5838f07922e7a10dc1e90322086c1838b929bdb107c2118bab0a662f121b5c5631769086e04e818902ea02f405d80af00a2181410d823116ae2cb46848ae51a7a2d4c16a825d04be008c013815107fa05545ae807706d61c4c3208087159609d46f4c37b16a90dae325836b014534f604e8ae51a1207a45ab8231026a36b40ba80bd0176014403a82930146192432687110e0618dc3508d3d16ba158c5b285811a8e2d6c2948b6300ce08846a8c59316a92b96016802f159605a45724d3d813a02f4057843307fa2d6c1c783c916b1086e05e80af043632e62108429084a33b4299852b174e2eb41fc84070d3b0f545cc421b9bb207a40c4805119721a7435086a30e221c0c375863f0c6e193432e8d3d006235445998b691bd2032c14a8067172e086c2958b949b6b0a6c5bb4d51860e07a26a2c5631b6934f60f48d3d060e2d1a69ec1e91bb233fc65c86a30dd6197435087030c9a1a7438886370c7e0c0c09a8dad031206440ba80bd017602d403081b5040a081c11282291a8a354403b8563160a16042998583060e2ccc6f48b790196091c69e4d538c16166c2998b7d166e0dec5c54d4583d204d46d6819103ce02f405d80af0b7e16dc30285c108660fe41fe849b0a6a0ffc012858102a235140aa8cf9090a2b5403880c51b1135461838b8c9a8b182c2d785b70bfa02f4057860507f233e422282830986209c3ff87c50492354a65cc1e900a232e41838d2f817a02bc5c6843307fa2e2c1c18d44997337640f481351b5a32e42b18cff860e2da265cc1e900a2351c5828533060e2e2a582c307172d07ae299852b1692086c5d641e9813a04d46d681e715fa376457f81eb1612158c0f48b0e83d702f4057843307fa2c1c1c783c9160907a6299852b161a0f3c583409d8312))) (q (ReplayFast.packedGroup 6 0x351c2428bb7077a0e0c1fe4bad8002018c6ec8d19051e05d402880a30c961c4c33080bd163e2eac5b68b07175a0cec0758221028e0ad426482651ade2e9a1b3cd5517562eb42108367174d35562128d9486ff0e24031852b0a660dfc59e83cf166d1a7634e83888853108c214438980a20004031837f1bb20a641bb8388885334942148d5486270c4c18686fa9aab109c0c68644871710cc5da43899bb234640ba816916662c6c54b8b9716d22e4c0c58ced1606028c075864b0e2619843558d2f0ac613241f983890286051c1c5835d0c260cf437d4d2f82ea33b4051864d0e061a846974d5180c637645b480011a3202f40578051006206a4005824d0706158c6d94d3d9aaa2ebc20f8bb89a632e4c0c98b029a5733e45c64d278a6614ac6ec8d908d3b018c31cc5330a562e541e78b8a86cf13cc34e42999c020a3c5b4409d856a0dec5b48261168d018e31c818b013a2cb45ab8de9017a02ec6dc8062813b018c31c818b1a56027414c8b3b1a160dec5c14299853202f405d8639031600040ba80af00a2181469383671622032c3368d3104ba009c0d283fd136601dc5904d319a322c5c0d589b28cdb10842128d3086cf349c14c80bd0176018c2c08639031605d4028807306ce19b467989b3084210946f84cf3819a164c598466d817602bc30281a5035619b21b3c0731a4e027414c80bd0176018c2c08175015e01442df85b70c0a032c1b385410a760eec2198d3d034a000c0d5825d1b1a10846794d3d936610842c9837b16fd0d9e04e837b06cd34ce5c2852916f9349e107821306cf02f405d80630b02342c2c78b84813b0a640318639031634ac04e817500a2368c5998367172601cc0658ced1366083c1098b791a7a2e52676c421084a2e345a2c43317150a6605e80bb00c6160414c8297051a164c5bc4299817a02ec031858116ae0a3c6a8406380c607ce0f9829905362d5a0f9cb65052e2e5a031cd270c72062c695800102ea02ec05780510c0a018c5b28b29167e2e5c5e28ced00e6028c32487110c6e07cc5bb825d036e122c5a841f380022ca4039817500a233b4051864b0e2619ec33080bd015202bc19d81ab0496097c678814509922ee421983fd175e0e3c038c3c91749018e6938d2b0002018c5b08b93164a01c45b9833b03e6108c21386459a662ed20f9c07116e606ac0008b2500e605d405e80af00a2028c32587130cf609442b18df680e30004592807302ea02f405d80af00a2181412e8027034a06dc1fe8b4d176a082c21189b280c7349c038806303e6191405d8de11bbe083c1058b449bc318641b34ddf885205d40288ddb80e626ca571c4c916fd07ce00086191635018e0388429000205d403a8063162a2c640d5820f15c501c62148d27000202f405781f31b5a2c540388d9f08660ff458f8dc9871e3702038c00102ea02ec05780510c0a097413a8273034a2b1458980711b5f082c4d941f38c72062c0f98619166507ce2148d2702ea014403980a300c61924388863f0c3201cc05d80af0c0a2da412c827504be07cc5684d8b8c322da2569cb6b07923632031c4291a4e05d402880730146193438186750c961c4c35586490e2218fc31c818b017a02bc6d7843307f20ff41ff838f19f23724569806315aa05646c54ad380e62d64565803302b20222031c07300a2353c03183c91ac22b4a6e4cb3707922cd26d7c0730852181430c8a97171a13246b6c563140e0fcc19b833d1a8b184c6a246518c0a19445994d498ac6281a693c639031634ac00080bb0c0a032c06680c516222ccc59d8b3f16622b1c13a8cf9165e194659c833b0ac6132450346399a5602740008175017602bc028860515ea2bf458580731a4e18e43288aff04ba06dc57c820b1a922c3c14c89b3019a03146f58b009a9302740008af51a562c2c05780bd0c0a02ec3288aff04ba2bf40db8af9041618e4693807302ea01442c08d8913660a5c5814651813a34ac585863915fa349c0008af500e605d405e80bb00a20a446a48b0f0b0235b40f886790d9219440518d89819a164c5804d6d841e084c5808d3d1619352604e8d2b161618645814d4587120e2c37d4d3d817a02ec6ef4d2b813a064c581818d06f22bda693c0bb015e18140d281ab04ba2bfa692c423084e37c2685c0bd017636e265cc56316d12b8e14c8051019a26ce051864d0e0619d40f8466d84ba2cba04ec0010cda027458d4169831a2cca04ec09d042219b404e830906ce05d40288d49017a02ec146829902d22de2336c09d0236170c2db831f0cd9191e04386470cf11a8e1b488be8cdf097c125466d861e0da430287e8813b027408d8001017a02ec05785c30b6e18142e08b15165a063418f8b5716c219ac2648b5d08660ff45ad849b004e121412e8b5306760db44d9466b86da37d2322c61916ad122e028820b055b00c403340e781d601cc1238140813b0274073830f055a0afa1b3c0bb015e18140d281ab1b5d0afe0cb811b0002065415f8b8907920f4c5c58b910916141c27842bf80022c6c0758073032e046c0ca80cb02ea02f40548051057e048432c87110c7e19a41b3819b09f6112c1ff84151b122b421b3c0a9015e055c0ac8aeb15a2011420a8092857f02f405a847f09e2141c5c88483057e2e2a156c001061e2c6c0758197023606540658175017a02d40288155055a) (q (ReplayFast.packedGroup 6 0xec0008dd91a3205d402880a30c961c4c355867b0cc234640ba8cef028a050c0038aed06762e2c5cb84331bc22e32677c175015202bc0aa8aed15e233bc5c58b330866055c0ac8b8d15d62b442b1804507e20ffc0494cef8c0a0cec3378a0708660dae30c836a95e32cfc5cb8cf10676097c0a3800504952bb67028b688077046c1b3800100c6376468c817500a200ec0c5818d071207a409b8d310676028c32587130cc219ec5c2813f08660f7c3138aed01d60502576ca99153718645da4a998676158c26484cb049e094454d861506c637c2313cb0b09922c221efcbc5099233aa09fcbaf0c322eaa01dc11b00c605d45788193007607a409f842903d610cc29986710676091c07383de848f2c3c2118b0881cf014407341eb8326046c00080631bb234640ba8051166e2c1c0f580eb048d10a66ec8b6d0a660c4a0f4cdfd1bb22da45b685331b6504fe01d8af10326046c00080631bb234640ba80510146192c38986610cf607ac219853306ca04fc0a0800501d6094468d8b0e827f2bc401d83650c9a1c0c32d86490e2219a42718175027e0cec0f48b3286cb1934381865b00c637645b48365165d07ae5838b6d171603ac6eb403b95e2064c0f58b8500760f7e2148b3e8077018c6ec811b0626028409c813b02aa0d9c0008d1902ea02f405480b500a2055c0ac803b084635bc5848aef15ae2e9c6b18cef1696097c01881a9049619f438186270cb6002c6fa838308fe0f0a01dc159014204e409d860519d633c456e83e907be097c13d89fb049e2d4401d867d0e06189a189cd8d08462dda0f5caf10326018c6ec81eb062615866d98d3686272bc40c981eb0276055408d83670002018c6ec8d1902ea02a405780510146192c32687130e06198433d86ab0cb633fc337843306262cfc0b48b390d3a158c1f7824f07fe021412f8097158d0c4e09c813b02aa064c08d83670002018c6ec8d1902ea01440ad815702b22bb46fa8dd508b20c0c68b8d2f0ac2158c5c68a99062534be6d282be9a2f0c0c54e8b9719d636942b2831295db2b7c5618d631bed19be0aa8b3702ae05645768ad51ac633bc3378b4899ff00040318dd91a3205d402880a30c9a1c0c32d8aff19fe37520f5c15502360d9c00080631bb234640ba8533166e2c1c5b68b8b02b20a4c56a8d6303d6345c5a44af180c60d9c08d8d311bb204dc0008d1902ea01441c4833b0526028c578864b0e26198433d8b85028200141288d2f17562f14219836a9a5f046c6974d31817a02ec6dc8def175637b41c54af182aa018c6ec811b026e0e24149833b000234640ba80510146192c389867b170a34c45d58bc5167610cc0ab8159176a2bc456c856319de097c1274d31871234be264861919d50e265c58b9308660ab62648b8c826f36342648b72823737fc1568b8500c637643028389026e046c5038b69172e34bc0cac5631719046e1c4813702360ab40ba80511a6206540b480e7160506561c481949aa303ac57f4d31871204e46a8438982360ab45c283bb00c637642db85c1032e06341c48b69172e34bc581849b090a2e342b184c914a904de09b82ad1b222e1400080631bb234640ba80511a62382408d82ad0002018c6ec8d1902ea192c3898661028603ac5814d31826e0ab46c88b850002018c6ec8d1902ea014409f8d311c13028c69bcb69052a2e5a698c2ad02ea192432687110e0619a432d819509c605a40f4cd3103d237d20cac11b0002065208dc2ad1b222e1400080631bb234640ba8051023634c45b48b97052a028c32587130d5634bc69b8b8c9a5f0ab405e80af07fa0f241c78b88826f0ab45c283bb0002018c6ec8d1900a216dc2e0813b026e35440cb818b031a0e24581849b16d22e5c242829514aa158c6974e07890a04826a8c155055a36445c283670002018c6ec8d1902ea01445b48b9716660a540ab815901462bac568864b1ac633bc3898b4704be189433d8d509c0b36d45bb4e03844a0c646744dff970a000405e80af1bd637241fe4dfb87fe0fe26fbcaff15862be4677866f835219ba6fac05102410ab65c2800100c6376468c8d9102ea01446d980a30c921c4431b83bb06ce02a405d8df5079e0ab26fac5bf0b6e0f9429a4b4f8b3214d2156c051040e089411682ad169d37c60d981b10df537ae0318dd9000237a66d68d9f1651379656b8add099237862b183f286cb00040318dd9162e05d4028819315fe37541b280e69bbf06346dac61916e536ce1498db49b2b0f245b54d91970a0eec0318dd9000205d40288427084a34f45948b77178a33e45cb818d03262b7419d8b3f161e05640734d5588fe342e0758120975b0ff45b74b27879e2c9a5c2cd0b06cd0e260b48b9286cf0d9c5bc806306ce0e2469d8b870a5614cc5c283cf16f90e260318dd906ce2d9c149800116320cec54a8d1902ea014430280a30c961c4c330867b07122df42198b7f0a662e1c2b18a0704a2093c30a84cb000a06cc0d88141161b0d8c37d469d85260cec0038009028e0fac12843898002018c6ec8d1906ce2d9c149817500a2028c68e864d0e06196c00083671632018c0ba80510a562e1c30c8b8303262c040758307023d0dfe30c8b8286cf00040318dd91a3205d405e80bb015e01441c485810a5614cc2c1869d051e0dfc0c5818d06ce028c32687030d422eb41e78bc1161a) (ReplayFast.packedGroup 6 0x96412e825f004e06dc1fd8b5107fe1034018808b15b906be051864d0e0619d44d981f5035e0c4437d42ad802a13245dc8619171907b630c8bb8802b07b400a807f086610dc6f9428b80fe10dc1fe801b027b04f42c0401583da00540398051176a0a2c14482a1054e0a945c18b6117262dcc06681ab041e05fc15683e90e5d0ab602889b2851710c40f68bb5002a01cc00085810b26163c5c1808917822dcc156828b0442033402883cf175614cc5b081ab1a9e26cc33a83e90e0619f412842ad82fe2e4a0f6c1ed054a0a9c1508289017e02c4264818100e60afc21983f919f2101c276875b00a218a45ad82ad16f918a602884250c521d3a3adc0cd018a2b3a3a7c0510cea0f245ac8b7b0ca306ac316c20f03e113b62648ad2857f0a9415382a1051201445b78b7f16ba0334156c20f035613b44d941ed899200040f684310b0218b45c641ed8992005400084310b02164c2c78089055a18b40f5c001086216042c980890b1e18145bf81eb176e08840f680c100ba017c6cc874e83db2dfc305860503d90ab62648d8d079e2dd2044c60500fa097400c808883db01e456b828304ca1d6a0f5cb7f01c206561bd8b38827b01fc0f683f88113182c302807d04b2097406081b7032900560448015016e0afa00acb930c0a0cec0f58b730032005412e4089827604f4039805101120ab414482a1054a0d9c5b48ced16f2031401682651abe021a156c43100021604156862d80fe0fe41fe84470903006c06042ad855a022626486050676022400c8015003602dc05c825d17590afe5c981eb8002182c302833b16e601f4152825904ba06dc21881ea83db111c06040898992000430586050676022409b807d054a096412e81b702362e9c21681eb8b0203042c9819581ae0a1a08dc60501cf01f4152825d004e10dc1fe40898676132409d813d00e6000402883bb084a039c070843100c62dbc030807f07f2031401680c107fe02241448d5e81cf10941dd84c900e60144218806316de2cbc030807f07f2032c01683ff1ac20a2414781ec80c710c42df85b700fa370c152803b8b02163c29d4001817602f4000803b019a03140318b19158a33e46dc8dea80c700ec06280cd00c602f405d860501ce063408d8d6f057e0cf4316819517262ed45e2833b1a91065631682bf0076031405e811b1ade18143288a0703d618640ca41eb857e181432880bb017a018c01d80cd02360cf4073818b161e07ac501848109d22efc2888a0483d705d400080631bb2346415f80e7031618b405d80bd0076033408d833d03d6198c381865b161e03ac028880188fe0482328c62d017602f4031803b019a046c19e82bf018a35bc073818d031616dc2e0833b16062e5c5c685630ca2125c6438b908ca3039c05e806300760334316833b018a2b446ec8ddd01521444225844f082a16645c483d5172918b605d80bd00c600ec066811b067a37645bb80e71bbe2da219ec5810a66164c5be42bf8076031405e811b1ade039c0c680cd01760e2415f83df1536046c073818d017602f4031803b019a031415f83df1bb204dc1c4833b0c0a158c40042bf857e160208dc0e7031a062c01d80c500c637642db86050b820eec24d833d02362bb4328833b140e280c33785630c5a0d92337cbc5090a2c3a328c5c10b6e0eec24d8b9316062e5c568848519f2065452a411b867a039c0c6803b018a03341b3862d06ca132408d8b828c5b0e1430c8cf915b10e1667c8adc86cb2a6c5dc411b80c6376401d80c501ce063403083670676062c1b280eb067a026c0008d1901760e1c2648bc515b2158c08d8b4d044a371a1b3cb9315a2132469543658c4e33e4561406196e62b342648060867b1704073818d0b6e062c1dd849b007603340318dd9017a02ec30285811b120cf42c98ddd17061214501433d8076033405e80bb0b02039c0c680c5057f164c5678b8319f22b8a073c03b019603145638cf91672018c6ec8b2f01ce2cfc2b1860516660afc19d8385140e2cd41f1841513f50afe01d80cb018a2b1c67c8b3900c6376459780e7167e158c0668b310136000468c80b50b8616dc599865106762cec0c98af701d6046c7018b2a8237014401881a90c5a0942073c03b019602f405d8cf30b0100ee0318001023600ec58f84330a6637aa01dc11b06ce00040318dd91a3205d4028803b01ce062c0c681e91a62028c32587130cc219ec35582bf0a660cf40a1866f1aa10cf615f843315da07ac68b80eb028e0d5c19d833d152e2e4c5c68d451bc107ae58781eb172d0afe5838b6d171607ae075833b028d039e01d811b0002018c6ec8d1902ea01443028cef032607a45c282bf03d610cc1b2866f0cc21c4c32580a3048e19c419d8a0701ce15ec59f466f82860514075833b16050d96031811b03d200046ec8d1902ea0144189836501450afe5c28cef032600ec08d800100c6376468c8175017a01443028cf1057e19bc21982470ce203ac19d8a07028e15ec33187030cb62c146ea466f966e34f40ac8d6e857f05546788b8500c6046c67781e9032600ec1b380011bb234640ba80a900a2028c32587130cc219ec3558af10cde10cc68b80eb028e0cec15f8b329a2f2c0c5848cff8d3a3782337cb8b067619ba678cb8500c6046c67781e9032637641898cfe99df046c03181e9170a018c1b3811b1a62)))) (q (q (ReplayFast.packedGroup 6 0xcec0d781ab00c20dcc1b383ef80a226cc10782131a650d9e150836686e72ebc69f8b0e80c305fc039806086cf093c00085c30b6e18146dc8baf00be34fc14a831f161e0c3c3b6424f887210f45d7411b805a0a4c039817f00a2028c32587130d5619ec33080150002046c0d481b109ea06ce1e68507176106c6217801483530cec149817f00e61814265869d0ac60fbc1288779049e0ffc00281a9036606c412f8615028205541b180850df62a3454880470131046e016833b06ce046c5dc82a703d50d9e1b3802d052601cc0bf805101461934381867502362d745bf820f060a33da1b3c02d06760d9c14f811b03d62ee21b3c3bb002a16fc2db811b177210f4189c2a10b02091e2c8853a823700b4149807302fe0144051864d0e061a8432587130cf6198400a869d0235086e28383cd177d046e0008051140901c627c847f077900b60bf801500e61814016807f086610d41fe8027071e086c018811b04ba0a743168433084e01c210dc001086a13e423f807f07fa0e0c013843300a218140188dc3023609740f9829d0146193438186a10c5a02de02883bc806310d41ee80311b1900b60bf80150002157c397802d084e34f4211831300be34fc03e8dc3048e142c6be830f1672086c5bf829d052900b6397829b02fe0054039800100a2028c32687030cb600b46ec80b716da34fc21c81ad15fd02de6ec842f0063000427a83cd06cd00b6397829b00e605fc02880a30c9a1c0c32d801500022b4c0168031035e02dc5d38d3f0872280c58440b7802a05fc14d807300a2028c32687030cb606bc26580b6835f00040288b5b1a7e10e457e81ad9aaa13e205bc29b00a2028c32687030cea196c00080b7017e13e423f862d1a7e04941078373136607d40d6830f151e06ba092c0511bce0494580462d96fa0dec2858b36816f01f4000860504ba069405b8439011102de32687030cea0a6c028862d16f900c603e829b00e605fc02880a30c9a1c0c33a86a1000218140188b5d16fe083c0f881f5034a0024181830f04ba0ef458480b708fe04ca018c073070e0144051864d0e061a840008a04805b01f40398051014600540008605053a09cc13a825904ba097c00c81a5005a0a540188ba6852b10e409cc0e3018100c632587130c4a1924388863f00e601445a48ad500620a52016c07300a2028c32587130c4a1924388863f005a00c45648b5d15960e1c09c4ac980a236ba016c64b0e26189432487110c7e01cc0288b4b15920e1c01681398272021a569c29b00e605fc02880a30c9a1c0c350800116de2d4c54c8b6d1a7e10e45018afe953300040288387140b0ef423f842f09f11cbe00a855f0002170c2db8b77177201f46e1872f1a7a0fa469f831f1b491cbe5bb807d1b862d940f9817f00e600043978baf1a7e10e45878a0389f203ac187847f1af11cbe00083cd177e10bc28384f484631934381867516ee01f46e18b6503e60004028860504620a7410581a704ba07bc00c802306060c3c0968b0e8abf349c000843d02fe0afc2c9855f0e5e34fc33e8b5316ce2bfc3bbc20f0e9f0c3c31d472f8586018c5b642c38776107c1614593851e0a5c5aa455f80020afc0bf807300a2028c32687030d4219d42af8593087a13e423f817f00e634fc33e8b5300c22bfa33ec2a50111164e028860516b62db45be807d054a097410781a503e1157e000843d09f211fc0288d4b06210d9e2838b7086230eec161c06316dd0afe21e82ad854236e2030c0eb061e35e200ac061002a026e2198bab079213cc5cf4015802a01845e28073000216fc2db8605176a0ab406180cd018a2e0c56c8079172609d45b9856306761ddc04d829f018210b429a829f0c0a08b42cc88c30586086413d8b4c813703345c180c515b209d45b9809b16c206ac128867d0e0619d404d805100ca353a13ac29d04e90ab60308bb5172600540308bc5084601cc028817f0536028c32587130cc219ec1568dd916e6158c19d8a9904a200140a042ad802a01845e2842300e605fc028829b0146192c389867b16c20ab45b98563067606ac12842ad80c22d8400a8bc5084601cc0bf80510536028c1568b83041e0c442c182bf015602fc22683ff06cd0f8e2af86fa86cf108c051864b0e261aac2bc83ef001226ca15fcb83041e01f40288605057e0972188c07d0536181415a825f04b60afe0d289b2855b01f432587130c4a1924388863f00c201cc0288605053a09d412c825d15b2097c0d2802d052b0c4404383e3027304e40054061802a0ab40308593057e1d3c0308015055a164c15f8b97052a01fc6f7818100e6014405186490e2218fc3978b79140a0d9a4fdc26514051cbe156859300020e1614f8628857f0604039872f053e0afc397829f07091cbe4fd872f070b18646f7829300a2028c32487110c7e2e1c03f8385140b09942158a039bf60c424fdc0c50c320e123a7c0c506cd18a603f86288e5f01fc00086298856038c240c48107f9018603085931bb22da22c9c015055a13b62db8433026f16fc29f406180c202fc09b42bf99f21d6a09bc015055a10cc03f83fd071e1864038c071175d01861568061057e376409b84f31b29018603f80010c0a030c062806104ba006469442bf802a07cc1568def030201cc02880a30c921c4431f8619057d0c46016808a857f01fc039860516ee) (q (ReplayFast.packedGroup 6 0x196c2148b7d1a7219f40928b671bba2c345c1442981da2de40bf801500e60eec0318ddd028e05141e683c901ca03a40aa8b8116f62ba4026847302250dfe30c8b6086e70dfc092c00109f2124c23f812483d306ac1f7419b96f20dfc5c340ed802a0004155819b00ba376414f80ed083a07a4214833d06e62e5c07180c10af61e121b9cdef002a0004302866906760e2c3b9829483d3107414f83bb0c520ab469e40ed81da04e60bf8a8d0a160602076c0ed03360a7c6ec805d05560054039800100a20e1419e81e901461934381865b0d3a0dcc09c85648d3b2e5c07186290d3a030209cc605027115966c58b76870b10bc21881ed046218643344231885a2e2a0f6c431085a2eba077c42d16d903b60cd829f1bb20054039800100a203b46dc85610146192c32687130e061aac35080ef03da026c27a8385153206ca0f6c07300a2066c6ec829f01da36e42b080a300ba00540008605046204e619d8773027103b60cd8dd900e6014407684310ac2028c32587130d5610c40cd8dd9085e026a076c19b053e376400a80730002014421885610146192c38986ab01da03be5b48b970c520d9c5c640ed80e60144051864b0e2619ec33080150c0a08c419d8a070792051c0a286190c2e2e9400280ef01da2a74279824b03da0d8c2b286fa84631864118469d857e2e321b9c29f1bb2017400a80010c0a19a427c8373070a1a7419d8a070ee6158c14a8ba68d3b11fc0288b6d0926342c57f46698c0a2eac5b98bc508660cec6a48bb4813700540398bc516e6026c5da8367870e37820c0c17f03022e4a10dcd1f0145066e0cd821b083a0ab4338811b1689086e0cd80730002014410d8b93070610bc0bb82ad09f207cc08d847f01462e2c3268d3f0e062c0c32d8b2a8437066c0718a97002a01cc00080510c0a060410d82ad03e62e5c051864b0e261aac08d8b8b00be10cc5c682bf01820a746b68b68857f01f465c8784843716fc2db842d086214fa0cdc0150002170c2db819b04360afc1b38b370717107400084f51a7a13cc2838b9907a62ea21b3c41d000213d41dd8d3d04a313cc1b3421b843637bc5e2842708460e2c09f421b883a0ab20cdc17f00e60144128869d057e07cc051864d0e061a8432d821b016e06bc128869d02fe01cc0288001002a0afc0f980a30c9a1c0c350865b043602dc32487110cd218dc27a84fb0b8616dc285819b166f34fc18f866a83372cdc0cd848b02aa05645a48d6315a9086e00084f504360dca34ec5bf0b6e10e421e853e84a32d2c156825116960ab40f980150c0a280c1dd84330d3a2d3419d836b140d2d3602f8001151f18645b980e3151d1a760bf807300a2028c32587130d5619ec33080150c0a08c467580e3067606ac34e83ed0ee6051412583ff010a055412f809715b92d2e218811b085a04fa59ac3bb0a7d2c360d58a07028a051c12585650c2e03bc0768b0c960b1a7c38986aa951f01f414e80c087f301fc1fc425196c218645b241b195a209d45b4402d82fe00540398007070e051c19d8310802b005401681b101960e0a0d8c1b104a23764547802d17162de42198533053219c458241b184a2005400081b1026a1834302850b01c62a4403c873d02de04ec3984b2b81d637d2128c2510aee2a3c0168b8b165610cc3384251805a2e5c00a802d0362000427c84f5055a2a3c27d847f00e62d5c5c58b79070610cc69f867d1b2605dc5c68b0316d22c141f480eb035637d432c865d0e221bac334867f033604ec1284b2b83e62c165478015000206c427c847f005a01cc0288b8b1a7e2c0c075817d15e3028c6908120851316fc2db828900752a3e00a8001036213d401683cd0a0e2e42546c17716650e0e2858b32816f000427a80b707060e1c0d9824780fe0ff205bc427000213e423f80b6805b005400085c30b6e181401680c3019603340628a050e5e0cec5478079151a10bc5488d6f0a162ce459b8b2d00be34fc123831f15ee2cfc571c30f15a7158c4dc4a8d802a00b406580c5151e01e40668a05018600040d88a8d1523017414f80c0951f142c5634a8d877616fc2db83130a7d28162858b308e5f142c5978275158d18b65bb827515b90c4e2df85b7062506a6330867b0d5606a208dc3bb140500b600a8001005a0cec08d84330e5e28141c2862c940b01fc00a843507fa10cc000801b048604d4306860b0c0a13b41238b7d1ade0204132850b05062cdc0b781591099280e2df85b70a7d1cbe00a811b0cab01fc21a83fd071e00041b384f48b230f341e48b9c86cf0f341e485071739046e016833b02fe0054039800100a2046c20e84f908fe06b41b38ba700be34fc58480eb0242197432d86eb0e0619fc33181410b22142c59c815906f62b5c5bf8079053e0a522c8cb09083a0a4c00085c30b6e18145ae831f03560c3c128876d0c7615ec1078bb9048e2dfa1b3c02d02360cec1f48654848f16fc2db82a10b020a5412341ad8002107427a841f0365046e016829302fe0054039800100a2028c325864d0e261c0c330867b0d56196c08d836703522e9c69f8439035a2c221b3c11b005a0a4c039817f00a2028c32687030cb60054127837306ce0a9c2c085910a56142c6a943738002093c27c847f00a2342c1b94591853e36e21b3c0150002093c27c847f005a0a4c039817f00a2028c32687030cb6) (ReplayFast.packedGroup 6 0x376407681ed01de158c314842d174d03b605f80b91b76376409f81e70c0a02cc00081530046170c2df85b7077603b209fc0051b5a000459486291b3d019621780bf000218a400280071b7607cc05f80b31b5a0004302813f03ce054c01180e504ba019406580c51c0a027c2b18b391a222b5a09fc41d017e02cc0028dad0c0a2ca458a8b211b3e01dc139827504ba2c4c56281a5018a2b2209cc6190c89019620e80051b5a0144032807501461934381865b024a158c5ae80a1161104960288b0f01422d92032c41d017e02cc028806516a62bfc03b830f014634846c240ed8a6a08b4074c3191b7d030e0c18b0f161202de2b18afe81430c3c08f409f967e344456e409b852e2d4a04bc07b1a0a054c00b80f30182035406f8172802b0014000860516362da403d801480cb0014000860516422dbc00acd4302a5001e0c181871616079c5924005800a033406580070136025c0008015000e16fc2db809f00ba0a7c31480b7172e1a745c6842d0ac6019405088da816f025c19d8001002a001400380c3013e18143b98a91085a16fc2db8065118202861168534813f025c0008015000a033406280070196030c2df85b70c0a0c445688b9700f233e45c68563140e1e0c19b8a03085a030403288db056e0ae449a8a7507021a6429b869b0a821be46394097800a033400380cb012e026e502819a812f00140628007019618b439781b1012e37646da4097800a0314065872f000e18b40008097023604fc02f8a8e812f001c044c5bf0b6e10b429f400788620ab400280cd002a2de4335800108620ab400280cd000e2de419d8605002a030c3ad80790ee203041538dca80cb0194002400996fe10845c14005800a03b400a8605001202246f7802d012e0cec503857b0061025e00280891bde19c45cb8b930866109c1c5408980120014000808900ba14cc153828b012e2e2c20f8b8c812f10742c0800105160054302833b03d6281c3b983e10182111c4fc408981120024002809f014210740008051012e0c446768b5717262e2c10784f9092611fc58180eb1bea197437586771a9d025e0448009000a1074000841f084a025c5c98b8d04a213d204bc005084a107c07680150676025c32a81ac812f090c3058605176a33e41418ad904ca242a044c005083a03b40008089054e0cf4145841f16fd02260768b79000a005400085c30b6e02245be8d3908422cdc5c14089800a03b420f842516fe19545c14009800a03b40048def005a01c421384230c8a142c1c58d2508660dec5c64071972e00c65e2850b06f62cfa016cd3b170d002600280ed000200245b4802d1b1a0f74210855f16e500b621282c300622dca004c41d0cf9001e33e8b66800b02dc076801500e600040288139005a376414c80a30c961c4c330867b0d5602240928071000a2e5c5c58433171a0afc2b18de107e2001c00483ff028609340aa825f04ca2b4406b8096800b0e1414c813900e6181419d8a070ee6051c0a2800501d203ac0aa824b04be09941308d6f0462345c30c85630cd234fc5d34071824a022409c807300a202dc076802d1bb20a64051864b0e261aac32487110c7e00540388b9706ce2e3403f8cf9085627ec5684071824a022409c807300a202dc076802d1bb20a64051864d0e061a8432587130d5619ec33080150002181419d8773028e0514003800501d20554125825f04ca09840d782310c3201c404d423195e62b745a8804b06e506be302801506761dcc03980ad085e10ac04d8de50c320244579804b16a1049605b802d1bb20ddc5b44089827201cc02880b701da00b46ec82990146192c389867b0cc2349c31c82a700ba005403980010c0a0cec3b98147000a092c1328431018214ac06b8adb0a660f3c56a402d827202dc0398051005a07cc051864b0c9a1c4c38186610cf619d414d808908520054121838503e604e403986050676281c0a38005049609946b781251afe2d92044c29b027201cc028802d03e602dc0768015000206bc5c5823116ae2da42198089041e2e34055807d0146192c38986ab0c0a26cc0d2800904b60fb412f83ff056a160c22641af853604e40398051005a07cc051864d0e06196c2798b65035e0dfa279c13900e6014401681f3016e0054107821b060619aa214c65116ad0dce06b8090853716dc01685bf166900b609c80ed00e600b41b98e01053607a45ab429b80e60144051864b0e2619ec33080b701da0054302833b0ee6051c0a2800502aa092c12f826504c20fbc14d4373886203b400083110cfa2da2188c0150513170c2db83170cd500b601680ed1c0202dc00a807300a21814051864b0e26198433d828916ae0cec3b98147028a00140aa824b04be0994130829b959635945a042898c9a1c0c33a812580a21942016c3bb002a01cc028843100c60a245b4817f0146192c1e783c90e262dd45b586610d56163c279802d0b020c4405583ed07fe113205bc0ed002a01cc0288b7902fe04945c3829b0146192c32687130e06198433d86ab0cb602dc5be8d3906e6376467f8b6686e710b45bc8b8702fe0dcc5aa40b781da2de40bf807300a204945c3829b0146193438186a1170e066c21780b6824b03b42188125054e0cf42c0858f1a390496076843116f205fc54a801500e6000402886050b262d54051864b0c9a1c4c38186610cf6))) (q (q (ReplayFast.packedGroup 6 0x10cc1ee8005005e34e458f8b5b019a079c0c3402f8006002603f80010c0a00240a98025012d0026002842b1b92091a001c0051b5a00240018dd901da079c061800900063764076860500f600040a980f301ca009401180150196079c0028dad1b6600ec028803119d62e9c5848aef16de00bc03a8d1500ba0144324864d0e221c0c31b865b00ce048408f820708fe0c0c03840318012000c6ec80ed0c0a01ec000815301e603940128023002a032c0f380051b5a03bc6d9803b00a201dc01980a30842108c0184033800a36b46ec80b700ba0144324864d0e221c0c31b865b0066158c5b68ae71b0a00bc18180670242081c23f8071840a02fc1e140338c921c4431b805115e62ebc0178067044214bc5e340038076002400a800503e600cc0f38147002a002401d81f30066032c0f38003028a34e2001c00903e6005401d803303ce170c2db831f018a000c0168421084601c2001c2d504be01dc302807b0002054c0728d0502aa032c0f380510146192432687110e0618fc31b865b0142000c57280871596019c13b8216800701dc02880a30c9a1c0c33a86490e2218fc12f80051b5a083c33589b303ea0f9c00181a7061e022c57c8277158502860288b0101422d52062c60500f600040a980e503ce03140924033800a000459480ed16322c8458f8b1500ee108c0198183000e34fc57a4033841e0334002805101461924388863700662bd4187821a8067083c0668005006603c46878ae08067017c03e800500a2122c0338b13005600cc0db8029071a2c7201dc009002a00146d6803b1bb203b40f380cb018603b40008db3077634f408d81230366325a091c60500f600040a980e503ce36cc0028dad00a201dc05b80a30c9a1c0c32d842f100213e208dc0ed0c0a01ec000815301ca079c1dd8d3d000a36b4028811b00ee028c32687030cb602dc09185630cde0482091c0511c0e2dca05bc0b7161d046e0288b6f16122ed403a848515e103be5bf8b670ac62e1a01dc11b001300140008605086200ec004805d054e14cc58f807b1a0a054c06080f30245002601d8431002a001407781e70012051e0c1817b000e142c57b4009802a10c401d80ef00f6079c0008d05019618140a9801701e6066c15280e50b26014400484f908fe051c5a98afd16ba01d4090865d0dd6193c0d680a2828f10c4000800909f211fc00a803b01de01ec0f38d05019618140a9801701e6066c15280e50b2601440d2820f028e353c03a81ab0cf20fbc364865f035a2c241878126835b170c2db831f000a36b41f4866a834b00546f38b011a66084c31d4009802a10c401d80ef00f6000468280cb0c0a054c00b80f303360a942c9805100122d545a98b5b15ca2d8403a8d090a52028c5b186490442188a004c015086200ec077807b03ce000468280cb0c0a054c00b80f303360a942c98009041e051c0d2874f161106960d5807500a20fbc6a784210cf22c2c364830f0c79002600a8b7f00ee00220cdc001024603020c3c777160d048e3068122828f1d3c57f400996ce00240f440ef8b2600140008b1916422c7c58a80cd041e03bc27c849315ea060c3a740ef800a000433e8b17035601dc58c80cd000e2c9433683ee807710c4000860d0c0a03bc03d8d0502a6005c079803b054e0304091c0e101ae05ca01dc431077603bc0f38143002a032c2c9803b054a048c5bf814596ba1ddc5844143800a00042db85c1030605ec0038af709f213d409fc5090931032e00080cb019a35043ad4123870e107c03b85930c0a01ec000815301ca079c02880a30c92192c32687110e261c0c31b86250cb619d4091813f15fa35dc090413f8c0a01ec000815301e603940f380510356002c0178ae915be083c1878cf68247181403d800102a603cc5b38ae71a1e2d4a077c431000a2c84077852b164d03be00a80051632000407784f5079a141c59140ef800a2c54107803b054a2c5c0d5841f00ee0a3c0668051000e26ca01dc3bb0b7e16dc01d40659c020a645b34015800a36b400086051b76019458d8b9700f6054c01280150ac6027e5c6809788560ff200ac065002a0a745b440659b760004032809f1bb20a7c04b813e813f019400280010c0a050c04f807f08660ff458f802502a5027e0a18dbb03e601940028dad0002014430280ef00f6079c0a9809701ca0a7404f84f908fe04940a2856316ba2c240d5830f1bc6048a0a2c1e716de2bfc0c180c4824b01445878b7716ca060c18781ab1bc6049204fc29d000a001c04f8139018b181403d800102a603940f380051b5a014403b84230ac62d4c57f830f023e1974375864f0146032c0628b2f1a222b3204fc005000e181403d800102a603940f3805116ee2f1409280751bde1974375864f013e028a077c00500022c7c59480ed00be01f414e829501dd050e0328005000205140328001028613e423f84f5077636ec0f985b70b82051c0f38d8e828f0eec69e800500a22c5459080ed070e09cc1de8b130d4a069c10586c90cf207c20a1c065000a00040a1814580fe0ff4012838f19ca37020a1cdbb077607cc03280051b5a000469e8143012e0a74702807506d6181403d800102a603940f38005000e2c3c3378b65061e35e404fc0cb018a027a0a1c005165203be30c8b24812f1834302809681db00146f44065800a36b400080bf00ca) (ReplayFast.packedGroup 6 0x32ac0c68001193619aa04dc003002a01f4152860504ba06dc00c8011019a02a405e858101ca00dc04d80eb847201b2072c019002200040358aae819b182c03e82a50c0a096412e81b7050e006407280cd006d03960008aaf019b03446cb40cb832a2dfa04dc55700d90056001801500630ddc5bf40158006026c28580310196005401d850b0002326c14440158676000c2c9817f00e6182c3028283002a0994064890b0eb2243c26483e916c2028c0d586808197142c04440318a1600c2062c37b1659026e1bb8003012d01c602a817f00e6182c302828300ce0cec0d5809700e20dec56382650192243c12583e90d0d00de0008036812f0de459840758006022403a82888113001c5c1407589920dec59d40718c0a242c1bd8265158d019e5b3837b165d01460008aaf006f0dec5534031800e2dca00acad9000f132414440038002181400180af017602a405e8175002a2c6c5908aa5162a01dc02a82971b7637a4594827304ea096412e842316262b1412f8011006e00c400380c719562c42018c001154a0ffc64c82bd0899005600180bb015e00042df85b70c0a00545588dbb006201c45b44031802a36ec5cb800316ae2e340008ab101360eec05480b50b8616fc2db856300620c7c5818051031a05a4033860d15a205bc0ac830910d9014658183890612278a018c001156202a42df85b70316064c02880b6805f00440364015800602ec05780010b8616fc2db86051b76005455b8b5d005e0c7c584830f00622dbc038c07104b900c65dc85bf0b6e181419d89b90af226ec2cc8536805f36ec00a8bb9012e000a00acdbb03e6000c05d80af0c1a170c2df85b70c0a022418f8015031a00bc139827504ba05bc038807300022aac5518abf154e2aa454f8055061e108c01b8159018e21b46b083e710d500be0018015031a170c2db8089063e36ec05480b5005e33ec2e185b7063e18340b78031067601d4061c5631b4901d63028b65167e2b74587830f02b221a2018c60516ee2a4c5a98acd15fe2cbc187815910d621a4018886c802b170c2db8089063e36ec04d83bb000602ec05785bf0c0a01d412e801500e301c429b40759c0a0cec03a80c2811336ec04d83bb000602a405d80af0c0a062c0c980151ab60314008803d04ba0222062c0a9016a01aa044c6051c0a0cec06286690c3221dc0448b3e818b181426483df16762b642b1815910f9030e30289b9136a158c1ef409f8c0a26e44da83e7135d026e2db8003017a0c4c09b409783262a6a045c33b15a500be0008aad0676025a001c605000601f414e825d003200bc061407181b60064008809a805f038c21680c08057038c21780c0802b000455f80098c322aea003cd5f0115000e2df85b70012000c6f4817f02fa06040178b028007005458d8183000e000c57a401582fe05f40c08b03000734fc00140098012346400085c30b6e005418f8dbb1bd201c4061802b15622e345ab8b971606036c2b18309013d02de0008ab10776017c1c4806d007e00f46ab8ac1112d027e075805500022ac41dd805f0c0a26e44f1813b071221b421c84f91aae11fc093865d0dd619dc67b820700d900ae004802b16ba2c245dc8055035603ac1878619176a07dc21c84f90cf211fc364865f024d00ae2e185b7063e00241dd833b012e036c0158083860a027a03ac0830cd2186403a40838992189c1878b6080570cec302876b0eda26d44dc83e9099202dc2b183eb01d62d945e2824f035613e423f8061024e197432d86eb0e0618ac33f86630016092c0a0802b0106097c0aa809115b9030e6dd8a0281430db4434409f860e2bf204dc23500d9025e000860515562a8c5718abe80e336ec6f48015001200045568b6916de2d4c57f8b7700b2036c02a80eb061e108c5018db5087213e423f8061024e197437586770a162cbc0638acd007a01b465082071686069c0f74067807a01b4028c2350a6d00c619c8333099618541f14015806236ec6f4806701b601440188dbb1bd201c45018d3f0776019c06d805b0012025c5c68b3307122e5c15f85630182356c00a889702b22b4204bcd3f077637a468c809702720cec69f80db00b6181421185630eea281c3bc84c90352030459d87130c96028c063801515b1025e19d8d3f0776036c02d8605167e0f7c3b980c11ab6005443b808982b22b7203ac30516c901c66dd808880cf00042df85b70c0a2ac455b8abf0676158c503802f193501466ad8cac807700f465540319b7616fc2db8aed005f34fc29f4015807a036c02d8d5b00da0adc6ae400980120a4c1488b568013026c5b440058dd6195a001c43d0625000600280010c0a000c58d807b02a6009404f80050006368c58d860500f600040a980e5002e008c00a80cb1b4236b403b800916ae37645b480650ac62e5c1538033005e014401880a28067107c6d5403180a2192432687110e0618dc32d8d1300cd002600280031b460024017c18502f20e0c5c94009802a000c5bc80051b462c6c302807b0002054c0798aeb0196343c31b87110cb21924146807701ca01440518121083a108423f84f91725000e0008003005e00c4219807f07ba00140008605001233ac58f8153004a0ff421a81388063017421b82a7027900be0018433000a00040178007086a13e41238143071e079c2468591163d00be00a85930006)) (q (ReplayFast.packedGroup 6 0x5c00a8da315622de45688aeb00a603640648035003237645b4856304ca2e5c04382a70a6600cc32180c117161c0c21e86a11a8e2e4a00cc003005e0624688801515a234140b28aeb006a04d46d18053000e2de40008ab10c0a01ec0a9802302aa01dc2db85bf16ae0c24106801900762da416a825d1b9e0a94119853680770a340648cf704ca191a00cc01500060004558860500f600bc0c48054802b00bc00181891a22170c2db81e70632001c305801500323764141803b00a20184113826d060e1814031c36911f901860018007005e062400a860500f601560a9800f1931014600181e7000e00bc0c481350b8616dc18c80390032376400a80d90c0a01ec0a9801701de0a9c6cb403b86ee2c0200cc0030b8616dc0f38319000e00bc00a81891a221834305808300320182017c0071b62001c1bb8096803301d420d401580ee0624682816502aa34440f38001155e2a8c6c18a9f15420a3c0298183006a005404386410e26192c05184210a162aea00ac00104be099416a8aac800f000c09a800700320d0c11580148033001c02e800303ce01ec2e185b70c0a00640c48153004603a200cc0071bb2017400181e7026a170c2db860b0632053c01c8ce91b7e0a1400a801101aa01b200ac0071bb20052003c00303ce170c2db831f000e04d401c818900f618140a9802300320054007801701be01aa00cc6051b9900560008ab7155a158c6dd8abe800f000c0f381350b8616dc18f80390002001c5588b8d002a08d400c82d5053a0af46d3401996d2158c6dd8b96802b000400c8ab0800f000c0f385c30b6e0c7c00380db002a32a200cc01501b601a200ac03f00f618343028dbc801301046504007826a00e403d80010c0a2adc6dd8abf0ac62ab414e825d004633940c880088007001c3298007000637646dd8de8800f000c6ec80010b5e170c2db860b000e00545588b8d16d200645bc802f045e089c2fe8b4705020bec130803b0992142c5c9403b91e20cb449c402f802a000c003801916f237645b48b8d00022ac402e85c30b6e182c0398319005e2e5c2b1803b168e0a041308215116900ee000803b156100be0008ab101b20174153802f0409006600080631561005600380030b5e16dc02a80650032019c11782270bfa00c428585c30b5e0bec19d83771706132400a401980ca0cec02a80070006376402e85c30b6e019c039831900a20ddc00c4073995a355c67340518b8616dc18c866b0a56142c0188605099201445c18d9b117d019e02a800106ee2aba032c0031bb201541bb8b6680ab000c0038dbb00aa018e11580df00ba01ba02ac001157e142c0164051860e189a01dc05d1a5900563028a09065a257a003c0031bb2346402e80010c16001c00a8ab1171a2de45b4803b172e158c06e805100da00fc020803d1aae0a041368ac110ad01465cb8dd916d22de40008ab10c1608bc113859b172a2d1c140858504c2251201dcb791666033c0bb80011562376403282a70a6600cc5c58057086216042c1858f172a0f1c5c480431932081c113809c802b001c00a80ca805706d40f040158006001c0288dd900ba019c19d8c930c1a182c302803f007a355c0218ac1083621dc43e83e710e1001e001805d000216fc2db829f000e36ec00a802b156100566dd800700060a7c02e80010b7e16dc00a8ab7005708ac02a8b4f0055005600180071b760054115829f00ba015401d85990055015621780db0c1a182c036800d002600f40218295191e106c277844a807716fc2db85348057036c115829f058d00566ec8561053e01740008605157e2ab4211856306761de450381a90e261a7c374802b03262a8c00a8ab5007600046ec8aad0676158c2978abd00aa07fc06140558c0a28544618547141d00562118387002a00ee2c1857c802b18143ba8001077a120c64e85071571001e0018dd91a3201740008181000e2ac45c68b6916662e4c11580db084213246dd8b970ac2158c3c080b717160d9c35587130c96028c0638d0715a1001e6dd8df90c320de459f4003800e000c3294007800600040038ab1171a01cc01d818d002900ee01d8001156203642d785c3172613246ba8c9f1a6a2d1c17d8aeb05e61f7201dc03b031a000400a8ab08077000455880d900b22de43028181172600ec5b4807d054a018c12e8529002206dc075403b96ae00045588055019200ec568405583560834210828d00aa376a03ac043192901ce00380031b6101c62f186fa802b036402c8d590339001e003850b002901861b4809e806f132c37d4015802a0d940018377011100b60008008800f000c0658007015202ec0578003002a181403a8193005a097401b8377166100de1bd80e4805b170c2db831f0c0a00641bd8b2d165e2cfc57b830f011500660778da4800f000c0658003002a00641bb859300022abc5aa8b31005a001c5c1816700aa05fc0398acf018e028c32687030d4200dc05f84f908fe01845808d3f1a9900de03e860b0c0a343412c4019800600542df85b70552006403a803700b201c403c80d1018210e429f40718006005400c80c50006164c03840198b2618140778b5516ce37740168b870eea281c1b681a90e2619cc6c340158006182c302801500fa0a9412c825d003206dc143809b01a6365c00a807d054a181412e809b0022170c2db818b063e) (ReplayFast.packedGroup 6 0xa5a1e9c24918e10f4631985f6828f051c1ec43cb87960f445f643cf879e317c1eb8c60879f0f4c1ea8c66879b0f241e783cd18c50f165fa83c517e117ee2b886108b5f17142dc84988a7b176c6464147828e1c3a29cc53d0b7214e22d5c4dd052d165e0e7818c8b2b0c9c39945938bc235aa05cc4550335029e23a85930172029c2aa844e8383070430f45938b221ce43a1849d06da334c0e0c1c10e5916462f580c28b171384089458389920a422bec0ef0af70b7c074456b8f3e0cb43c941bf837e047a2b2c39d0b9515862ed8ca68abf04cc0a285668a4b0514362452381aa0c7a290c7e10f3203fc40b451f8c0a1842287c45b0be2172a285c45d076914261d484f38a2e061a26ac3a70a92061a1c1c4e7070616942d1856719ea186a1c1c4e7070611f2265c5dd0bed13262558545091b0ea416a44658b4a11940d6448b8be2125218ac5790a2e0c542b3448385ba041c090447d89ce133223dc573011e0a0a23cc17f0de111de60a8309187911d62f38ccc88cf174c168846688db1554061446b8bce030a17dc4b705f511a663c861c88cf0dbc1f9444b8756061a098c1310863053c0cd442f81fa05c2214c4d709660a5a213c26904c23002132cbff04ca30a2212c4250392073c3a844258e9a072c3b244238a2e0612210c3e70999107e22b81a4861f09241f38c3f181a0c3c61842178a2e09241f3856c82d701e400e800d00f6085c0b5441d826618c42c3441784920d142b483fd828a1a421fdc6f302650fce1aa81c487e304cc0b0c6310b1505760eb828482af05840ab8c0702ba2ff20b0c161182d0fbe0a781a487db139c26743eb9832306c0ac8c0287d3007405780de87cb02cc052844e87c7115c144871a87c30bf40cd4161980a05845fd415782ae05645fc41c5849207d20e1c1c3038a172a1c3cc6f094e139403bc6c10d9613fa02bc41f070e015c582807687bf00941c88c750225093626d84b308b609321e1c51703590ef62c486310e190ee66d484ce8767012c08a4399809e00a21c8c5190bde172a1c5c0ad015616021c4c569070b090c04f438382a21cb436281450af2159c164c5a10c350b0616480ab05810dfe124857918890dee16f809e86e71384047817286d70d744394307860e302a1b3c455093e06921a5c45506950d9622a849f09d21a240d2434d82a61cb21a5c49f048a069435b8728869316f4063434389ae184219ec4d701950ce62bc861c82f705ec3654337828a0a5218ec5bb19990c560c3831382fe1b8a188c1c719750c0e1d9801307710c0609986310b190bfe06b809485fb053c09b42fb8bd2333217bc2d9069d0b5635a86d5030e16940cd42c389d6135215fc2d9024109ce0478272856b0b6406342ad8e2a04f42b542a98be20c6214dc133053305142b6429788b6039214ac5790ad50a4e07485b50c210a4636584fc851f139c268428d88ae0a2e36182898d6e06920b4c169027109f60eb821284ef04f438a4275895a069407e827382e6065c281426d821a048212fc715059e35cc1a2425d82861b1212dc2d9013d0966167834484af06dc0764251821a0312127c5170ad9093608680e48497115c269423589b605ca118c573083508ae26e8ce28443137c308421b87320e5c2e54217822a137c0b7421385ae32ea107c0e307c906ee0dd81aa8327064c06f420b8b2e184208cc113023203d465d420581b632a20fbc1eb076d07d631a833e83e70b3c19f41f18b2a18420dcc1b903c1002e2eb8610800b001400541ef996206b207dc02301f6031c0f241ed871a0eda0f5c3930722172a0f4c27d0c21079e391861a8383054c27e4041808232a20d9c5f1062d06c618a85bd063906be01f8ca8835b1744291405780ae0ef20d5c5d505ed06a62e9846c834f174c23541a58ba611a203bc07707e5066e2e98466832b0d6c636418d8ba214920c3c5d10a3d06162e8852083071c2c37e41818e161af20bfc70b0dad05f638c86ac82f71c6433241798d361a520bbc69b0d1505d634d868482d31a6c33341538da21b3a0a8c6d10d8d053e36886ba829b1b4435841478da21aa20a2c6f50dc9050e37a86ae82831bd436c413d8e4a1b7a09cc7210c1104de38f860882671c7430441318e0216aa068c6ff0b55002e315800a807b034401e8068825f01746df412d89be3342093c5e90381049603e8cbe8247017c647409980f2026204ac079012904862ed82fe823f0174102411b80fe0fea077c07d04b903b603e825681d701f412d40e98c0a0d2a072c5d908ed037e02d812c80df016c099405980b201ba049c0790125024603c809081b3016c09840d580b604ba067c5d908f903362ec84788197176423a40c98bb211ea063c5db05f903162ed83008187175c2fe40b78bae1802051c6050699027e3028348813b01ec0a6409b80f6054204bc05f0785022e0008d808113179c2fd40878bb632da041c001157d01d60008aba80e7000455c406d80022ad2035c0011565019e0008aae80cb0004556406180022aaa02ac0011551014e0008aa680a30004551403b80022a7a01cc001154900d60008ab08067000455e4031831600be02d8d0080331bd43414017882e143a00ac0e10899001e27489288007001c00180311719000e00181350b8616dc0f383190072001c03d80010c0a01dc01781891a2234140a9815502ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc2758891092a12740d282f50ccd0cde12183370afa1a541b0888a8afb090c34888a71132177428b84570ada1b8c373818302a20b34125886f026a15f2348c36101fe196c2808a7108ae06940a7870f0996150429a4653886e1602280c49d094612543484337915e0d8434d42eb903216cc1758501066e22942a186530cff19fc2654653893a128c24a888e866f16cc1b08653066e1c52329c699093a128c24a8a548a0329dc456845706c203fc38d87150d6e1afc0d284cd093a13ac24a8a6285d729d43648a8b08ae0bac0d286b3066f1afc34f42eb893a128c24a8a60855b0a342d982eb055a0cdc4c0898312fa0f8e2808294866f16cc1f1833710ce218432985018a8615e437443378b660cdc28082950dce054434fc6f9049514064c9870b093a128c24a8984866f266422b82950dc61b9c35b8151049613340af84eb034a0cdc4c743e3932e21944d284570a2e15b437186e70d6e054412584cd02be13ac0d2898d066f127424a42eb9356268c4d4899510c625fc2ee854308ae0bac34f85f70e0e1ad4360870285d71274251849513150a3636f85d507c61af42ea828d066e0d84451889d1142224c14a85dd0a2e115c37182eb03050a3614685010d6212b41c186fc8e031b8c178c6b705e2069237ec70b11291ac61c1889a8a0317541b080ff0d360a6c38d84ad05131694144428d851a1ac4453428d8baa0d8407f869b0cb612b41468a7087c717541f18a4d1486293c51e8889148e0d842a187150cf61afc24e84a708fa28dc19284530916274a1f1c8350dfa0f8c44b88ad0a0222921f1c5d506c203fc37f84ad07c61a6634c8a6e8dff1bc453b46fd94ea1b24545828b8d5e115c256828a8dbf1bf436f87df0dfe1c04256870b0706264a385c5170a8615b4371870909951c0e125815f03491c061c189988dff265c4d286898d121aba37ec9ab134626a44ca899d12fe14062ee84ad0a86140237cc13501d11bd6255828d851a1aba379c3a901fe115c17e81a68de33224357452188561482375c2cb01d11ba637086e58dde161a36fc9790db326041c1897a8d7b1a541b086bd11091ac62ea85170cb615b41b086e70d62226236bc49d19b11b461d4818c8a4301dc2eb86050c22136420785210ab21b1a32ac5e70a6914861238013073a0e6c32a82550866078c29082868d9f0d6434a46c9915603fc52645218bae18142f3853f0b960b7c09742f58baa148417a865a8d8f030c30185e909791af64418383111501de22080768d770cac47245018bee115c28046b182a21abe22b847c8d5b3314265446388c6172a342c4570d0a092a355c995133a26ac22b84ad08fa1a16663819a8cff0ea416a87068cb3013c1db407780ee10241494501998a11f21c3c5e70b950d1e0bf850880ef04d4302834700ee1754222824307ba05ec1ac865b0cfe0e1c5338a7f113a092c22b84af01fe0a2a1c3c359095619620bdc409001501de1a381350c0a11141ee8409001605ec51e88891486293c0cc84e7051e12c403b417b8d0a0d64255817b0cad0d1e2228247004a02740c4818f068e04d41c7839d07361814219824307ba1404204800b0d0e1aac2e581f1070e217442f886710c2139c2a48c650752216a1c3c35d070e196c2f8899313362554273819906da3072355c6870b5a126c25d838710be218442d84ab07522e6a1c3c35d0cb6264c4cd89a7131206641c346a9866222f2280c44507ba25fc4ca8863133a092c36086cb03321402344c51705330a6436242938c0a0a4a156c65b0d120ab2352c3a919791a8624e8ccc83eb21f416781f48d3f26a44d1862f0a8619c234ec57918f51a6e32d827715111a662a1867a8d2b196c13b8a488d23196c13b8a5e8d170c844fa46898af2269212fc5d504be27fa343c5cf0ba6260a19bc65b02660cdc53e4685865a2a02341c35306c221e2340c4a110410f660cc83d88cff0cb4525467d86a60d8443e467b8c5e19e638384ca868b21941ab896682f304e40998179028a0d1233bc8cd065e292a189c313030919d60bf86728cb305ec32c467387520f0a338c7070bed19be2e8865a8cdb151428441638332058a0bdc0ff0332140c0bd81628cd706f415180ee8cd3207425388108ccf145c2b686e302fe0ea40d6466192c2266c42f8661133919961a9836110e5198e4be885b12ba25fc330c5d10a2e0d5c14d465f8fce197619487d28cb7145c14d4659865a22a232bc32d1159195615285808ca70a5443243458ada169c28b834512c519464b1835710c1127e256849f131d193e4b2835710c5109e433835712d109de13b8294882f12b43f340fb81e203ea132c42704c90f3e1aa8416835f03740d743cd879a0f3a1c1c5790705143e2ec850e85871164161464d83160352325c36d19a500060008cae8c93181404d80251a0602f4323c24700051916009811a886b10d41fc464385be0c5a177c2ef030919062ac846a8c7f1504061463d874e061a31dc5c70a7518e616c80e886d70d441b54637865a1f52319c3ab078518b61b0836311f518ae26b80e48c5315442a788e48c4f0634312c4790b11188e42788550756214230fc1b703c118662e581eb0c2b146c0144609895a337a092c1bd024917ee26d85fa8087010c654460186b20b3437d45fd89ba0322286c45703350f6638b850287af143430843d589be) (q (ReplayFast.packedGroup 6 0x147c2d685b10a691bf624583a90a9212bc329432f865e0d3a379c6fb026a0b2c1a7448b82aa1b7c08a848b06c623d2245c6df0ba60f7424546df88560fe2245c7150d7e264c35784451335093e121824e85130d8407f848b051105de07f81770785198633086da8dbb0b7c1bd85eb024a0c5a36cc4e90c351b3e2f7831a87c3174c1f046c98ba619ce09981410ce51af6321837a8d63251c34f88b48d5b0c943fb46ab875206a42558445127d1a7e2f586908d37174c25785cc8d3317bc2364643824a190a34ac5490a111a4e19089d28d070c844e4440382fe18fc0c243f7859a01c2134c3ab0ba604dc38d865b029a05fc20182690c6506ee07f83610ba60fdc1ee82890d0606ea2b2c39b0ac90a262e989171282251c1d58137029e06a40d3849d08a61154144892c810b06ec0428137029a0c9420183ab06f627b20ddca2b06f606ea245c0ff06c2174c48b8941075604dc192814f120a06a40d3849d0946114c245892c8d07021434146918ab6030a344c63f0abd17d62fa81a48c5b002c3164683826e05341d284028cfb15042844679893a180a33bc17f0c6506ee48b89c9039e0b340dd46678bde190a332c8f706c6174c47b89a312e20eac0428137029a100a290c521130509de196827682ef1b6c36e8177029e06ac2d481a68127035c0494663830e320c2654661829e06a232ac5ef098a1252329c2d50cf1194619089ca8c9f0ca44a546178aaa1952303c49d01110bf617e81a88b9b152433d45b38c0a0b7c1c8452186422752207c32b11bd04560088521081e0a0c14282bd013e028c172811503c51486008852089a304d4268459b92f225344bd898309ce0db46b4457d826a028a1d9c36d0765157e28b8d668a43181430885b5013d140628b855e8883066441944278bda14fa203c4eb09990f8e2f083b389d635aa175c42b048d0a760cc879a83e713a45294115801e004c04e80bd048d01de05e80de802301dc270808f03e60bac1f185ff02e20ecc08a828700220a7407743e38046009407780bf048d0bae05d80bd05d50dce3608290868b1bfc540425f866222da0f9c077003607cc196825e866b0ca44f741f3866a097c2ea824307ba1b3c19a82430c0a138400583dd068a07cc2b68517052a2a221a2c60509c2002c1ee8a7314f20a5437083378dde1514178433584be0bd619682f486670ca44f6425388c200a2073c1a903360bcc232401b80ee094c07384410036091a197c13504950bd627086050016210a0cbc4ff034a065c07e837284bf181412183dd04be1f8c17a832f06661b840f986ef12fa26044c1854305e10cce2b68517052a2692197c99313320f8c4cb42f589c2002a0f9c08f09c20f743738151049604d421581f285e315e42c342938bc60db430e42778652253213ac32912a1097e12982430fc6097c3b080e684bf111427086050016023c1ee825f04e6057c3ef4273934e1a244d0425f8ec6039a0fac95103fe14e20f9c24702e20094009811482f316842fb4117932a045c4bf40e1889e03840b7415f88ae138435786c30d821adc3658274822f26ac270899d095a1abc14586c101fa1b2c13940e789c201fc22084470526052406040d187521aaa03bc43304860f7403b811702f20344332836106a621dc073851710f5039e22b835306c2181c2b686e30dce054426686af09d61a0c43a85b305ea22042ee818305e20b3424e848b10d103460fa834503e605e430380e704860f74331865108ae145c2b686e7028a0544125815f10b20ccc19a80d10af20e0c2ee8b970cc2109c12cc4d90015057e1ee81f3048605e432885170ada1b9c0a8824b0dc61adc22b815f04bd07d60f9817904860f7433186510a2e15b437381510d5e111433041f392be0d5c42e41798cfa193a08bc07704860f740bc811703e607d42ea865b04ee29244538337142107d62ea824307ba196c13b8a7083e701dc0bc80e70cd610cc12183dd03e60964444845710fa0b3c2ea81f506de1c5443686bf099a13ac30b888f0df617c428a853e84b3090c1ee825885eb12dc144c5e90929096612c85d513fe1bcc507425f8752069a12cc13b04b21a4c0a8824b04bd07ce03b81790486281c2ea87151ae60da40f941178baa039c335843304860f7408b865b051214e42ab85550ced0a2608b83dd0486175432d882b01ce19ac21982890a72155c2aa8849065e22a2144c3dd0486175432d80ff066e0f7417a8a1305161114505411784860f74416811713fe222409d82590d26054414784451485045e41680e70cd610cc12183dd05ea045c45682890a8214e2144c445113e0a2435686ae822f0f7407f8337141e11042228407048e2834012801309ce0ea408b8c0885eb155417a43378276092c664825885eb039c2cd829d08560baa177c14f0db505e603b824307ba198c2e987150d7e0bbc32d817912c6264c09d886085df25944ca88630276092a175c0ef004e091a156c9790db225fa146c457095a1abc17886c2851312b441a42558652256203bc52100ee094c21983dd0ca6090c14684d904aa094c30285b30c2217342da85ad0b620ab4175833705121a541b0888d110e0a5428b85430dc605fc17742898b5a173417a828904ee12bc37e84570e020a52144c36101fe140414d82890e350bd62d685cd0d360d8444d88a908ae0a542bc86e31786) (ReplayFast.packedGroup 6 0x1b0c35b850c82a7054c37b404981a601240b8440f947a103c4e9465b8656232a1c4c9d10cb6115c4f042d38dde1bb43708c790c3616841c441018af2178c30d400585a6001408047118c861c3a23ec96b0e2223b2148c3250fe1050e22b83a5028614341f386b50e260a421b9c4e706e611f23a6c45707ce12ac0a1c3a5033610040a186b88e87115c26740d382da05c406980948e67115c63e472f8b460f821f6c45707d91c961ac835b11f51c8e4ca86f104951c8641c84ab10391c7e19587b88cbf199c32f45f5815e17d238ec2b106011c6622a83e08cd31c6425586688e331c7425787188e3b28d42548a448e33128452e457b8af6052438bc0d503611c4e27389948e230d6c357470f86b623aa385c35b11e11c0e1ad88ee8e0314ec29a81fd0b011bfe16c86f5821a031a379c4e909ce2612378c35b11ed1aee4b9899713521aa4357c3e705851aae1ad88b08d0f1a1c3ef46a986b623e2343c4a70fb505ae05280af034205aa33ec14b01d119e6254882085cf24e46e9892e85cb0b9417380288ceb01ec03c81708cdf06840b7407788660fe403b849a8ccf0cb419087fa89a71c5435f8dd309a620941f388068ccb05b40b880d303410bae175841a8cb727844e286578e2a1afc63e4655864a1fca321c3e7070518b62a0846a8c33168c2b484cf0c2f090c2be461386422782304c57907ce32142b382430b4a028c09a8c7c8877116c25a80ca812f14ec29b843b012d17d605d8cc2885f0c844e742c38e2a1afc0998145051e11f409a85a50ada090c0514295852a10bc121857d0585101e22c840685870db44f082c313ad10be2bc85670b421872138c37b0be2190a0d5c5410cf100662ea871b0266330400c81ab04e2020421745cd8ab2180a2d3c541016d166e302802905ca18622a5c5ef0d7906060c086c28a3b037c24d44d18ade002a245c5710a3d06b61af81cf035907ce27381f288630db4122441786da279a207c4e70c950bd62f7851b0b950bb627584e714b9004600886de853717b4261428d86b623ca145cc830bed097e2d4801a80230044123c5d90ade137428f41ad8e36006e660817f0356006c0d641f58bda172a0bdc5cf0b99006e1d080fd0191004636f856f0c0a05ec00d8011149e006c008832d12fd0046665801082bf116448d4011851a006c00885d508660f741ac832d1482291427381370e2a054463c8c6f08fa192c51d84530caa2752008c28d003625ec4bc84e713061a1c1ee897d0dbe0044476835b0cb6166c09b824305be0544268834e8023006c2b88011057a097a08bc32113c504561d480d18a1210c436d408588aa296200dc01b0ade1b7a00dc01b01a21814245401b803603442eb808507ba045408b82d50535045e2e9889f112e218c0fa8856822b03442eb811481db0cb43f140d1851a006c08b83dd05160344076815f150103b60768a7b048e24ea068c0d113450a2e2e98935132a29bc53b8a6906be073c2ee84ad051604dc09982f5029e050417680e708ca147437d440987520f8217ac935132a29dc534835f0bba18220afc5d302be251c1af86fe822f1b7c1ee801b010a102417a81168813195c431434587560f82197c4ab0752066a00dcccb00350b563028c8c853710cc14d41158866147c08a829b87f2046c21b8616822b138408a401b80360a36215870085130d641f0424b88ae0f82123c35f0d3506ee1d582d4832f07fc333417786be18b200dc01b08660f740cb81bb02ed07d61af86f082bf174c0af41bb88ae174c1ac832d0cfa145c280866f0e2a090c35f84cd0496184c379417788660f741ac85d3065a24e433e81cf0a02157c0bb85770a820c8429c81ff13cd065e0cb85d3037623ec4d0835b0de106ee22b85d30bba03b44cd88f30a2e0d6c14d87150df6090c35f82cb065d065e2e989931322266447884ad06b619ec28085410a960ca42bb81f5117503fe1ad813681db174c35784e702a21cb4076813680230454008847a8037021407f86df065a065c451801b08f60af4207419787ba0454008808f08f60a1415e81c70d7605dc35786750d8505de19588dc82bf0a3437840ff87ba1b7c08a80ff1332268422b86af09ce1b0c36086b70d96105c0cb40ff87ba0454008808f08f60af407f815f0d5103fe19888ba81db0dc46704085881205dc2e983dd0cca03fc1b080850be61b7407684450376091c0e7871b0e2a330435f81ab059a27a435789e2848f0f7435541bb848e29ea076c3f9023606ec05f802701d9091e53783dd0de90216332836101fe174c21983dd048e11141fc811b051202fc01380ed010a06ea123c5d3048e0d14145c5d30516073c38d8cc102fe1adc0d585a70b5217d40c24247848e2a1a332c5d307ba265447b866506c6111438a899d0d7e1aba380c44507f11aae49a86f51275122e215825907f10a2e49a828b127510260aa81150dbd091e537828b14f505de24581550dbe0454204844506c203fc2e983dd0e02140438d85770d6e05dc21986ab0856091c30bc39d0c2d1c062e9843307ba19f42158247073a1c6c38a86b7027a185c2bb85670b4a181c0d246fd92721abc49f467d8ba629fc3788a7282ef073c1d48176868f174c1a3871a8c5b073c2af448b865a10260aa84330c0a1bf436f8115091619f4204862c8cfb174c1ee871b0a0205fc2bb867d0812))) (q (q (ReplayFast.packedGroup 6 0xb7c04f869f0486235c496826f839e09ba01bc5d10e2a1afc317872709ce17841698c6f1ba6186c0928037026a15dc36e851501d227cc2de85550a6d0b0e27383590de21c0c35d83e718de054436080890e5a1b2c24e824506ea13fa137c2af04dd09ae2e8870f0c5e1c9c273864b04d6145c1618037138224442f585d10e1e18bc393864b04d61674156c63f02ed00de38a86bf0bc2374c15680368b3b332c35d457d893a13f2156c1350dd5029e3e3800700320dcc2be85d106b604cc0a080a7132a29d40e7832113c60e9c34f818d0a9a236a053c00700320dcc053835b0afa0ab41c1c5e90ba2137c25a843b016e0e841c142ad8ba20d6c0998141102618cc0e782ac8afb2894489896d144e17440bb83210a9a270c34f88c48707150442e43738032174400382d906e60e0c09684e70afa1674357835b0f9e1f0c044849d049d167638988188afb1f04402835b09a7115c255840884d30f9c13443838ba20e0c1f8835b19961f3a1f8c4e70c5e1abc393864b0dba1fda1c1c8070f8211641ad875b09a50dce41680070ba2029c096880905b20dcc1ad813310260504188863286e7029c003812d0bd2247406185410ef10b9607e81c70241029e2e88865014e1b743f840a786da178c3b68d6a8033001c00c80a705ca1f342e884e706b618bc36582b109fa06ac18043378a82180a172c88706b21c42169c57d1ba509ae36e89c8814f00642e8826b11e224d41ac80a684d71744158835b0a8a0c02053c62f066d00662e88007014e04b43b2826b00321f32135c2d90ba20d6c443871b0d6e203440c845707560dcc0d340a7800e029c13587cd07060f9c3e0426b85b21be443940a78f8e2194437401989ce0b6443140078c0a13842688019107a0fc400c882b000e268c2ea83591105001e00c83f1000e05ac3e584e1105615e427380a70bd20d6c1358817096a10ec14b810b075e0b9416985a718e50fc600c8007025a20ac40b883b0af209ac164c35b0f9509ae27385d30c5e167c39382c88033138430284d104d62104270860509a2001c135882f07e205ac27380a70b3a1f3c28b84e70ba20d6c07f862f0586167c0a887270ac60fb4325813501d20b2c16f801912b116762f4860509c213442eb887510350fc6270860509a209ac3e7860509c21344003812d05b209ac41785d101fe054430b881a84d7174400383f104d6139c05388850b3a1d7447b83590c5e1c5439386bf0c96241416f88790c2e248a2cec88504d6139c05383f1000e15e444383590eae21242ce48878ba218bc38a87270d7e04f430c459d8af213841ac859d11d9221613583f10ba20d6c31787150e4e1afc09e86191107139c31787270c961c5435f80a7000e05ac43c881907da04d407482df0fed21e62f484e10bae21d622d84b508760a5c082810b075e166a30cc4e70a2e15e430c861a84d71f1c003826b105a1dae1ad85d102660504336426b905a17a42708813096a10ec1d080b70a8209ac63943f18ed61f34003812d0eca139c3b583f105b2218c491476b8ba20d6c09c81750ed51d963b2891d07e224d23b2c5d106b6204c09981410cda20b230bc76501d1167e38a86bf027a0fb430b85688b3b12d421d829702160ebc172859e86271674135c47909e5098e28b858904c609ac189885e90c715e42cfc2d30b3b15142c343f18af221220cac35b0ba204e40ba81950ac60fc2003c863026a181427084d110ea07cc0038a7114be374c0a8872d0c961b744f7400790ea218c09a81f31056001c439859d0b3e133c0a8872d0c96186c2bc88778dba27b2313c5450c4d21b61af886c90eb218c09a860509c2134443a87cf000f001c3e387c50bc2374c0a8872d0c96186c2bc86dd120921d62e88863026a181427084d106b618bc38a87270d7e21cc43a864b105e374c36e89dc90eb139c2748a5690e70d6c38a86bf0c5e1c9c432864b10de374c26785a30c3615e436e89da90df0d6c3178727103e20b42f085790c351dae3b58685032921b66448dd290d7174442e400789ce001a433c5e10bc6253a00cc1cf0031219627384e9103d218e07482d902d6181427084d1198602ac05f844e90c30c8419587a490bf145c2b4485d996213ca0e5c1cb0f45216e1d4850c90b311e42c6484f8752092a424c54509921b92400c3a90a8a115c068448786421fb20c0c181090d1e6e1ad89328e87069c17784f28807100c38d46f78dee1d0a3c2c3e708011e0e25a80888f03115406846778cee1c6a3bcc5d110120eac27981410eda04ca342c1c7010d093e1f383ab0a1a1a1435c8135028a093c1a7477783d60ed2385c993130a25b4385871987561c623bac9a30de20eac125470f86b21c3a3b9c5d10abd1dc6177818c8337174c1d586330db605040a78133033611541ff44f781fa12740d240ad815a13da34bc6310d2d1db61ad87c682a7054c27e476b8486096a1f8c2b106b60fc23b2c13507d91d8e3a8871a8ec3115c16c84ad0ea21b0c1f6875b826a18e23a8c6b70ea11d662ee835b19ae0de46b5475186e606921fdc2b107f51d3e07e8cda8c131afc2674607894a20421ffc35b12510dce07e80c6855b0ab44ce897b13220a341d285d30e2a092c35f813d093a1824044899e855b1f740a1c3ff028625fc1f3847d055a167c3038372828712ac0a14713874a12ac667850c8def) (ReplayFast.packedGroup 6 0xe0e1698143003619541bdc37b024a19f42bd43678b8a117404b42d380360b4a186c5ed0b960c2e28c8614853319f404f80e9024a0524291428f88b204dc0a8828e83f7146c0fd853a8287006c41a814300361f7a0a1c2990036174465d81c70a92050c2af42e7875e032214cc01b000e0a644d042cd804e078214cc6f500090a462d484ce82730ca43de401b82720cb400d42758af209d2147c6f9099d097e12186e110bd06061bd81250af504e600d84b102721eec0c0801b0ba2139c3ac42478a92132c38386d50d29060600d81390fba152c148401b8272001c00283ad003609c422d84df0ba2139c12f80e9026a091c0e7835f0e3604dc0a88181099d091e4a389070a2e0e1427382e71292091c48c83e705320a3a12fc0e9026a0e144d5851712b6139c173825f135a1b9c123815112ea0f9c147411d8cce1f9a00dc54b075a001426f80070272174407481350616047453189df125e145c16685e3039e0d7c38d801b0df50c2e273898f1ba61b1404f81450486097e4d5895b0a2e15b417383e704be26b208ec4590239097e12389748303169412f41398dea00140c0813884e70d6c49c418383a6076c01441818ec2060449a835b0d35060625685dd0a9206020aac0e902ca031a09cc0050a9604e2002c007107e001c002893f06ce26840e7835f15021b241c1400586ce001c1c185d1000a23ec4a38517030616d416f89071272115c0aa86c30dc61ca437e861907ce252414a89188307001c49c845701d204d41f686c302aa152c4834155859a178c0c1400587060d9c00282df0b6a0b2c003827302aa210a139c0070ba226ac4ad85170bc6266422b84e703061b0c3718729099a18641f389ad052a25d2002c38306ce001c2e88005135629dc1af87150d7e185a002c54b000a05560e785d106be19ca002c517000e17440aa895b1332178c22b84e701d204d41f68005070e1b0c0a881830e5a027c185830d0202186c1218125135a15dc13983e712ea0a542d88afb16be124c213436785a60f0c16c867d06cd0f0e0038843000e0e0c16c85db075a139c04381c701d204d41f686c302a205fc39686330ff60404407829510890eb6003883087470eac3308632873b15e42a3813c871311841c8438789ce0fb46d48cd286cf0dec09286bd0be215ea173c579020233d42b442e5800e20fa13ac5430279099e196827484c7115c3a8426187560dcc17281a883031a14177413d8ba2060431787150abe1bbc09e858904c2217a0c0c2630dde1b54370842304ce217a09cc3290fd904762e8811d0a2e251c4368a76823b04741af82e7070e241a08ec71b026e04e40a88dd313cd00162e8898f13321da43b389ab12b6127c22a84e51ba6145c2f286f703021b0c1d183ad023a1adc0c1800506cd0e1e09c86c28707001c40e43758bca18021b9c5d10ced0bbe2fb8c8308450b4e0038838852b15bc16a428d85de18ca0c0c181099d09be17783c284bb0974200419588d21bb2003c195000e20ca0cac195000e20d20cac007032a09bc0ca800705b217a42e881431976071c344426f8f9209bc3ef81cf0bd2145c2e8840284df0d7c3ef426b896a02da0e4c5470566189421141958dba001c2e8826b03920654146826f0e2a0c8435f89c513ae0f9c203428d9322254c4c3836d07c50656003826b09c21b740ca41c986b20a320cac60509a206520b0c1610e55065628b85d1032a23cc498892b058624020cac5d106b6072407f871502a231e409e82950af2065414981cf12a50b0e2f084590c0109be309899084d70b6437a82d90ba2001c3e4835b04d617ac65d81c70abe1504161426b800e09bc2e880ff06b60544414875b0e2a31e41c4826b0e66192c2758a1e84d709ac51a426f85b21bd430284e109a2001c36e863904de04d4498891f120224ac49e85790526115c27583b8858712f405b426f800e138430284d106b60b642e880ff02661c540a8814518f209bc65d81c7032a0a52137c9eb14d6296c135c4eb0c9507264f58321133d06ae09c871a82eb01fc240414386b61f2200dc453003504e616685e50305029e2558582806f139c3ee401989c21342008c99706be24da003c0070032004401b882b014e139c4058139134625042ea862f0d961bbc393864b13da0b7c04f824302862a1434f88e103920abc640414389fa06ac63941398c861abc2e985d512fa1e0c4d240a7806e20ac096880b014e174c40b40a78d5e20ea01bc3590f360d6c47a8915128204b43a689208023001c00c84f1006e20ac05381f30272050c2ea89a307ce190c5d980111349050e31786af0e4e192c43b4139944225bc2f085d51ad60db436e89c6814f001c00c84f110560b640f9880b014e174c09c86f5148d04e62eb860507ce2ecc08d839b073a0e1a053c007003200dc41583f1101500de1648019800e17cc2e8801906e6029c01b81430c5e04cc393814109ce192c09c86af10821f8c0ba89050d620e9c0e6854d031905d627385e90e2605d426f84b5087602dc1d085410b2d05d6207869f074e233c2a685968273174409c817504d628bc4b889170d060b7c34f809f118e090c137426b8f821744273862f0d9617a41c1826b02ee15042be80b684d71744269847c82871c3c1ac86bb0f06050a01bc5d104d6139c16186af0c5e04e439381750c9600dc4c589db14c2)) (q (ReplayFast.packedGroup 6 0x136c28983b9088613e2130c4db0c21045e08b8843022e21141c287d082cb05940744117824a05d400284db0c0a002c2ba8011022e104c21d4117800a004426d8605001604942ba80d181d2045c0a480d084ab0c74315424f85be095422988310cae203a092c24f05be19f400880050966049212aca770286298a127c011000a12e4098811c848f333408e411789b6045c0b2851282eb16f4666415f886e05d20a8c23f008208e2098c6ff0021045e20980ce82031774177407188aa2352008c01100e20b6416f811702a201c416f82d90b6a0b2c0088101052a0cb428b85d10c9e0eac0af88f111d2115c2ef813082bf0d6c13482668203054403882df05b20044196815f020223e20afc32d04c209520a8c01100e20b6416f827680e300440a8881902be01c419689950eea25c2038c0710022054440c815f052a16b435e811682bf1f342e8835b02be20b20a8c011048e01c40088151002205ee19687d882a31f0c1ad85db052a145c2e8813302821354402411786520cb44ab4071802201c408b824f06b605ea08bc01100e204040a881168203150c34e8377020109861ad8543068d093e19688f8822f0cb447b40718022045c038419b830632ea0afc4570ec5045e08b87cf022e17441ad871b04c620ba0a8c5430ba20d6c33d41178a8619fa038c071103104062bc83bd099501c62e88071124a150c33d83710d3901c613a881a8023004408b80710b6a0a5416f82d90ba21c9429081010d16145c0af845702a20fdc483415f9272098451441018e4a04020a8c1cf04de0eac32840718022045c038410192ea26ac47d8269133101c616f82d9059601c408082e5128e054453b4101935626b4400899880e317444938a4f130627545288a4106be145c03885790ba218bc2808727098e040208bc00505f6045c00284db0c0a002c2ba815f05be16f4061855b10c1057e16c811702be25c44c5897f0de21c620afc11705b20b7c16585d10a2e057c0cd845710ce0ea4098415f822e16f416f82d902be066a08bc00505f6045a125c5790cda1b4c14941ab8a8a163208bc24b05be0b6412782d3022e115c0d5424f8d2625fa125c5b5052a0b7c16c82cb049e09cc156824a84e709cc19087f0855b0d64427424b88ae0ea41a786a9049509ce28b85d1130a265c4a884550bca33f4336424f85be0b640f9415f8a2e17440af85d1055a25dc4a6886706b60eca0f9c4870fb1057e0af832511d9004600880ff10860c440f9801101fe093a130c1cf06e5093e130824f07062462130c5d104e624e4514871b06e61adc0e7826113310c4600880ff103907ce00880ff03e50b96172845707520d3c1378949039e26b2172ca790af219b42a2828f8daa1b920f9c81d03e6251c1c18a7683e707cc222800484df09bc28641f383e62072144c3a90c4d07ce0f98939100225220f9c35b109e1dac53c41ab87520a2439140ff85f60012008c01101fe06ac0f981810ba20a3c1278345128d0a3e48c839d144507ce139828e8357174451d892706b6050c520415186be213a07fc0ff01d204d40a888190752143435986bf03560e0c49641ab88b213ac267415194aa24d41d68a3c81ff001426d8605001615d407f819b02a206ac127870f109d06ae4bb8321139a1a7c19588c882a303a409a845909d60dd436e84eb08b217440a8419b835628cc4948a1d130a073c0cd41ab800a136c302800b0aea06ac22a83a9051207ca0d5c979085e1a7c32d40ff81d204d436e80ff035620441278383122106ae2e884eb08b20dd422c84eb02a3133c0a8872d0c960b9447f40ff8ba206ac519892907fe287407f814f04c106ae4098455070e244c188819a80230014008844503550ee60a485f48357210c1dc8181035629941a78a3a87c7182438a41ab8bc206ac1e1c57910890ee65208a5914f211541a7416194f229642f089390cfa058420b812581d2027c0a481250e2d05862bc82b102c2187212fc5e10bc6277a068c43f09f1004600880d10ba20ee422b80e9026a0e0c12f892c8773248c1ce8a3684bf13ac1ba40d18bce004412f8457075218fc068439d86b6050a1c1c35b109d0d3e1d4854501a1097e302800509b613442e8838318ee050c51c41ab89d606ac30d81350e4e097c1a7438381d204d42bc81ab0706246a0d5c5e109d611641dc861a8023181400284db09a2179c36e882d0f8e145c2e8839d0786279452b845507c600440d5899687c7031c06180fd0a820ea43a143c38af218fc09e439d947e0e7432088ca875b11541c3c35b08110e162bc83838a8a04f21bac4cf0d861adc42d4345949e28c41ad8344864b23fc1ba891a85cb133c0a880fe851f296438c8a2883e71c2c4bc415f88ae057a0c0c45708b228ea00dc4df01c9001e2928c7c800b001441980050036001c16f82d903e5006e00d827106f6006e00d8007000a07ca00dc6f5030209c40038005003607ce3fa83250fc1060633e8181000a001c00d81f30b9e20ac3f08325120627641af828e80370014003882b0ec2205a003c2e5000b006c0028383000e0b7c3564007800a001c421438380360014169c2d90fc501de21a8076800b001400d82df000e199c16f82d90cb906b62bc854508a1001600387d1000e174400d82cb05b2145c00285c90fce137c0d6414389d60a3a00dc38304e20b4c00d86550285) (ReplayFast.packedGroup 6 0x8e011800f03c118262b78c7e812f116c22e80968bfb0ec42fe460785ae32ec15481dd025200a2301c519077e14d2210c573050d0e0615883810d2e16221f3c5710ae6113212ec3e704ba1082300c3a107ba058220bc3a1082d17d62a4818c8b730d6c217412183ba043c090440d8b8e16e418b43bd86da0ef217fc40d0c8a0bfa2f2c1c301dd02f605e80a9089d175626b80c88b63047c01180d8873307ac1cc45af8c82130a09fc13f093516b63908501895e14022d4ccbb19b6169e025811286ab200c3fd81c586aa0b440e245218ae20af4290459f86da0da44db459d901e0cb43eb43d986ba0f622cbc7b103321e3a021c0db0085160e22d81f48adb04342c1423f8162029411e856d047d160e26f86748afb115425181a482bb01e403e815c8a87150c2a487468af7035418c456d83ae0b122b3c5731919157e2de85c70a69152e2de863a86930d2406142f780fa01ec17b45438c5a1d2a292c1ff057a155c11c45238ae2002a279c28b09e514860eb82808a2b15140c2450d865a1f8201ec5490f65002601e80090505035e20680d708561132280c4b1102913fe41f85451089051615581448443176411044d384320874268c8590319133e1d285490ca51336307816e898f191c1c78002896b1a54257828a895b10a426b84b3093f0134065442188b2108224bc4df01910a963cf83290f2907ee2f681fb08d200a2121c2a501dd028e12181350676028c50044958ab6180a05bc4b9016d124e24988e50a8a239a249c5510a9a2a221a1c5d90685123e01083b48913192401c4487815202f42264481907e211442185d10a8a217223ec00f004a0ed202cc0dd00b10a8e37987de837b06f4151811e831f19940c5816c81f303e40c7447983be00ac16b804b018d11a628c83bf0a75118e2e88cdf0b42359a229c10d19b510fe2e485bd092d0eb62ed83ac851f15e41478422830b0e9c2c38479030d051e0a385f6828b145c0a08145087e0612228c6e90acd06d60da811e88870ca439c443f90be071c121828082c70d740b14161811e058221dc0f10c990f7e01383de886b0af40eb8240885f1744317442783ae32ea20dc2dd018d105e0e3818c87030d6c1588380881f075c0434409833213fa203c4e719a5100e05d80bd0b010e1603d807907090ffe03c807f083506061e68bef03022fda1fbc1290b5d0fc61968736812f17bc0ff809687db12c43a243bd86d21fa2176c5ef0a7506260c485fe852b0bb414a8a6c877311841cf40b580f617fc05a802884cf098c13343b389d23372131c32d04c50e1e0b9816f02060e1a1d6c2d707210e762f68462870f01ec0144385814a02bc337437580fe0dd2031c36d00c50e0e3088dd102dd063e0c780d486f706dc0754377831e03e406f4375871e00a21b9c0c9068b17240634181878e2fca042c181010a290219bc5ef055a172a192c38d05bd0c861b686a2859f0da416783f2862312c433c42e5820600a216fc2db05ba00a2156c2e10559050e02e814285a7123c24485ca858705dc39042ad85c600a214ccbe3090a2f2a14ac4e914b109de26f8c7500520414072427389521fba138c7dd09d61f6a137c865105213ac41042698956181a133c71f0fcd098e19887a284bf1fec19387b884ab0ca419887a4849f0db41b489bc84970d441b4833f1b8a1882118c8610f4507ce26d800a81eb03d407b85ca8327177412f416189c208c20aac4e70e25050e02d81b0825713bc095849a827315e422840d1800a11140688139028605840aa80ec82c3004424e80d10286336442141438022034409c8271028605540f984a9065a23ba0a1c011093a034413882df0ba205840c98cd9028507ce13a832d095226320c9c0d1070a211436b801082c304e4068815585be1bd209cc01102aa059409c4155802204e40aa81768273004409c80d082871c940b08143125d04e624e8cd904e204c2068c005088a034409c86ff048d05de25787c2827305dc09c80d082ef0344008815502cb12bc40c4155895e0e1440d411d895212bc40840ff895e12a448d40d181fe034408e412588161842068c011093a001426d86050016034435084db0b760592068c0d101fe00443e6800505f6145c2e8815511da246c47f82c31239034600284db0c0a002c008849d024a05dc00284db0c0a002c17d80d082ef17240b2c4130195049600282fb01fe00440f9812503e612742e88149066e05da0a4c4a10fb50496250882481ff004437f812501fe20740a489471292092c48341498022049407f88430022049407f83851089049624e8125000a10fc16c84db01d2144c0a484f8826304c440e415589421f12098c4a1104d049616c8154822f12640c984948023004408b8131065a0b7c32e401180220cb408b401182ca045c0988011024a1f8c28b80050a92136c127845b01960e84331424f800a152426d84cb0e0e1b5427983a1019616ec14c4247865a19720b2c005002212cc1bd8125822e17cc098865e822f04c409281170b7a0b7c1234117802217640028117052a049426d860502ca10a422d810b0196093c2f88776849f04c430280110bb2045c002829502ca10a408584db024a116c065811d0bd21dda0b2c0110bb2001408b8295024a04c42e8826304aa1c9408e81650c5603a409a824e84ab00140928117002209540b28263800a)))) (q (q (ReplayFast.packedGroup 6 0x59633781650cc612bc28b863d10090f062ab8416867f0cfc1e0445f875226fa0b4c5f302d10cfe19f866f06521fdc31987f48683176c22d842907be041c186433f867e06141a0869b0b9e12a441287ef077a1f140e287fe8683176c2f6845b085212cc1a08433077e000c3048602882f027c15c866486df146c33a433f8d360ca425887f28577105c02e41858c9619e4325818484eb0efc29f41f585ae17bc0ff831b0bb604a41c48182830b07d413a82bb0d360b6417b866f0be6127408e84a909ae208c41285170af20614403845f1976031c19e849f03a6041c26a42bb8bba19bc66f84a90ffe1fbc3e28823104a0b441b782490af2145c19f427583ea0c4434d41f584ea173c15d81f5078319bc2e787151ae617d4257817702ca1fb41e987fc857717b412684b308b610a41ef833d020e0d041df83c10b36131c02f87310e761cf415d874080bf176c02f830c8b37176c17b859a83eb0bdc0fa427584ea1a6e33785f484eb12c43e4883504ea20ca34bc6450306031234ac3bf0d01168616d86450bfa0b7a0b4c32902d1112e2e7871b02fe18bc38385f70b42177c34a87ed08961faa34ac5df0fe91a4e1fa870088bf172422f868d88ba0622345c3590d5503fe1ad80fe8d130d441ae887a8c2707f428ec4030c261472274c57909d10d5e1ab82ba850316ec2e2870084770a0411d468586ba0d6c42346838cfa076c0e9867a8d03172416e81168cfb32ec062810905bd19ee16f82e5018d095e1ad835111f9027e16c808704ae027a2d3ccbb018e008c2d3467986521fe20b9c5d902e519de16f86758c8a031a339c4290c060efc1a0466f8a9219ba338c35106b62432337c03d0ccf0ca43fa4665815607f40a84663895e205a29bc30b0a6d15fe2bf83c10a7103d607a81128cbb18dc065465b895e206a32bc3310f1d19561ad835d10a9193e013801303c118e622d849a88f30b5c1098479062d02b605480ac81f7004c07d431f85ae0c7c07c86388c8b043c322410589be171408280e4864b0d74192403d8c9e0cc401e460387be180a24fc49f01c9194e1ef84b30c070ed430146518b8a1244176464f8c9e192e0ff85ef0c95193e2a4850c8c9b0ab418b464b85ae0c5a324c5490a9e20f2322c10700510f8e22c84eb07c507d615a82d91976074c0ed85db0c0a094c0fa830d0ad2041c31d41f584a607d2321c1830c7f1184186463b85b232ec0ed80e9056a18d60798112852318dc23b413b86ae0dbc20384e702760a42315c4b30c050d8e1b1842e8c4b04341a2862a89b315bc29e41458af2051215dc13b0c6a1a32110c4d90ac1070e0e180ea800f04ec22c8006842f08840024007800e085a0b9c45b0619030615d80c082e305cc0b8450b858e09fa136c4df021a09b4312862b009e142a26ac3af0051081611e82050471010e11e80430471063e1bb818e868b04341a240978b8a025a02dc05b09a9186602d861883a3016c0e8410580b60412303c05b0c0d094e02d82528617016c185430d80b60c322b4c05b0ad10e6602d8398866f016c19b41fb80b607ea1bac05b06e90e1e02d838684ef016c13b42df80b60b7a156c05b0559060e02d81828b37016c2cd40fb80b603ea060c05b018100a602d80288c6f016c63a46338d0a1dca316c51f01a1178e10e8bde8b2b15cc00541bb837619c227bccd909ee336a1e7c517079d16262b9808f0509051631881450b11066e0e380fd057d062602d819a82e706240b94477875e1262172c05b02120b9206ac0f101a9110e24e847484db043413685c901c910862e4862a8287023c210405d821a0d1424b405b80ba016c0d8814308861d220a1c14308d61ce423b855b0b2911de39c836d0bc611ac2a083270ab21d5423b8577032911de02e805b0ea615e423b4629841a2f5a313c2290a7d0a2e1d3828a8c4b137c067462198ba31542b18c42850319ac14045538bb219a45dd449389261524314855311c5089e1138d9c875b17442e98a4a87370e6c1d6461d8c163764141461b8af2316a251c32d0fc9113e0eb80c482d31fb43fd84a30fdd038e071844e82c705a40b146198b92117422f818304d90bae047857305d5185e3ef84ab0fb1123e006848e8c2b18dc40140a186d202820e8c1d103b200a2301c45b0679160e3db832b0fc90d361a6864a845b08b4335827e853b0a7441a453b8f660cac3f044e58b8e16f42e185c9038619ac121853684bb139412e44fd8a9e051a274c5e10db112b62ec858282d715b40b544698bda180a173c4dd05cd0fc62f6846887bf116c25643978b6e16fc29d8433000503ee01083de801f003c07d413187e21d2a095c5f10255047608e813084bf095412f42f585c20bd2064c38d072e032226ac04b19a904160858105061505e625884fd0d961b3436a870902f213520e0c4e9038110262e8830084d717a413542218ae2088216ac2d500090d361a6840885ab15cc16a43e382760f8a309c43d0b01147e2b9851e8beb173c33d44cf895e133a189c579062506560ca858684d309a43408814893313740654341893203c408b417582ea32ea073c4ab0752039a122c36904890a46393868f0d820a441a0432586b60d44426405f80be0c9217ec5d305f915a6084810306150ff62ac859084a703dc129433f8ad20ff419f4093808a024a145c5f50a920a2a308c02701d5) (q (ReplayFast.packedGroup 6 0x74c0ed8637066b0eec1d784488137038c0e981db0cee009404d83350537179c14d433581c60be40e981db0c6e017c2ed83350b9600d4320824e81c732ec2de80e3199a04961de805f10861f443cf8845107213fc2bc81990701038e65d82db09061a5c062810f01c601041c585af01df03bc117846881c732ec16d84830d2e031465d847108e6038c65d85c70b8617242ed8237073e049422440e38b9211cc2e3844906d60fd407144978c82131221ac557086911f62ed804102ce036c055827e881312f426285e90d210fae2ad86c6854b0fac15240ff8cce20fa04ec09d01d1026e07f8099077a0c940cf809b08fa055c3ce879905621514204426f89e209bc62b448f81be13d431c400790861e7c4138831100620fc40780070fa107ee12981fb0bda184c23443f587ea0e7a246c949151628644fb846714a111f63de87910f7e1f2409d87c680830104654803f018909fe2f2827e8237131408d445f8cfa07540ee867a8883176c211855c885b0a3c40c44238c7e1a0a018c031027d106e0d182a882ef15740bb4237848214bc11b435786ae27d218dc2d70bb603d40d1831a81e7044c07980e8882f00bc24d441385ae103e0d18318880b17b4185853e87df15343dc43d58062106c06f4177892600ca08dc1770b5a01ca03bc077004a046a1e5c83d0752206a14fc29f037d06060c083cd079606521cec39d0c7e00a21e2c4130a79038605e8449004a035c1fa85ff01c10136026807f071e19da1abca87115a285c1ab8a76878313ac41843bb893211221abc5d106ad0c461888216875b117c4e34309861208341088be486132f8410e8c36860f0c1c184830518250c1e1838c3a872330cc1e48c34859b293c1d28a30809f013c18183b704420b321b7c0250026044a1b5c42d01c50d162f783168683130408e80728673087410c8211184d0136026804f018906561e683c48327064c2bc8194850b11cc1d78284842f20e425288268313085c0c442e78bb60bdc16c82b5066a0b9a19bc5c7073d0cd62e3851906dd09264fe824912410cce1d486610a110ca6124892682a7054c2c641a39976031c02581a2863714c418d431f87521dc435242e788de172a040c08101890b262e9813302820ea40c385a507c10b0e1c8830b066d0aee03c80a501620b1c14142b78daa1ad4143c1870b4a069a142c217018d09f61ac835b0f7509d615d825080bf017c12a41bd837a096a139c5ed08b612cc33942578bb60982123c35d06a221a211dc57103ae0af4143834319f2000a116c4410f31085e2e485a083fb181410b41f589c218b20d2c5b509c905e62a48178830715b430c41698b9e0eb207fc45d05cd034616b85a8819b088c269405f80be091a040c04d0231017e02f85f3010203440b480ff093a0334192817706b60b0a0bbc10d07a9033624e850105b20bdc302845b095a146428d8645057e03342d5847d030503fe0b480d100be19bc0bb800501fe069411681f50426336c33881c701fa108c17786db0b460fba0fac05f01a205a40bb800504ae177c02f80d102d205dc002866f01fe069411684b50ce10696229810d068a095c24b85df074213cc338417781a2020402f832503ea07f20b4c0d10102017c0b481a5049a05da0d2c16901a2020402f83250c0a0bdc16c834102ef0d6c0bb416981a2020402f866f02d20c9407f824d045a08ec0e3867108460bbc36d85a30bbe053c0d2874f04ad08ee02f80d102d20204192824d045a19bc10982570bbe17dc383848d0ce108b61ad8351121105a604085db0c0a0bdc16c81f502d2052e04381db01d2052c32141f585ee18140fa821282d3017c068816901020bdc30282d9068219bc04381c70caa0bbc2d185df022a1fb2068c05f081e09f41a883290fd1020602f808101a208ea00dc10d068a006a068c0d10102001411640d180be0204068823b8c960ca412b40ff86b60d4448740d18102017c068849d01fe1894115c35b06ba1e42068c05f010208ac11d80d1059108ee040822d80be08b40fe422b8102017c116822b04760d6c00887ca8477017c33781690caa0d6c1ae88530c461e04428422d8bde07fc18f422b8dfe017c04081fd86b60d74194884a82d30d6c1ae88568103075c20781fd010105961ae83510f2d0206207827d010205a404685dd00be19bc2fb870518f208ac0b2822d03760d4419489ae845b0d4419489b0845719bc2ee880d103206ec199416582ca0cd2040c08103ae09420b2c59f067102062ee840f00be19bc3448147010212d41b54081881e075c0fe8165010107f62ab823a8103017c207808109520d443ff414786ba0d4443e40818bba017c207887f03ae1a2421381fd0b8e16f433785f70e1a18c4383817d074e161c0a384050aee0eec040853f045a157a0fec35d06a221c20c2c1fd056e08da02fc18503ae021c0c2805f04560232077c5ed0b8e09d416f408d8ae6075c227842705b6050c08c808d050e03bc14241438b12050c077c2b701dd08ae0c2805f02cb15cc21385c30455017e02f866f0b9e1c6c0bf81650be9017e0c28427089e09f4087827300be1a6c21382dd05b616f413e849d07da1a041df869680bf135c25982dd0b7a170c2e480cb0d02123c02f4273830a09f4337832904e617d219fc3a9074e201211dc571057a08ec0b38286830b192c0c283c1067d) (ReplayFast.packedGroup 6 0x136c1df809b0c4e0314018803b0286036c283849a81b70ddc0b782ff082a0ee201dc507090e105a00dc5ed000a001c29480a10026008416e85c30b9217b4126801b01b604fc24d84ef0a7a17fc2668419082200ea06dc2dd0806037a050c2db0b92136c341800d00f20fa409f838680370c0c07180ee800b001c00d82d9084e0012048c54300fe01f43c5824f0c41018e03e878b0ebe1dec3c6824f06fd006e003801b0d060e1402f84e102d619043c587870efa1e243a6877e8037036c031801b084e0694290401b800e018c074801b01b6017c127802701d602441c7838d072611a429a829b042e03744214091804e03ac02f805d07d6093c04884690cd212ec62680a11881036e2ab806281430ea452783291401018e00d80a108d21124003805f0c82093c03180db071a058402e866909761234048854518b1018e29c855f1976031c1128217098603f40868c4918b631642c2806281431124003801b00be156412780a101b60e341df816100ba19a425d86110122037462683a9149d0286003844900be156412780a1071e000c1e240a18ab2146402e80e107720282070c4e101c103be2e483368037001c00d80ef09c20e14341838d00ba017c1df8641049e0282077c0070036036c077868300fa0fa429983850c1e057402f86410f161e1c3be875f0ef60c3c3b740ef800e006c1c6805d0892049402f824f077e028206dc07f072a1a0a00dc0070036036c00184d901dd024650989f112860244525411782660bf41f0814108c903be32080db0006001c00d84e10a7a017c1c58403049e03bc20c8007003613841c281a10d0605bc01285fe81df001c02e83850d0614641dc84bf0cd209ba06dc01b000e036c07780190b6e1a42077c007003601fc341805f071e017412780db0ade13142d68b910a79036e003807f0d06017c01284370b020e2c20182a7022e03bc2ac85e701b503be12780ef0a79045e2ff841103421332077c5c3072e00d41198cba81d3125434885bd018e0434204401b8036001c07480ef060604341a440ef80ba1b1a074c5590035012602e839f013a1a0c2a18c4e8037001c02484490b1e006c181809903010126003800b0d0601240eb8251098901260128007098a0a6c261810d00ba137c0c18049031e126c21e8191091d038e21b83f8814312ec33484f1052a315a04ec09d0142292a046c05f049e023206dc51908661a4a046ca1313e22a1c168808c8183313462082cd013a0924050c3a5075228b204ec3a70752286a048c467150d023650983f31285020606d8926801f003c06c406394a22a0c1a58a64808b066441c40078132001a017c64909fd001e00382d9056a021c0ed802f01e500ee185839e805f001c15a810705b2109c04e80bb013d001e01d8007001a007405280af01660674046811309ae00bc25c82fb09f2144a017c0070017017c3a540078076176c003800b00c6109c0eb844f086a17242e185bd05ba02040ba836f005e0ef4022811d087e13bc08b8439030a030411b4045989a2fac1e480ff18a20cfc0918573014100be0ba8119008a176c1bb8091005e02ec13f82ab077a059415280e309fe153c32d40e382d2038c180884481c70c0432d40dd98a631042b18c5a81b7293c1f98a0081431414648400b800e018c32084270b8610d401d8221093a0594050800b107d0286050854909fd02860b2800b05922072048c18b07a9018e320800702d2017c127884306aa1f42005c6490895001e00381d7001605d401d80070476002c21385c909ae032c0b283a100be1202005c03b097212cc02f8165107e1e7c40188270ba20f8c41840078076018c0038421018d001e031803b09ae041c08780a1019602441da838f000609cc003800b092a15d2050c5c90d1902461d7818880c700ec26b84b30972018c1b98285000d018e01d84b90966018c01d8445000f017c0034063807612cc25c832500c6071c02f8357108a13fc0c987730b3d018e01d84b9096611cc237810f19760b7c65d85c30bb6017c2e3835707ae21142ba840b09fe0e7c11b82ab0b1a1bbc0c980a100c60d8c2cf403b80760bdc39d87450e7a1cc409d8740811b01e403d83bd02ae1cc201dc03b03ae024421385c30b920b642de847d086a023422440918076109c2e181d70b920b642de847d086a0b6c22786450122172419a409b8b7a1a52048c03b089e109c2e181d70b920b642de847d086a11c421385c30ac2112201dc03b0c7600ec048805f077a17342d687d110061fec4218b8f0389024624b803b80be026c01d82d9056a03a407e813501c61254115879f107220fc2e881628077026c01d849500be200c3fd82d1012100ee04d803b018e0b2c2de86910121026606e80408123017c1de87d1100620fc42185d107e500ee06d81db013600ec04c8447012100ee06d82f903a6076c33b809b033e176c0d7803b01de130c092c5e70d2103be012863e807700d424480530076056405040db8136017c0628cbb0906043c2de869109860494020816701b602a406f824f0b7a1a4416f82cb01de0efc2bb863909c61f4440182650495049665d80c50b8611c42ed81f10416090204dc09b05b20ad404f810701760272071c60505360b9a04dc09b0b9a049204dc09b0082038c0e981db0cee089c119838b0536009429b409b81c6074c0ed86770136))) (q (q (ReplayFast.packedGroup 6 0x149402184af0752128c5d08ba318c6034c2b983d6807f01342f9813104ce010401e80e9096207fc03184a301de076411e8239007e0aac2c686ef099205ec04b85fd012503be0ff83f1040a0ab409481d0812717cc133804101d200f40ff84b100c61122026c5f304ce010401e81ff01c601340bd84c10752318c02181d90cb207b428c82ec809b00f402080e30be6099c0ff8093012e0134070c043047a081401f85d4812717cc1338041007a174407081ff00c6130c0778bbd0892159c09a40638be6099c15e8239009b03b40e38100808304fc16b8041012603dc2b8804d004201fc22282a90006194c12b81a2809b010409f809301ee084c0ea81dd19b60134031867b0ad20efc22283030dbe0ee2026c571042607543158343009a000a049c13f0be6176c02080f70ae20264049845306820982049c13f0be6084c66d8093098204740684093827e17bc07b804119b60b5c2ed84d709160374222857101261664141414385ae0074057857a81ab17bc209405785de0f440a18331119d010606a85f1027e0b5c65d81c719b617cc07b857100ae00f42ee81450b5a131404c815101a201cc09084e1008203220a8c2ef037620620a5c2d71976075466d836f0c0d051616b8cbb038e00f42298657013205142878527081905160cf848900a60a740ad877281ab17cc02b813f01aa051425f866905ae32ec0e38cdb0bba17bc068809900e60324145812081ab0b5c66d80af01aa06c42968318828b04fc16b8cbb19b6012c0ea867708a6176c02b85f3012a03ec261809900e5025619880948287107c2be833111a904fe02b826281ef015c2f9855c81a30b5c2ed85ef0346034436780f70a4e089c03985ca824b007c00681e280af155c0ff80570286001401e84a301a604fc092817a827f17cc09885f109660f7c07f864c825304a436740d3800a17cc01e859d074e04fa02bc557000a015c2b980e9096200f425184cb0e1a05140764057800a17cc074859d0aae001401e814308fe128c1d381790962177426584e7062613f4383805701a5050e2ab800501c600f4265870d0c62128c17880ec827f0c4c076413b862e172424f4135800a17cc071856b07b203a2099c2e103f20c5a092c4af0cfd048619887a881bf0ea406f41198756069a086c005037903fe22e847681df175c2a940eb8bc20702074c32d0fbd038e254832d0fb50386196868681bf173c31787070e5e17da06ec66b062d036e25887de81a705f420040c982060b5c2ed81d505ca0e641cd8160818301f41c2860f057502d619887b2815315940b040a180fa01e405280b10a15027e00285db037101c622b80708137048465d81d50ced02563d884a70f59024619387f0811b043c0b940818a8a0b22002c64b000901de25c8cd880c70b5c20d405d8ba207ba024c35d06a22202020c00d0081011608782910c89010601083b707fd003e083810f0bb600a40f5800e807700f42fa403186b60fea017cc0f179a0f24608401b8786210a00bc0450f3d004607282970b760d9a007c10f0cb9002e25c831d0679001e1b68369135d00162ed8007000a136c005800f0916027c26d85db057218140f88664801f00140058445001e075c00280070016005c26d837b03b6074c02f85570c82093c008810d0ada19dc06480c701a6157c16581350aee200c421883f079e1f4200bc0050016111400282fb001e001c005805f049e09340ed8303013a005c06381031712176c2ab8c4f0a86108a00bc1db03ae136c16e82f901a600ec0b8400f800e00142ed800b00be32ec12885c90b8616f42fd86090d22070c127800f00230c0c260811d0181003e0038005001632ec2e182510b7a1a440b485db00be093c30485fb0596172403b808d010232ec2e485bd0d22171c128805f06060ea42ab8049189e0efc2a186828017001c0058641001e0b6437f842700be0474008883e801f19040038017001e031c086800b005d003e0038017018e043400584271976003c3208229023a130400d40178062190400380170d0602cc058805f0b02024200bc00b00620014320800709b6010400b80c9005d005e0208031002e157a020c031000e04340058641005f047426083bd005e3162018c007000a136c2ac80310d06003405280b1016615b41db844d05d6017c2c080628063156416e800b000e0364018838d0a5e14a402e811d09820c1c02f824f13ea186c4fb40318b8e16f401880c50c4e005e2018007089e0b7400985c3000a136c2ed85ff02e205b400b80d28077025405485fe8063002c2ac85410b8e16f4003810d023a1304018853f045e017c1278c5117d60f2442180ff06262112018c5590016001c08684c1023a0b7406c852b00370c1c02f87fa8017001c2ed800b0c0a0bdc16c814a8017001400382fb09b6002c2138cbb018e074c0ed8103003600ec3418cb5016a01e405280b102de0b1401881510a660102018c5ed050200c201dc021077e07ea00dc0070016031c0818cbb03b6074c21385ed000a0bec26d82330036008403c80b101660e1c01d85290083017c031403b806217142c086268037110402f824f0069002e00380050bda002c17d801b0d0602840528041047e14cc02f8090803717b42e4800b05ba11a41df83f1054e1472005c00505f6001c00d800b0d05006e00d8005000e0b6c2e385c90bda) (ReplayFast.packedGroup 6 0x1c403e80930bd633340618541093a0d3c16483590fc502a61d4806a8127115c22a881e80fb00f42f58ccd09720cac3ec4071807a17ac66680c30022150425c82fb00fa084c0e3807101262342038c07109ee025e35c81410da1024e008828f119d01f601e85eb199a12e424e80110b0601f43d58457069e1ed203ec07d0f5d01fe189860108a101f619587dc80b70d2c1bc83648083073418f403d8d32175c0208cdb007a016c2f580c3102a03f4008854119461274199883480b71a64020803d00b617ac06185d70426336c00881c701fa1504651849d00fa01fc199884080ff1504022407d885a206a02dc6990082004410981c700b5010634c803d002201fc2c180410a9a01f4195861680fb0cac03e40418b0601fc04b8093008222da049c35901021eaa03ec7d9008b0ea426486a7019a0f6a020c041010100f60228453033e00f404c85d705ae026c2f58cdb0426071c07d805301860a742a0837d0ee501162f5846d0bd61a84008807f00fa049c2a680110b0601fc195804480fb17ac3508011024e1744049835911720dc4075404585660a8c0a9401585ae005201ec699007900561098cdb0212005201ec03d00fa02a40228837102a0acc1448579106901162e880ad0f9e206c1e5835b008902b62a382b309a216341d486ef0b721f0a054c07d00221ec43d587b70f4212ac2a2835b059101f601e807d002202a4229822b0ba21534056842f0dde31cc3b98840815b08ac3e782b3060102a622986850ba21edc3d085450e3901f62f5846d00f9025619587ba80fb004401e809500fa160c195827d0fb2185c040407d80fe1a2c03e809789561eaa03ec5d100fa1eaa04ac03d024e00442c182c103be0254159832b054630bc0568ca4812b004403f868b012a12943d64095802201fc2e8809387661eb203fc7b106561f7a01ec1c7042600f203ec3a9022d016e3db805b0f6900f6008803c80f730bc10e8bda80f330ac10e8bd880c7018c19c862917a9018e10a820904322f7201ec03d0f4207343dd4011801e0044320874a8023004400283fd06a2065c30a405b8a8a0a3a02bc773108500fe278829518d100461fe801080770a3408c4011801e210c008803b103a00fc41880050752174409b814d088a1e142ce403f801e001442283a90a8a015c3f3403b8022018c01f842908b617c42ec81ff0076155c2bf83f101c2191c02d403f801e018c00888430c560e841ef84290966135c0078005108a15e428b845b0bb200ec08885450a2a0c542ce83dd007e000c17a4063801e001441380110ba2210c031883109d6116464584450b39018e2f085d1108a15e41e081e6807f03fc13b83b10216033a008c197002200fc007800500c6210c2e888030fce0b3c3e840638aae14940ec80ee807f003c42285d1001e151420e8579108500460cb8011001e00142e8871b0e2a05fc35b8c79007e20e4073881c8023018c26183110aae003c2e8801109be13c414a819f18460de42c988268023025c2f7813303fe004409d80cb00760c5c014838d0a95018e00788450622018c040881c80c7001400788450a8a130c2f7813303fe1744031813b0c6e032c072803b00f2044201dc2e301e200ea03cc10504ee0e346db841c80c7137422440438752010a02bc5d119661c6c179817f0d6e0a1a026c45509420452022c4ab022d010e2e881370e36053c0bf832f0b4a15140c34041899212ac365837d0a0500fe4d0898f048a25a201ec1cf039500ee0ff86ce802b00ac18b400f802a001416b800f1976336c025802b06890056007803d04fa00540bd84af01bd0056007827d002a00f401d862b074221ac076403b801e09f4071803a802b003c196827d007a036c2fa400f808601f4007803f000a011401f80430426001400e803d0082336c02580a500d200cc059807900f6003c2ed804d0226136c2fd801502dd013601f800f008617bc0a180210ca501162b984450575010e01f8041007a010c022804d0426075466d804b05ae17c40a585db0cf606bc01981f70151013601f80450086084c66d804b05ae176c020803d0be60264260811d00662fdc2f780c903ee0c6c1e64045808600fc00281210662133c3d54043807e084c0ea8cdb00960b5c2ed8041007a041c31b809900660b0a007c03f0426071c00285dd008615cc0908057007e001402185730c1e182c10981d5038e336c02582d70bb6018c22986770c6e013424e80950be2003a021c03f0426336c02580050bb6011403e801d00fe010c15d80030126082c26e858a8127011401f8213000a17740e3812100af0fb41454045807e177410981c719b60b5c00285db008200f4022845300c6138402b85f10a7a147c01980dd0011015e2f980fd0cd2015a031c03f0bba084c0e38005007a024c0904045807e177410981d5038e336c020803d00c601141b78607033e17cc33484bf05de0a746124045833e17cc10981d5038e336c02582d70bb600f433b8045075e1274177829d167a307c04c84c317a617c410d83c91841018e01f85dd0426071c002803d0242018c049c50102a1018e01f8005042607540e38cdb00960b5c2ed8041007a19dc0838637009a127404a85f1013200cc10d8399032901362ee803d05de118c2d98146808701f403c8282807f010401e85f304ce04c4026803f03fe03bc1ef81d902f6)) (q (ReplayFast.packedGroup 6 0x1eac1d482bf01fa1ed43a184570f5d00de36a82b703360632019c03306c20d4c3c787a70072005c3d887b30bae07d43d487b5006e07f401d4037806e1eca01dc7af02aa1eaa01cc03306c21e3c26d83530f4e18141af87a10f66005c2ca85230f521ed401bc7b70a2e348c28a4035801208c200fc00904a9003e007801e806700d4133802d8066049c3f087e3005a1f9401a87a30a8e1f6c2f08271027100d601687e5006a00dc3ed82a30bc21f840d687e2806f005c2ac826b006500d600b80330bce156405b403380661f6c3ec81490fc20ea401a86db029e02e201ac02d0fca1f843ec866d0fc500ce00b87d90fc200cc01687e5006e029a016c02d0fc21f5c00e87e7011200d43ec878309721f6c3ef83a70fc609743ee40358fc200743f380890fae00d425b87db0c821e8c2a6804c806b1f7c0aa87dc80670bec3ef40278af2009a018c46b002d00a601280050fb500860048028802f008400b402d8ade00243e98017064e1e8c34885b704b2005c00487d3064e1e8c34885e90fb6125424e85b70bae1f7c1518431069a1c9c3c9868f05aa159c3ea87bb07a61f8a014c8610051009e28b807e804b00243f783270f59008600280208027004c0138c99006200b400185bf0b6e004c012802707ba10cc1ba808b00d60f1c019858f0a7d00b608f8035000610ac05d82a70dbe020c22284f5005900c60098c990c0a009c018812f006a000c0338321042a015406b861d005500c60098c9900c200c427680028063181401280270486100c1c5803500060194672815f060a00e4150833b00ce083445f40298fa60c9c3d140218012097a00ec00900bd006e61c821117d1005e004865e802b06dc0f280050c3d004602381e903c1003e15982af0f9d002600780090e8d003e0078015002217c4306860b000a176c004801705f61a640938ccd01aa006c224808f017a35c41c1401b802217c4007800508f10056008800f05ae176c1c485f1000a002400b82fb003a006c034804b102e174c00a81d508be00a41ce831b07ee12743cc83d910650056004800f000a004416b801b00d2205c2e9801d0096005c34c82fb0be2176c01182c1013e00ac18586cf05a619442488541080a35ec2bb8015061212ac4194015916600c44714011801e004434c80050012005a008c00f05ae008466d8345040617bc002801508be15a42298009002e1644297803b0b821814008803d06061b7c1cf403d800a083c23d403b8bde00240078005002e00ec010801509b6336c10982d70bb607cc0f4831901f210ec266403b801e008410982d719b60d1411385ef000a00542298269097a01cc06484488043003c00d80d5001e0b5c1a282010012001400b85db0c8a01dc07d822d033e0264029401f8f6e0ac43d0401d8426003a00dccdb001d005e05a883e8023170c06e400f8022003c004883e80230024286400f80120ff429d400d80f6086410a8be68013003c006874b002e007416b800d0bb6004400785ef003e006c229821319b6040c01e845f08c20e241df85b30c1604ac06e85ff0012019401c8003006a0e3c05480a2803f17bc00b801d05ae0034008800f0036114c1098cdb002a071c07e8345044e0214421801f019211140bb401f803e207200dc5ef003a0b5c207801d0036084c0ee81c705ae336c1a282270402003400780170bb6004404d863701f616cc0bb80491086145c222880f00420e9c03540218742017200dc01d05ae004400d85a6803f00ec407401b803a0b5c0088cdb04260d14087802a802f005c006800f00220fba00bc03f003a0b5c00b801b003e15c410981dd0bb6075466d82530be20034008802102060b9418685b301ba002408d403f803a0b5c00b801f042607742ed81d519b6094c0e3800d0022003c229809b00d2067c2d98c990092014c2cb829d0a9a1dca00bc5ef003a007c10981d503ba336c07e82d7001a176c008800f068a089c02b84bf0cd201c403980170446087c5f2827b179200fc08180c9073202745f7403f833e18d45e88bcf02b21e7a00bc00d001e007400f8cdb0426075402b84bf05ae0d14113866900e603f40e3801b002e00fc407805b0746207200bc213033e034400b8c2480af114c02b405b949e298c02d8a80807f176c27081f1007d01c646f88d300b6236200dc01d05ae0034008801b00e2084c66d804b00ea0b5c2ed82130be2117c23083890b66182c06e800902ed01d601581b280e300340088493004101a6083808c8037003400884930035015e10982d7068a089c2ed864509e20a5403a80fa8037007416b800d001e008422984bf0cd20d142788295007e14ac00d8c6a807b17bc00a4021803a007c10981dd19b60b5c00685db001e008430280fb013603ca010c213038e012402b401f803e17bc008801d05ae0c5c015804b19b6007200fc213003b0044133800d807a02bc00e85eb0022008416b800d05f615ea006c069003a003400f821303c2336c08985910aaa0302034c1270bd6050a010c03d0022003401085eb00e201f466680c309720edc39f83a90aaa0494052800d00d202c405082c7012a109403c407d99960f9401e4071807a004439a404d809a1f8a01ec5eb018615542f5803d0186150466684b9093a01c403e8cdb01fa084c0e38093012e0ea40d440939032206c2bc81c880fb00442c1803d05f6) (ReplayFast.packedGroup 5 0x170c820074193802109f6000400b80350059000600b82e90042081c17d8029000a00040018087000e00dc02740078042001c00580090fea1e541ae80310a8200cc1a387f6800f00140018087056a012c174802105f600a400081f3002a096a002c20700b1000e00482e900420bec0148475097200cc006800100060884181800f077a006a001c00d0006018c1038ccb0581000e174802105f600a4000820708ea12e40278007038e332c0024001840e00240018013005e13ac0004007801211d46658023038e00341038021097200cc0278221001e006c00c859f003e001a007c3a50759001610382c1001e0012006c2e900420bec014820708ea12e401885f90bb600240138ccb0a5e149c0118011004a00342e48cbb036a012c05580bf01ea00ac1f381f2804b000c009806d00a21214000400d840e008423a800905f600c42fc8ccb0046004429382e90052176c0df829f0b9602ec05f82f9005e13e4275800c802312e4019849d0bb6031c2e182db018a009426d80110a2208d2012c009048e02043fa4021802e0084103800919960092019c0090fd9008600b844300721544103800900421fd415985d1006606ac3f686ef0daa0f6413a8794807300243f94035864600243f984750646002417d803109721fbc2a087ed00821fd2019c55109560112017c0090121009e03780bb0b61005613c8014804b1edc011c3270ff1006610685e2800b11d40188005004a008c61583c9185a14bc031801880470bec2838009000a0ba401480190422193c011812301b20e4408683bd005e311c2428c4a804b0bec0028bd70a0e2f9c004864f0046048c06c82990049007e2a283a709a1007601a801980661edc3d9854500661edc00c87b3003e1ed46918027027a1e8200cc0330f6e007c00e87b500721ec400c84b904d9006600c87b30ba21c6c0bf866d0f5500e600c87b300661edc00e801f00761eb40968038807700643d980330f6e1ed4217872709d100e602187aa803f007c019cccb0039007e01987ab00321ecc3db801f00861ec200fc7b300661eac00c85d1003e1ee409b814f0d4a0bec3d64033803e1ee43c787b30ba2049c3d680330f6200de25c8474806712941ec401d803a1ee200cc03700660d443d3835d0f1e005c37f87ab0c0a0d6c3d085db0f6615143db80190bf61ea43d887af0e9a1ed201bc7b300660d443d3835d0f1e005c37f87ab075218141ad87a10bb600dc3938039038e063418f86db0f5a053c01d8cdb0f4a0a4c1b687af0f6a348c20385fb0f6100ee3d983a901fa06a417d84ab0f6100e63d9803306a21e9c1ae878f0dfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27488 : (runProg 6 (evenMask 217) (s27488,get4 s27488 0) p27488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u40 := (R u104 Z2030 104)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s27488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u115 Z958 115),Z5549,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6983 u95 95),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R Z3121 u92 92)⟩,⟨⟨Z247,Z4977,Z247,Z247⟩,⟨(R Z1124 u94 94),(R Z5848 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2196,Z3524⟩,⟨⟨(R Z461 u12 12),Z5215,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6192,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3840⟩,⟨⟨(R u7 Z720 7),Z5379,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6520,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4869 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R Z5719 u114 114),Z989,Z989⟩,⟨(R u7 Z1992 7),Z7472,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z316 7),Z5039,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5960,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u36 Z2244 36),Z3645⟩,⟨⟨(R Z515 u12 12),(R Z5271 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6272,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R Z2582 u54 54),Z3879⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5401,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1712,Z6622,Z1712,Z1712⟩,(R u57 Z2939 57),(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1022 u92 92),(R Z5766 u109 109),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u104 Z2059 104),(R Z7656 u95 95),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3373⟩,⟨⟨(R u71 Z333 71),(R Z5107 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u96 96),Z6032,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2292 u76 76) u100 100),Z3735⟩,⟨⟨Z620,(R (R Z5299 u114 114) u117 117),Z620,Z620⟩,⟨(R Z1470 u61 61),Z6352,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2666,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩,⟨⟨(R u65 Z853 65),Z5455,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u115 Z1808 115),Z6704,(R u115 Z1808 115),(R u115 Z1808 115)⟩,(R u121 Z2959 121),(R (R Z4773 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4946 u114 114),Z141,Z141⟩,⟨Z1077,(R Z5811 u117 117),Z1077,Z1077⟩,⟨(R u121 Z2123 121),Z7801,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3443⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5179 u114 114) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u121 Z1276 121),Z6108,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2394 126),Z3803⟩,⟨⟨Z663,Z5333,Z663,Z663⟩,⟨(R u62 Z1519 62),Z6440,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2732,Z4274⟩,⟨⟨(R Z913 u114 114),(R Z5481 u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1874,Z6814,Z1874,Z1874⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4793 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4851 u12 12) u76 76) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),(R Z5564 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u104 Z1952 104),Z7149,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z269,(R Z5017 u117 117),Z269,Z269⟩,⟨Z1129,(R Z5860 u114 114),Z1129,Z1129⟩,Z2219,Z3566⟩,⟨⟨Z483,Z5225,Z483,Z483⟩,⟨(R u28 Z1349 28),Z6212,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2487,Z3860⟩,⟨⟨(R u71 Z733 71),(R Z5384 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1677 1),(R Z6572 u95 95),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R Z2900 u54 54) u64 64),Z4668⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,(R Z5730 u109 109),Z1000,Z1000⟩,⟨(R u7 Z1997 7),(R Z7513 u95 95),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3322⟩,⟨⟨(R u71 Z320 71),(R Z5045 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1177 u95 95),Z5976,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R u36 Z2250 36),Z3658⟩,⟨⟨Z535,(R Z5277 u109 109),Z535,Z535⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6292,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u115 Z2645 115),Z3883⟩,⟨⟨(R u1 Z817 1),(R Z5412 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1726 36),Z6640,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u57 Z2947 57),(R (R Z4757 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4915 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1032,(R Z5776 u114 114),Z1032,Z1032⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z7701 u95 95),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,Z3382⟩,⟨⟨(R u7 Z337 7),Z5148,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1234 u96 96),Z6048,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2310,Z3756⟩,⟨⟨Z628,Z5310,Z628,Z628⟩,⟨(R (R Z1495 u94 94) u95 95),Z6376,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u36 Z2680 36),(R (R Z4042 u12 12) u76 76)⟩,⟨⟨Z875,(R Z5460 u117 117),Z875,Z875⟩,⟨(R u36 Z1822 36),Z6727,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u121 Z2963 121),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4952,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1082,(R (R Z5819 u109 109) u117 117),Z1082,Z1082⟩,⟨(R Z2159 u46 46),Z7849,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3469⟩,⟨⟨(R u1 Z392 1),Z5193,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6128,Z1288,Z1288⟩,(R u63 Z2407 63),Z3820⟩,⟨⟨Z683,Z5338,Z683,Z683⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z6460 u95 95),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R (R Z2741 u54 54) u61 61),Z4307⟩,⟨⟨Z917,(R Z5490 u117 117),Z917,Z917⟩,⟨Z1885,(R Z6848 u95 95),Z1885,Z1885⟩,(R u121 Z3047 121),(R (R Z4799 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4859 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z978 28),(R Z5574 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1960,(R Z7258 u95 95),Z1960,Z1960⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨Z294,Z5027,Z294,Z294⟩,⟨(R u7 Z1141 7),Z5898,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2230,Z3594⟩,⟨⟨(R Z487 u76 76),Z5259,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1359,Z6236,Z1359,Z1359⟩,(R u104 Z2498 104),Z3866⟩,⟨⟨(R u71 Z746 71),(R Z5390 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z6588 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2911,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4881 u12 12) u76 76) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5748 u117 117),Z1008,Z1008⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7572,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3335⟩,⟨⟨(R u71 Z325 71),Z5057,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u32 Z1197 32),(R Z5996 u95 95),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u36 Z2259 36),Z3677⟩,⟨⟨(R Z543 u76 76),(R Z5285 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6308,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u115 Z2655 115),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u1 Z828 1),Z5421,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1756,Z6660,Z1756,Z1756⟩,(R u121 Z2951 121),(R (R Z4761 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5786,Z1049,Z1049⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z7778 u95 95),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,Z3388⟩,⟨⟨(R u71 Z361 71),Z5154,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R Z6068 u95 95),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2319 u46 46) u61 61),Z3763⟩,⟨⟨(R Z650 u109 109),(R Z5319 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6400,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R u36 Z2685 36),(R Z4168 u114 114)⟩,⟨⟨Z891,Z5466,Z891,Z891⟩,⟨(R u36 Z1832 36),Z6789,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4968,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u54 54),(R (R Z5825 u109 109) u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2175,Z3498⟩,⟨⟨(R u65 Z415 65),(R Z5200 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1300 28),Z6160,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2448 u109 109) u127 127),Z3828⟩,⟨⟨(R Z703 u94 94),(R Z5369 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z6480,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,(R u126 Z2813 126),(R Z4390 u109 109)⟩,⟨⟨(R Z940 u51 51),(R Z5497 u114 114),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1895,Z6861,Z1895,Z1895⟩,(R u121 Z3060 121),(R (R (R Z4805 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z984 28),Z5584,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1969,(R Z7366 u95 95),Z1969,Z1969⟩,(R u63 Z3231 63)⟩,⟨⟨Z298,(R Z5033 u109 109),Z298,Z298⟩,⟨(R u7 Z1148 7),Z5930,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2239,Z3619⟩,⟨⟨(R Z492 u76 76),Z5266,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6252,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u121 (R u115 Z2547 115) 121),Z3875⟩,⟨⟨(R u32 Z774 32),(R Z5395 u109 109),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1701 65),Z6604,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u104 Z2923 104),(R (R (R Z4745 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4887 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1018 u92 92),Z5758,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2021 71),(R Z7597 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨(R u71 Z329 71),Z5079,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1215,Z6016,Z1215,Z1215⟩,Z2280,Z3712⟩,⟨⟨Z606,(R Z5290 u109 109),Z606,Z606⟩,⟨Z1459,Z6328,Z1459,Z1459⟩,(R u115 Z2662 115),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5427 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6672,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u121 Z2955 121),(R (R Z4766 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4938,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5794 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2095 57),(R Z7792 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),Z5163,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z6092,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u126 Z2388 126),Z3780⟩,⟨⟨Z654,Z5324,Z654,Z654⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6420,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R u115 Z2701 115),Z4197⟩,⟨⟨Z902,(R Z5475 u114 114),Z902,Z902⟩,⟨(R (R u36 Z1839 36) u40 40),Z6798,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4972,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1109,(R Z5835 u109 109),Z1109,Z1109⟩,Z2186,Z3505⟩,⟨⟨(R u65 Z424 65),Z5205,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1322,Z6180,Z1322,Z1322⟩,(R (R Z2453 u109 109) u127 127),Z3832⟩,⟨⟨(R u7 Z710 7),(R Z5374 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6500 u95 95),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u63 Z2827 63),(R Z4408 u117 117)⟩,⟨⟨Z945,(R Z5534 u109 109),Z945,Z945⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6892 u95 95),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,Z3105,(R (R Z4810 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4824 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u115 Z961 115),(R Z5551 u109 109),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7005 u95 95),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z259,(R Z5013 u109 109),Z259,Z259⟩,⟨(R Z1126 u94 94),Z5850,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2198,Z3531⟩,⟨⟨Z472,(R Z5216 u114 114),Z472,Z472⟩,⟨Z1341,(R Z6200 u95 95),Z1341,Z1341⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3854⟩,⟨⟨(R u7 Z722 7),Z5380,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z6524,Z1659,Z1659⟩,Z2878,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z990 28),Z5723,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),Z7483,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨(R u7 Z317 7),Z5040,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2245,Z3647⟩,⟨⟨(R Z517 u12 12),(R Z5273 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1396 28),Z6280,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2585 u54 54),Z3880⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5404 u114 114) u117 117),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1720,Z6624,Z1720,Z1720⟩,(R u57 Z2940 57),(R (R Z4752 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5770 u117 117),Z1023,Z1023⟩,⟨(R u104 Z2064 104),(R Z7658 u95 95),(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3375⟩,⟨⟨Z334,(R Z5111 u117 117),Z334,Z334⟩,⟨Z1231,Z6036,Z1231,Z1231⟩,(R (R Z2293 u76 76) u100 100),Z3737⟩,⟨⟨Z621,(R Z5301 u114 114),Z621,Z621⟩,⟨(R Z1471 u61 61),Z6356,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2677,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5456 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u100 100),Z6706,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2960 121),(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4948 u117 117),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1078,(R Z5812 u117 117),Z1078,Z1078⟩,⟨(R u121 Z2125 121),Z7813,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3445⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5180 u114 114),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1277 121),Z6112,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2401,Z3805⟩,⟨⟨(R Z675 u46 46),(R Z5334 u114 114),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1520 62),Z6444,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2735,(R Z4282 u109 109)⟩,⟨⟨(R Z914 u114 114),(R (R Z5484 u109 109) u117 117),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1876,Z6832,Z1876,Z1876⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5566 u114 114),Z973,Z973⟩,⟨(R u104 Z1953 104),Z7223,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u126 Z3197 126)⟩,⟨⟨Z270,Z5018,Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5869 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2220,Z3570⟩,⟨⟨Z484,(R Z5227 u109 109),Z484,Z484⟩,⟨Z1352,Z6224,Z1352,Z1352⟩,(R u104 Z2489 104),Z3861⟩,⟨⟨(R u71 Z736 71),(R Z5386 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),(R Z6576 u95 95),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z4716 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),Z35,Z35⟩,⟨Z1002,(R (R Z5739 u114 114) u117 117),Z1002,Z1002⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7514,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3323⟩,⟨⟨(R u71 Z321 71),(R Z5051 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5980,Z1182,Z1182⟩,(R u36 Z2253 36),Z3663⟩,⟨⟨Z538,Z5278,Z538,Z538⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6296,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u115 Z2646 115),Z3884⟩,⟨⟨(R u1 Z823 1),(R Z5413 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,Z6644,Z1729,Z1729⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4758 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4922,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5777 u114 114),Z1044,Z1044⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z7702 u95 95),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),(R Z5149 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z6052,Z1235,Z1235⟩,Z2313,Z3759⟩,⟨⟨Z631,Z5316,Z631,Z631⟩,⟨(R (R Z1496 u94 94) u95 95),Z6380,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2681,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z877,Z5462,Z877,Z877⟩,⟨(R u36 Z1826 36),Z6753,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u121 Z2964 121),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4958 u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1087,(R Z5820 u109 109),Z1087,Z1087⟩,⟨(R Z2161 u46 46),Z7850,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3470⟩,⟨⟨(R u1 Z398 1),Z5197,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1289 28),(R Z6136 u95 95),(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u63 Z2413 63),Z3823⟩,⟨⟨(R Z699 u94 94),Z5363,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 Z1558 32),Z6464,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R (R Z2743 u54 54) u61 61),Z4313⟩,⟨⟨Z919,Z5491,Z919,Z919⟩,⟨Z1888,(R Z6852 u95 95),Z1888,Z1888⟩,(R u121 Z3048 121),(R (R Z4802 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4860 u12 12) u76 76) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z5575 u114 114),Z980,Z980⟩,⟨(R u104 Z1962 104),(R Z7261 u95 95),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u63 Z3228 63)⟩,⟨⟨Z295,(R Z5029 u109 109),Z295,Z295⟩,⟨(R u7 Z1143 7),Z5906,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2233,Z3595⟩,⟨⟨(R Z488 u76 76),(R Z5260 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1360,Z6240,Z1360,Z1360⟩,(R Z2503 u128 128),Z3868⟩,⟨⟨(R u71 Z749 71),(R (R Z5391 u109 109) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z6592 u95 95),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u104 Z2914 104),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1012,(R Z5753 u109 109),Z1012,Z1012⟩,⟨(R u71 Z2016 71),Z7580,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R Z5067 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u32 Z1200 32),Z6000,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2269,Z3707⟩,⟨⟨(R Z544 u76 76),(R (R Z5286 u109 109) u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1450,(R Z6316 u95 95),Z1450,Z1450⟩,(R u115 Z2658 115),(R (R Z3978 u12 12) u76 76)⟩,⟨⟨(R u1 Z830 1),Z5422,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6661,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2952 121),(R (R (R Z4762 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R (R Z5790 u109 109) u114 114),Z1051,Z1051⟩,⟨Z2083,(R Z7783 u95 95),Z2083,Z2083⟩,Z3412⟩,⟨⟨(R u71 Z362 71),Z5155,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),Z6072,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R (R Z2320 u46 46) u61 61),Z3775⟩,⟨⟨(R Z651 u109 109),Z5320,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u62 Z1507 62),Z6404,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u36 Z2686 36),(R Z4174 u117 117)⟩,⟨⟨Z892,(R Z5469 u117 117),Z892,Z892⟩,⟨(R u36 Z1833 36),Z6791,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4784 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4969,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R (R Z5826 u109 109) u114 114),Z1103,Z1103⟩,Z2177,Z3500⟩,⟨⟨(R u65 Z418 65),Z5201,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1302 28),Z6168,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2450 u109 109) u127 127),Z3829⟩,⟨⟨(R Z704 u94 94),Z5370,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 Z1608 32),Z6484,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u126 Z2818 126),(R Z4392 u109 109)⟩,⟨⟨(R Z941 u51 51),(R Z5503 u117 117),(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1897,Z6865,Z1897,Z1897⟩,Z3071,(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4865 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,Z5715,Z986,Z986⟩,⟨Z1975,(R Z7457 u95 95),Z1975,Z1975⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z5034 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5942,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2241,Z3620⟩,⟨⟨Z493,Z5268,Z493,Z493⟩,⟨(R Z1391 u92 92),(R Z6260 u95 95),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 (R u115 Z2548 115) 121),Z3876⟩,⟨⟨(R Z780 u12 12),(R Z5397 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z6614,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2926 u128 128),(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,Z5759,Z1019,Z1019⟩,⟨(R u71 Z2022 71),(R Z7601 u95 95),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨(R u71 Z330 71),(R Z5080 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1220,Z6020,Z1220,Z1220⟩,(R Z2289 u100 100),Z3713⟩,⟨⟨Z609,(R Z5294 u117 117),Z609,Z609⟩,⟨Z1461,Z6340,Z1461,Z1461⟩,(R u115 Z2663 115),(R (R Z3992 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5428,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6694,Z1765,Z1765⟩,(R u121 Z2956 121),(R (R Z4768 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1074 u117 117),Z5799,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2112 121),(R Z7793 u95 95),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3425⟩,⟨⟨(R u71 Z366 71),(R (R Z5168 u109 109) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z6096,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u126 Z2390 126),Z3782⟩,⟨⟨Z655,Z5325,Z655,Z655⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6424,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2710,Z4200⟩,⟨⟨Z904,(R Z5477 u117 117),Z904,Z904⟩,⟨(R (R u36 Z1844 36) u40 40),Z6803,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4790 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4973 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z5839 u114 114) u117 117),Z1114,Z1114⟩,Z2187,Z3519⟩,⟨⟨(R u65 Z427 65),Z5206,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6182,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2454,Z3833⟩,⟨⟨(R u7 Z713 7),Z5375,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1614 32),Z6504,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u63 Z2839 63),Z4416⟩,⟨⟨(R u115 Z947 115),(R Z5538 u117 117),(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6923 u95 95),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R Z3118 u128 128),(R (R Z4811 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4849 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R Z5559 u109 109),Z964,Z964⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7059 u95 95),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z267,Z5014,Z267,Z267⟩,⟨(R Z1127 u94 94),(R (R Z5857 u114 114) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2207,Z3534⟩,⟨⟨Z473,(R Z5218 u117 117),Z473,Z473⟩,⟨(R u28 Z1346 28),Z6204,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u104 Z2482 104),Z3858⟩,⟨⟨(R u7 Z723 7),(R Z5382 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z6528,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2885,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4872 u12 12) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z997,(R (R Z5728 u109 109) u117 117),Z997,Z997⟩,⟨(R u7 Z1995 7),Z7484,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨(R u71 Z318 71),(R (R Z5043 u114 114) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z5968,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u36 Z2247 36),Z3649⟩,⟨⟨(R Z518 u12 12),Z5274,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1398 28),Z6284,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2586 u54 54),Z3881⟩,⟨⟨Z811,(R Z5405 u114 114),Z811,Z811⟩,⟨(R u36 Z1723 36),Z6628,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u57 Z2945 57),(R (R Z4753 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4901 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5772,Z1025,Z1025⟩,⟨(R u104 Z2070 104),(R Z7659 u95 95),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3376⟩,⟨⟨(R u7 Z335 7),(R Z5140 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u96 96),Z6040,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2294 u76 76) u100 100),Z3738⟩,⟨⟨Z623,(R Z5307 u117 117),Z623,Z623⟩,⟨(R Z1472 u61 61),Z6360,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u36 Z2678 36),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5457,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1820 36),Z6708,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u121 Z2961 121),(R (R Z4775 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4949,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1079,Z5814,Z1079,Z1079⟩,⟨Z2145,Z7815,Z2145,Z2145⟩,Z3452⟩,⟨⟨Z387,(R Z5181 u114 114),Z387,Z387⟩,⟨(R u121 Z1279 121),Z6120,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2402,Z3806⟩,⟨⟨Z679,(R Z5336 u117 117),Z679,Z679⟩,⟨(R u32 Z1554 32),Z6448,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2738,(R Z4292 u114 114)⟩,⟨⟨(R Z915 u114 114),(R Z5485 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1877,Z6835,Z1877,Z1877⟩,(R u57 Z3034 57),(R (R Z4796 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z975 28),(R Z5568 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z1954 104),Z7232,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u126 Z3198 126)⟩,⟨⟨Z292,Z5019,Z292,Z292⟩,⟨(R u7 Z1135 7),Z5878,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2222,Z3589⟩,⟨⟨Z485,(R Z5229 u114 114),Z485,Z485⟩,⟨Z1353,Z6228,Z1353,Z1353⟩,(R u104 Z2491 104),Z3862⟩,⟨⟨(R u71 Z740 71),Z5387,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z6580 u95 95),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1003,(R Z5741 u114 114),Z1003,Z1003⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7515,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3325⟩,⟨⟨(R u71 Z322 71),(R Z5052 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u32 Z1187 32),Z5984,(R u32 Z1187 32),(R u32 Z1187 32)⟩,Z2254,Z3672⟩,⟨⟨(R Z540 u76 76),(R Z5281 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6300,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R u115 Z2648 115),Z3885⟩,⟨⟨(R u1 Z825 1),Z5415,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1732,Z6648,Z1732,Z1732⟩,(R u121 Z2949 121),(R (R Z4759 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4923,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5783 u117 117),Z1046,Z1046⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z7772 u95 95),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,Z3385⟩,⟨⟨(R u7 Z340 7),(R Z5151 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),Z6056,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2316 u46 46) u61 61),Z3760⟩,⟨⟨(R Z647 u109 109),Z5317,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6392,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u36 Z2682 36),Z4128⟩,⟨⟨Z879,Z5464,Z879,Z879⟩,⟨(R u36 Z1827 36),(R Z6755 u95 95),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2965,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4962 u117 117),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1088,(R Z5821 u109 109),Z1088,Z1088⟩,(R Z2162 u46 46),Z3471⟩,⟨⟨(R u1 Z404 1),Z5198,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1291 28),Z6144,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u63 Z2415 63),Z3826⟩,⟨⟨(R Z701 u94 94),(R Z5365 u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6468,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R (R Z2744 u54 54) u61 61),Z4316⟩,⟨⟨Z922,(R (R Z5495 u114 114) u117 117),Z922,Z922⟩,⟨Z1893,Z6856,Z1893,Z1893⟩,(R u121 (R u115 Z3058 115) 121),(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4861 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z981 28),(R Z5581 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1963 104),(R Z7264 u95 95),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u63 Z3229 63)⟩,⟨⟨Z296,(R (R Z5030 u109 109) u114 114),Z296,Z296⟩,⟨(R u7 Z1145 7),Z5910,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2236,Z3596⟩,⟨⟨(R Z490 u76 76),(R Z5262 u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6244,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,Z2507,Z3873⟩,⟨⟨(R Z754 u95 95),(R (R Z5393 u109 109) u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u65 Z1698 65),(R Z6596 u95 95),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u104 Z2916 104),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1015,Z5754,Z1015,Z1015⟩,⟨(R u71 Z2018 71),Z7581,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3341⟩,⟨⟨(R u71 Z327 71),(R Z5069 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1205,Z6004,Z1205,Z1205⟩,Z2271,Z3708⟩,⟨⟨Z599,(R (R Z5288 u109 109) u117 117),Z599,Z599⟩,⟨Z1453,Z6320,Z1453,Z1453⟩,(R u115 Z2660 115),(R (R Z3980 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5423 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6664,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2953 121),(R (R (R Z4764 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4931 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R (R Z5792 u109 109) u117 117),Z1054,Z1054⟩,⟨(R u57 Z2086 57),(R Z7785 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3413⟩,⟨⟨(R u71 Z363 71),(R Z5157 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1254 57),Z6076,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2321 u61 61),Z3776⟩,⟨⟨Z652,(R Z5321 u114 114),Z652,Z652⟩,⟨(R u62 Z1509 62),Z6408,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u115 Z2697 115),Z4178⟩,⟨⟨Z895,Z5471,Z895,Z895⟩,⟨(R u36 Z1834 36),Z6793,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4785 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4970,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5832 u109 109) u117 117),Z1105,Z1105⟩,Z2183,Z3501⟩,⟨⟨(R u65 Z421 65),(R Z5202 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,Z6172,Z1305,Z1305⟩,(R (R Z2451 u109 109) u127 127),Z3830⟩,⟨⟨Z705,Z5371,Z705,Z705⟩,⟨(R u32 Z1609 32),Z6488,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R (R Z2821 u114 114) u117 117),(R Z4405 u117 117)⟩,⟨⟨(R Z942 u51 51),(R Z5504 u117 117),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1898,Z6867,Z1898,Z1898⟩,(R u28 Z3091 28),(R (R (R Z4807 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4866 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z987 28),(R Z5717 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,(R Z7458 u95 95),Z1977,Z1977⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z309 7),(R Z5036 u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z5950,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2242,Z3642⟩,⟨⟨Z509,(R Z5269 u109 109),Z509,Z509⟩,⟨(R (R Z1392 u92 92) u95 95),Z6264,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,Z2563,Z3877⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5399 u117 117),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1704 65),Z6616,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2933 57),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1020 u92 92),(R (R Z5764 u109 109) u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2023 71),(R Z7604 u95 95),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨(R u71 Z331 71),Z5081,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1221,Z6024,Z1221,Z1221⟩,(R (R Z2290 u76 76) u100 100),Z3719⟩,⟨⟨Z615,Z5295,Z615,Z615⟩,⟨Z1464,Z6344,Z1464,Z1464⟩,(R u115 Z2664 115),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5429,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u51 51),Z6696,(R Z1791 u51 51),(R Z1791 u51 51)⟩,(R u121 Z2957 121),(R (R Z4769 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4944 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1075 u117 117),Z5800,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2117 121),(R Z7796 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3427⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5170 u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1271 121),Z6100,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u126 Z2391 126),Z3783⟩,⟨⟨Z657,Z5330,Z657,Z657⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6428,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R Z2718 u100 100) u114 114),(R Z4240 u117 117)⟩,⟨⟨Z907,Z5478,Z907,Z907⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4791 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4975 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z5840 u114 114),Z1121,Z1121⟩,Z2188,Z3521⟩,⟨⟨Z440,Z5208,Z440,Z440⟩,⟨(R (R Z1337 u92 92) u94 94),Z6184,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3837⟩,⟨⟨(R u7 Z716 7),(R Z5376 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6508,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R Z2848 u51 51),Z4548⟩,⟨⟨(R u115 Z950 115),(R Z5545 u114 114),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6937 u95 95),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R (R Z3119 u92 92) u128 128),(R (R Z4816 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4850 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,(R (R Z5562 u109 109) u117 117),Z970,Z970⟩,⟨(R u104 Z1951 104),(R Z7073 u95 95),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u62 Z3190 62)⟩,⟨⟨Z268,(R Z5015 u114 114),Z268,Z268⟩,⟨(R Z1128 u94 94),(R (R Z5858 u114 114) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2212,Z3545⟩,⟨⟨Z476,Z5220,Z476,Z476⟩,⟨(R u28 Z1347 28),Z6208,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u104 Z2485 104),Z3859⟩,⟨⟨(R u7 Z725 7),Z5383,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4874 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,(R Z5729 u109 109),Z999,Z999⟩,⟨(R u7 Z1996 7),Z7490,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3321⟩,⟨⟨(R u71 Z319 71),(R Z5044 u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),Z5972,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2248,Z3653⟩,⟨⟨Z519,Z5275,Z519,Z519⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6288,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u115 Z2643 115),Z3882⟩,⟨⟨(R u1 Z814 1),(R Z5406 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1724 36),Z6632,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u57 Z2946 57),(R (R Z4754 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4904,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R (R Z5775 u114 114) u117 117),Z1027,Z1027⟩,⟨(R u104 Z2072 104),(R Z7698 u95 95),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),(R Z5144 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u96 96),Z6044,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2306,Z3739⟩,⟨⟨Z625,(R Z5308 u117 117),Z625,Z625⟩,⟨Z1490,(R Z6368 u95 95),Z1490,Z1490⟩,Z2679,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩,⟨⟨Z864,(R Z5458 u114 114),Z864,Z864⟩,⟨(R u36 Z1821 36),Z6712,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u121 Z2962 121),(R (R (R Z4776 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4950,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1081,(R (R Z5817 u109 109) u114 114),Z1081,Z1081⟩,⟨(R Z2157 u46 46),Z7828,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3458⟩,⟨⟨(R u1 Z389 1),Z5190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z6124,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 Z2404 63),Z3808⟩,⟨⟨Z680,Z5337,Z680,Z680⟩,⟨(R u32 Z1555 32),Z6452,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R Z2740 u54 54) u61 61),Z4305⟩,⟨⟨(R Z916 u114 114),(R Z5486 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1879,Z6836,Z1879,Z1879⟩,(R u121 (R u115 Z3046 115) 121),(R (R Z4797 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4857 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R Z5573 u114 114) u117 117),Z976,Z976⟩,⟨Z1959,(R Z7257 u95 95),Z1959,Z1959⟩,(R u126 Z3207 126)⟩,⟨⟨Z293,(R Z5025 u117 117),Z293,Z293⟩,⟨(R u7 Z1137 7),Z5886,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2225,Z3591⟩,⟨⟨Z486,(R Z5231 u117 117),Z486,Z486⟩,⟨Z1358,Z6232,Z1358,Z1358⟩,(R u104 Z2495 104),Z3863⟩,⟨⟨(R u71 Z742 71),Z5388,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z6585 u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u104 Z2910 104),(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R Z5747 u117 117),Z1006,Z1006⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7519,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3331⟩,⟨⟨(R u71 Z324 71),Z5054,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u32 Z1193 32),Z5988,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u36 Z2256 36),Z3675⟩,⟨⟨(R Z541 u76 76),Z5283,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1409 28),Z6304,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u115 Z2649 115),Z3886⟩,⟨⟨(R u1 Z827 1),Z5420,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1743,Z6652,Z1743,Z1743⟩,(R u121 Z2950 121),(R (R (R Z4760 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4926,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R Z5784 u117 117),Z1047,Z1047⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z7774 u95 95),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,Z3386⟩,⟨⟨(R u7 Z342 7),(R Z5153 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z6060,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2318 u46 46) u61 61),Z3762⟩,⟨⟨(R Z649 u109 109),Z5318,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1498 u94 94),Z6396,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u36 Z2683 36),Z4134⟩,⟨⟨Z882,(R Z5465 u109 109),Z882,Z882⟩,⟨(R u36 Z1828 36),Z6775,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4963,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1098 u54 54),(R (R (R Z5824 u109 109) u114 114) u117 117),(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2166,Z3472⟩,⟨⟨(R u1 Z405 1),Z5199,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1299 28),Z6148,(R u28 Z1299 28),(R u28 Z1299 28)⟩,Z2434,Z3827⟩,⟨⟨(R Z702 u94 94),(R Z5367 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1566 63),Z6472,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2812 126),Z4364⟩,⟨⟨Z938,(R Z5496 u114 114),Z938,Z938⟩,⟨Z1894,Z6859,Z1894,Z1894⟩,(R u121 (R u115 Z3059 115) 121),(R (R Z4804 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,(R Z5582 u117 117),Z982,Z982⟩,⟨(R u104 Z1966 104),(R Z7298 u95 95),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u63 Z3230 63)⟩,⟨⟨Z297,(R (R Z5032 u109 109) u117 117),Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5918 u95 95),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2238,Z3617⟩,⟨⟨Z491,(R Z5264 u117 117),Z491,Z491⟩,⟨(R (R Z1389 u92 92) u95 95),Z6248,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u57 Z2512 57),Z3874⟩,⟨⟨Z758,(R Z5394 u109 109),Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z6600 u95 95),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u104 Z2920 104),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4886 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1017 u92 92),(R Z5757 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2019 71),Z7584,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u71 Z328 71),Z5078,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1209,Z6008,Z1209,Z1209⟩,Z2274,Z3710⟩,⟨⟨Z605,(R Z5289 u109 109),Z605,Z605⟩,⟨Z1455,Z6324,Z1455,Z1455⟩,(R u115 Z2661 115),(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5425 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6668,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u121 Z2954 121),(R (R Z4765 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5793 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z7791 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3417⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5161 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1265 121),Z6080,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u126 Z2386 126),Z3778⟩,⟨⟨Z653,(R Z5323 u117 117),Z653,Z653⟩,⟨(R u62 Z1510 62),(R Z6416 u95 95),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u115 Z2699 115),Z4192⟩,⟨⟨Z901,Z5474,Z901,Z901⟩,⟨(R u36 Z1838 36),Z6795,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4788 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,(R (R Z5833 u109 109) u117 117),Z1108,Z1108⟩,Z2185,Z3503⟩,⟨⟨(R u65 Z422 65),(R Z5204 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z6176,Z1313,Z1313⟩,(R Z2452 u127 127),Z3831⟩,⟨⟨(R u7 Z707 7),Z5373,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6492,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2825,(R Z4406 u117 117)⟩,⟨⟨(R Z943 u51 51),Z5506,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R Z1919 u109 109),Z6879,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R Z3092 u64 64),(R (R (R Z4809 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4868 u12 12) u76 76) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u28 Z988 28),Z5718,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),Z7466,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z5038 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),Z5956,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2243,Z3644⟩,⟨⟨(R Z514 u12 12),Z5270,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1393 u95 95),Z6268,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R Z2581 u54 54),Z3878⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5400,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1706,Z6620,Z1706,Z1706⟩,(R u57 Z2936 57),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4892 u12 12) u76 76) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1021 u92 92),(R Z5765 u109 109),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u104 Z2058 104),(R Z7654 u95 95),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3372⟩,⟨⟨(R u71 Z332 71),Z5088,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u96 96),Z6028,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R Z2291 u76 76),Z3733⟩,⟨⟨Z618,Z5296,Z618,Z618⟩,⟨(R Z1469 u61 61),Z6348,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u115 Z2665 115),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5454,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u115 Z1805 115),Z6700,(R u115 Z1805 115),(R u115 Z1805 115)⟩,(R u121 Z2958 121),(R (R Z4770 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,(R Z5804 u114 114),Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z7799,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3428⟩,⟨⟨(R u71 Z368 71),Z5176,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),Z6104,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2393 126),Z3801⟩,⟨⟨Z658,(R Z5332 u109 109),Z658,Z658⟩,⟨(R u62 Z1518 62),Z6438,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2731,Z4248⟩,⟨⟨(R Z912 u114 114),Z5479,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1873,Z6810,Z1873,Z1873⟩,(R u57 Z3022 57),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4976,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5841 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2189,Z3522⟩,⟨⟨Z459,Z5212,Z459,Z459⟩,⟨(R Z1339 u94 94),Z6188,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R Z2477 u46 46) u64 64),Z3839⟩,⟨⟨(R u7 Z719 7),(R Z5378 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6512,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u115 Z2857 115),Z4584⟩,⟨⟨(R u115 Z952 115),(R Z5547 u117 117),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1924,(R Z6950 u95 95),Z1924,Z1924⟩,(R (R Z3120 u92 92) u128 128),(R (R Z4817 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27488 ok27488)
