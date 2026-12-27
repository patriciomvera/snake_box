import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 90166933454884) (lf 57349)) (node (lf 855771900802187414) (lf 13422477384) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4765294659) (lf 1103489670777962516) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 855758701360300040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 900799099506311300) (lf 704523) (lf 1071965575314260038) (lf 900799099506311300)) (node (lf 7046750245) (lf 1026920777310191670) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745221) (lf 1103486373048336416) (lf 57730333745221) (lf 57730333745221)) (node (lf 991351) (lf 6272631652368769122316) (lf 991351) (lf 991351))) (node (node (lf 1812127763) (lf 109960223342664) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8412697192288196706376) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1130522265537675312) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 765693307493105684) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 1116978477548617756) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 1130494775062216712) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 630578719991365640) (lf 14832853149) (lf 14832853149)) (node (lf 3522881) (lf 7010510430214329516058) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597573) (lf 3359103) (lf 7453340380972290916390) (lf 1597573)) (node (lf 123705863938193) (lf 15301640278) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704818755) (lf 1130493676490096662) (lf 5704818755) (lf 5704818755)) (node (lf 1941733) (lf 972852292208951304) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 16643981323) (lf 104460584615998) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 7822320309438543102010) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 1130500274499485732) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583272) (lf 8781415867995595816972) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981046450943836164) (lf 1008926169741606923) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460909) (lf 8486511196778003169364) (lf 12953460909) (lf 12953460909)) (node (lf 9002984002601856041108) (lf 1130511271360757822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326231) (lf 81370840432660) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 136350985551916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 1130522262853320712) (lf 12685107373) (lf 12685107373)) (node (lf 6510223393) (lf 675614716265152520) (lf 6510223393) (lf 6510223393)) (node (lf 3342673) (lf 891797393983979546) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 85767678558219) (lf 972870983906623530) (lf 4630585349)) (node (lf 11476983971) (lf 15435907174) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276495052932) (lf 134700241584150) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1933488) (lf 7969660049559096819724) (lf 1933488) (lf 1933488))) (node (node (lf 1695889) (lf 864793392365174842) (lf 1071965570348154950) (lf 1695889)) (node (lf 1351104630041640972) (lf 9150566947541339553850) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 182524299526212) (lf 137999715991588) (lf 182524299526212) (lf 182524299526212)) (node (lf 2007261) (lf 891789699013197836) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 1117018061242564708) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 8412724223781565628506) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882121) (lf 134703328591940) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326241) (lf 7453250300183650320406) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 8486511174787770613804) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 1130496974353940492) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 6125057697579801018376) (lf 15504007363) (lf 15504007363)) (node (lf 3162463) (lf 855785095008075808) (lf 3162463) (lf 3162463)))) (node (node (node (lf 7231862348606289805445) (lf 1026915282369413164) (lf 1071953475720052784) (lf 7231862348606289805445)) (node (lf 1368103) (lf 8265006136212335362102) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 1130514567479771162) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023635) (lf 7010456379322219577356) (lf 2023635) (lf 2023635))) (node (node (lf 2214731785) (lf 900825487650652224) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 105560230510656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1130500274902138922) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 7231817312605183361044) (lf 3252619) (lf 3252619))) (node (node (lf 12416360585) (lf 7379517370382741323804) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322647) (lf 138001460928574) (lf 135802505322647) (lf 135802505322647)) (node (lf 16711885001) (lf 134704670638160) (lf 16711885001) (lf 16711885001)) (node (lf 3424567) (lf 909809593470238742) (lf 3424567) (lf 3424567))) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 1103512759985618956) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 6494019600652427411464) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424615) (lf 747687703466000420) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548869) (lf 3449251) (lf 7453250308979743342630) (lf 548869)) (node (lf 10625756950164884652048) (lf 126457259802696) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644392003) (lf 1130514567077117972) (lf 6644392003) (lf 6644392003)) (node (lf 7047274569) (lf 7453367386077380771848) (lf 7047274569) (lf 7047274569))) (node (node (lf 352267) (lf 15033491552) (lf 118759604551760) (lf 352267)) (node (lf 3288637449) (lf 9150566945342316298294) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852041) (lf 1103492970118201376) (lf 48933703852041) (lf 48933703852041)) (node (lf 974935) (lf 738667311682322444) (lf 974935) (lf 974935))) (node (node (lf 10403094675) (lf 981901273039798283) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 1008916274808094792) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486623812) (lf 138001461477438) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3244303) (lf 101165002522644) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105016045559979) (lf 134702523547656) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008927827197329564) (lf 5903624711100845686792) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227975) (lf 828755800259641370) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 3473791) (lf 7969903258232626429990) (lf 1597575)) (node (lf 15101075617) (lf 123159932829786) (lf 15101075617) (lf 15101075617)) (node (lf 6778691653) (lf 1130500273559961622) (lf 6778691653) (lf 6778691653)) (node (lf 7449960551) (lf 5682263784414951669772) (lf 7449960551) (lf 7449960551))) (node (node (lf 774704907278172292) (lf 837769595577647158) (lf 891820483728162884) (lf 774704907278172292)) (node (lf 783720904639398026) (lf 8412616119798322495546) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 1130507971080994852) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905708437720) (lf 909828289194442764) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537312389) (lf 119853881704459) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 1117009263874359380) (lf 1466419) (lf 1466419)) (node (lf 5973401671) (lf 138001460625470) (lf 5973401671) (lf 5973401671)) (node (lf 3277083) (lf 6125012669280108625942) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1103463281961631756) (lf 12684992669) (lf 12684992669)) (node (lf 15101296856) (lf 7010456377123196321800) (lf 15101296856) (lf 15101296856)) (node (lf 3473749) (lf 972862188887408666) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 1026906486276390940) (lf 891813893100847152) (lf 4630683653)) (node (lf 15235113123) (lf 7822257256844736544822) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1130491477735243802) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 6124994649384040972300) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 102263910219834) (lf 130849266532432) (lf 1302663)) (node (lf 97318390292621) (lf 8043681241621995257920) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 1810621) (lf 909804097522712588) (lf 1810621) (lf 1810621))) (node (node (lf 10134659209) (lf 94568469331996) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091763) (lf 1026940568922259546) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 1103500669249847366) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 792716004769005590) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 105565330604086) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372719) (lf 1130507969470382092) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134604255219359170628) (lf 7231862342004387381256) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3318163) (lf 7969849211738563002400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 12214919222) (lf 104465953325118) (lf 319495)) (node (lf 6912663591) (lf 9150449851752004452406) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 1130522264061280282) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 693631313797922828) (lf 2056371) (lf 2056371))) (node (node (lf 5436088337) (lf 105558888153099) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 9150593972437638709312) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 1130512369530224682) (lf 53331750412361) (lf 53331750412361)) (node (lf 3350935) (lf 6051252713483388846100) (lf 3350935) (lf 3350935))) (node (node (lf 14563942537) (lf 8043618171436002656284) (lf 14563942537) (lf 14563942537)) (node (lf 9076653869361651925142) (lf 1130480481410842632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107521051) (lf 138004682096720) (lf 6107521051) (lf 6107521051)) (node (lf 3440955) (lf 1071939182069088278) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1130488178797658132) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798886) (lf 828759097586614280) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391851) (lf 828759099465662500) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 882806693175001126) (lf 286739)) (node (lf 106113677910173) (lf 119860995244116) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 134700107366420) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 7453376393276635529224) (lf 8121032777) (lf 8121032777))) (node (node (lf 1400971) (lf 15301640203) (lf 130854232637544) (lf 1400971)) (node (lf 1400875) (lf 7822284280641524072506) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1103500666699710496) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986667575) (lf 7305658327697637818380) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 119855827861590) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 981901273039814740) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 134703731900490) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178773) (lf 7305793440084505690132) (lf 3178773) (lf 3178773))) (node (node (lf 102814874558611) (lf 109962706092076) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911211163) (lf 1103489669972656136) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510272543) (lf 666607517010395144) (lf 6510272543) (lf 6510272543)) (node (lf 3195211) (lf 792718202181648410) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 855785095679164458) (lf 1335443)) (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1103489670912180246) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911055) (lf 6272559594774731063308) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 100064886964278) (lf 107759119499332) (lf 385035)) (node (lf 1417261) (lf 8265096210403906191418) (lf 1417261) (lf 1417261)) (node (lf 113263322349706) (lf 1130512369127571492) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905573990584) (lf 7231979437793722482700) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954848892909928580) (lf 1026943867054456843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 119853881704534) (lf 12282388627) (lf 12282388627)) (node (lf 7986667543) (lf 138001460822078) (lf 7986667543) (lf 7986667543)) (node (lf 3440925) (lf 7010483406417541988374) (lf 3440925) (lf 3440925))) (node (node (lf 18143888187405) (lf 864785693569187884) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592315) (lf 1103466580496564236) (lf 4362592315) (lf 4362592315)) (node (lf 123709823844512) (lf 6051252706886319079432) (lf 123709823844512) (lf 123709823844512)) (node (lf 3178841) (lf 6494001599448057430048) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074084997) (lf 11543085067) (lf 855780693203468336) (lf 11074084997)) (node (lf 125905692565667) (lf 8412553067204515938358) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1130494776270176282) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13651122103079349665842) (lf 675616915288408076) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695903) (lf 1008908580172857402) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 9150485886046581620800) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 1130512369261789222) (lf 7449747535) (lf 7449747535)) (node (lf 974911) (lf 972854492306014220) (lf 974911) (lf 974911))) (node (node (lf 12416458903) (lf 116558702215196) (lf 12416458903) (lf 12416458903)) (node (lf 135802505339063) (lf 1026943867457142880) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930389) (lf 1130534361642156102) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 972878684648833046) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 119858981978166) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327662) (lf 1103492968776024076) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 125909316706469) (lf 6272640657369000624136) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 909815091028377632) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 12483387450) (lf 891820490707484740) (lf 1368199)) (node (lf 127005875364007) (lf 8265042165009354391606) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1103472079396962336) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224480056518695862450) (lf 6125039685380314759180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456909) (lf 1008911876090232843) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 8412670170690432434248) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1130522265135022122) (lf 1728595) (lf 1728595)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529))) (node (node (lf 972865490509791368) (lf 8043681221830785957916) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953526455) (lf 1130485978969063432) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 138004682096744) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244351) (lf 7010483408616565243930) (lf 3244351) (lf 3244351))) (node (node (lf 253975) (lf 12885606464) (lf 253975) (lf 253975)) (node (lf 106115557105825) (lf 1103473178103300116) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 891813892295540772) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 972878685722574886) (lf 1106053)) (node (lf 10805813393) (lf 14227947604) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 1130488178931875862) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 8781541966586139164680) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3020136461) (lf 1106026) (lf 891817186803892286) (lf 3020136461)) (node (lf 58827831877675) (lf 8412580091001303466042) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746303684) (lf 1130534359092019232) (lf 118760746303684) (lf 118760746303684)) (node (lf 136356019617974) (lf 828755799320117260) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 7748434236364146507923) (lf 123154631229526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 1117009263874195540) (lf 4362477585) (lf 4362477585)) (node (lf 119311307415701) (lf 134704671424600) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 891794097059708948) (lf 3211543) (lf 3211543))) (node (node (lf 120407194820755) (lf 123156845821996) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150619963546) (lf 1130514566271811592) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12913153246644708950046) (lf 828744803935240200) (lf 12913153246644708950046) (lf 12913153246644708950046)) (node (lf 3178833) (lf 101165405175834) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 837755301926486044) (lf 855777393057972266) (lf 1089541)) (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 134700241387542) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1949932) (lf 7231790286609372577804) (lf 1949932) (lf 1949932))) (node (node (lf 1187979) (lf 1026920779927552054) (lf 8781560015069509140550) (lf 1187979)) (node (lf 26941055082509) (lf 1026922976333447226) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436432453) (lf 137999715794980) (lf 5436432453) (lf 5436432453)) (node (lf 2056429) (lf 855760901994168332) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044238822162438) (lf 123154631311456) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 123152416637014) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1103492972534120516) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305586188) (lf 8265096202707324796972) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 34638576148511) (lf 1103472078054785036) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181492323) (lf 828750301493461000) (lf 7181492323) (lf 7181492323)) (node (lf 3359067) (lf 765699902952259616) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 94563771711499) (lf 7969903263730184568880) (lf 13221601413)) (node (lf 1026915284114751620) (lf 7379562420672666271798) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486173379) (lf 138001058578458) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007251) (lf 6125012663782550487052) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 1035930178205564986) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 9150539929242110165056) (lf 130304007577741) (lf 130304007577741)) (node (lf 647239) (lf 1130522264866586662) (lf 647239) (lf 647239)) (node (lf 3187075) (lf 6051225691885624573972) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 126454307012636) (lf 14564139159) (lf 14564139159)) (node (lf 105015642841255) (lf 137997837049864) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885013) (lf 1130522267282505802) (lf 16711885013) (lf 16711885013)) (node (lf 3522861) (lf 855766397941694486) (lf 3522861) (lf 3522861))) (node (node (lf 8117414157133615939724) (lf 12214681654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 860289795624386718) (lf 1103500665357533196) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099004218327990436) (lf 7453232278088559411208) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506533) (lf 972865487422292000) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205138888510980100) (lf 13422362635) (lf 107764488405060) (lf 9740205138888510980100)) (node (lf 1035927981531652230) (lf 8265096208204882935862) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 1130496975696117792) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040053) (lf 7305631306099873546252) (lf 2040053) (lf 2040053))) (node (node (lf 792721505079361672) (lf 105560230330375) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228243495) (lf 1026930672914841672) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 1130507971886301232) (lf 14698586323) (lf 14698586323)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320413320) (lf 8265096193911231774748) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136352328261814) (lf 1130491476527284232) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224362949183415074970) (lf 5903588682303826657288) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408193) (lf 6272631660065350516762) (lf 3408193) (lf 3408193))) (node (node (lf 12819112095) (lf 126456722931776) (lf 12819112095) (lf 12819112095)) (node (lf 869299194305052832) (lf 1130500273425743892) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1071983720075411622) (lf 972878683709308936) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359091) (lf 7969876235535350530084) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 972867686445547556) (lf 90117)) (node (lf 1318945) (lf 119860189937736) (lf 1318945) (lf 1318945)) (node (lf 5033730115) (lf 1103490770289606676) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498697) (lf 855758702970912776) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1138699) (lf 1138774) (lf 111063023091786) (lf 1138699)) (node (lf 3288653833) (lf 1035927976699150390) (lf 3288653833) (lf 3288653833)) (node (lf 48933166948361) (lf 1130507970812559392) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 828752500785184780) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 1117002667811340360) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 9150566955237920948296) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 138000521297968) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 792714903646765076) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 8265123215508996046876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 1103475376321282056) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305045) (lf 7969624018563054534664) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 7305658335394219212826) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 3383707) (lf 7453376409769309945894) (lf 1138823)) (node (lf 123708011454621) (lf 15435874390) (lf 123708011454621) (lf 123708011454621)) (node (lf 5704851525) (lf 1103473178237517846) (lf 5704851525) (lf 5704851525)) (node (lf 1941677) (lf 74773770665992) (lf 1941677) (lf 1941677))) (node (node (lf 702640716170477700) (lf 16644137080) (lf 1071961172301447230) (lf 702640716170477700)) (node (lf 102816082665643) (lf 900822185827434554) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107521091) (lf 134702523777060) (lf 6107521091) (lf 6107521091)) (node (lf 1693419988264583256) (lf 7010555458514021908492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312403) (lf 1008926172627337306) (lf 10537312403) (lf 10537312403)) (node (lf 11879686289) (lf 9150593983432754987092) (lf 11879686289) (lf 11879686289)) (node (lf 9003002017000365523092) (lf 1130512370872401982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162395) (lf 1071938082557263892) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 7379517379178834346028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 134699302060040) (lf 12685107357) (lf 12685107357)) (node (lf 53332287299617) (lf 675614717875765256) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 891797395594592282) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 85771235803164) (lf 93465468338218) (lf 1409392645)) (node (lf 12013854883) (lf 136354877866086) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276696404100) (lf 137998776467478) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 974965) (lf 666609717644263436) (lf 974965) (lf 974965))) (node (node (lf 1302667) (lf 900822189384204346) (lf 111057654382666) (lf 1302667)) (node (lf 1351106279510409228) (lf 8486529196882861523002) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 182524299526156) (lf 1130534359360454692) (lf 182524299526156) (lf 182524299526156)) (node (lf 2007229) (lf 8781541968785162420236) (lf 2007229) (lf 2007229))) (node (node (lf 12282224791) (lf 126453166194790) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1008926170412744794) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332425) (lf 1130514570432561222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162407) (lf 765694405394120726) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 8486529189186280128556) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691405495) (lf 134702523580428) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 6272631650169745866760) (lf 15504007331) (lf 15504007331)) (node (lf 3211615) (lf 101165807829024) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1105927) (lf 1035922481624170540) (lf 972874283515314224) (lf 1105927)) (node (lf 3691307043) (lf 8412580088802280210486) (lf 3691307043) (lf 3691307043)) (node (lf 1035941177349128326) (lf 134700509823002) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 7231817308207136849932) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 900825483422728203) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 8265123235300205346880) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 134702523826218) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 7305604288900155785236) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 819740899860201500) (lf 14563844233) (lf 14563844233)) (node (lf 135801968320663) (lf 138001997799494) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117015867454554312) (lf 138003205521488) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522871) (lf 909809595080851478) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 12482953274) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 1130534357749841932) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616103) (lf 7010528434717234380808) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457383) (lf 6494019616045590200356) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 765703203097755686) (lf 155659)) (node (lf 87046201075363972919820304) (lf 13422641224) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 134700107169812) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 882780299124572168) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 15033171979) (lf 12348883024) (lf 614411)) (node (lf 7046832165) (lf 8486529194683838267446) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874249) (lf 1130514567882424352) (lf 57729796874249) (lf 57729796874249)) (node (lf 974903) (lf 6272640659568023879692) (lf 974903) (lf 974903))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 9150593976835685220424) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486623764) (lf 134703329247300) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3260687) (lf 101165002719252) (lf 3260687) (lf 3260687))) (node (node (lf 87421711769747) (lf 1116978477548781596) (lf 87421711769747) (lf 87421711769747)) (node (lf 105016045559963) (lf 138001058430984) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510305367) (lf 828743704423596040) (lf 6510305367) (lf 6510305367)) (node (lf 3260743) (lf 7453250302382673575962) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 3539327) (lf 8781559997477323096102) (lf 1204363)) (node (lf 8265006124671624773776) (lf 125358956118106) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853827) (lf 134702523662358) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076833871) (lf 5903624713299868942348) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253969) (lf 864791193073483830) (lf 7969885260326791331908) (lf 253969)) (node (lf 837765199746654346) (lf 8486403096093294919738) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979607107) (lf 1103489671851704356) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905708437688) (lf 101164465651724) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14295474325) (lf 119856096428122) (lf 14295474325) (lf 14295474325)) (node (lf 3959873587) (lf 1008926169741606998) (lf 3959873587) (lf 3959873587)) (node (lf 5973401623) (lf 1103500668712976446) (lf 5973401623) (lf 5973401623)) (node (lf 3293467) (lf 7010456384819777716246) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 837764095804915756) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 1130484879725854732) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709823844512) (lf 7305604282303086018568) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490133) (lf 6125057710773940551712) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 1035913685531148316) (lf 101166881570864) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 837769592020877366) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 1103472078994309146) (lf 56630687899719) (lf 56630687899719)) (node (lf 974899) (lf 6272568601973985820684) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 981886979388424203) (lf 1071975465952804952) (lf 1433735)) (node (lf 95119232770189) (lf 8265042170506912530496) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 138001058676774) (lf 5436465227) (lf 5436465227)) (node (lf 1126034063100707004) (lf 8781559983183671934988) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12416376981) (lf 100066027552796) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 9150621008329054142554) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565960) (lf 134703462809670) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195179) (lf 855785094336987158) (lf 3195179) (lf 3195179))) (node (node (lf 103914654638221) (lf 109963377180726) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691372703) (lf 1103489670241091596) (lf 106115691372703) (lf 106115691372703)) (node (lf 13134604255219359170596) (lf 7305649318299359805448) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342687) (lf 855771897110446112) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 12214255627) (lf 972881985465417790) (lf 581639)) (node (lf 30239724199971) (lf 7822320307239519846454) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259987013) (lf 134700510019610) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859795) (lf 693631315408535564) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 981890277923356683) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 8486529200181396406336) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1130514568553513002) (lf 6510223433) (lf 6510223433)) (node (lf 3547567) (lf 6125039689778361270292) (lf 3547567) (lf 3547567))) (node (node (lf 14564139169) (lf 7379562406379015110684) (lf 14564139169) (lf 14564139169)) (node (lf 9076626847213796245654) (lf 1103463281693196296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 134704670769240) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473723) (lf 6051252716781923729434) (lf 3473723) (lf 3473723))) (node (node (lf 4228112411) (lf 136351925076026) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1130491477332590612) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 7305703361494888349704) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 7010555471708161441828) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548883) (lf 3375485) (lf 891813892429758502) (lf 548883)) (node (lf 123705863954589) (lf 123159530176596) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624729795) (lf 137998642249748) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757368004680) (lf 891787498379329544) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1663115) (lf 15301959780) (lf 7453367415764194721854) (lf 1663115)) (node (lf 58827026571307) (lf 864793388808405050) (lf 58827026571307) (lf 58827026571307)) (node (lf 110514274869385) (lf 1130522264463933472) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712130791) (lf 7453232280287582666764) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 119856096297046) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 1008922871206690900) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 138002266783818) (lf 121510330785989) (lf 121510330785989)) (node (lf 3195157) (lf 882786897804951572) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 116559775957036) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 1130511267736879112) (lf 102816351084699) (lf 102816351084699)) (node (lf 745559) (lf 7969660047360073564168) (lf 745559) (lf 745559)) (node (lf 3293515) (lf 855785094605422618) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 909828291207708714) (lf 1597587)) (node (lf 2886000675) (lf 125359358771296) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 1103490770423824406) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911023) (lf 6493920523659648335884) (lf 16040911023) (lf 16040911023))) (node (node (lf 385031) (lf 981884783653765174) (lf 972885278631592004) (lf 385031)) (node (lf 26941055131685) (lf 9150539925943575281722) (lf 26941055131685) (lf 26941055131685)) (node (lf 119860593516682) (lf 1103492970386636836) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056411) (lf 7305766414088694906892) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1117012562409111638) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 1130534361105285182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3473693) (lf 720658409120333846) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305635348) (lf 8486403088396713525292) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356211759) (lf 1130488178260787212) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 6125039683181291503624) (lf 1859683) (lf 1859683)) (node (lf 3227993) (lf 828753601639006240) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 891809488611885104) (lf 13221568645)) (node (lf 125905692565637) (lf 8486340043499488362550) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1130496975293464602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 675616916899020812) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 1008908580441292858) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 954868679890862144) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1130514568285077542) (lf 5302214727) (lf 5302214727)) (node (lf 909375) (lf 5682272796012252938260) (lf 909375) (lf 909375))) (node (node (lf 14563942551) (lf 10469687324) (lf 14563942551) (lf 14563942551)) (node (lf 101717107859607) (lf 1035951066711900256) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 134703731048522) (lf 15101272277) (lf 15101272277)) (node (lf 3326251) (lf 101165136936982) (lf 3326251) (lf 3326251))) (node (node (lf 6936696433977169445004) (lf 123157516910646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 864796144299327646) (lf 1130514566540247052) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 130307497435301) (lf 828753600028393480) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 909815092638990368) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 12886007872) (lf 909834889216999492) (lf 1630343)) (node (lf 819750800901554310) (lf 9150485880549023481910) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1130493677161185312) (lf 44535120453641) (lf 44535120453641)) (node (lf 991349) (lf 6272613637970259607564) (lf 991349) (lf 991349))) (node (node (lf 10805715081) (lf 1008911878976176192) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 8486457146985404858440) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 134701583761450) (lf 5839167571) (lf 5839167571)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320429716) (lf 8265042150715703230492) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 136902151184567) (lf 1103466580228128776) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020867820241098) (lf 5460866824533992112136) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277119) (lf 7231844337501482516506) (lf 3277119) (lf 3277119))) (node (node (lf 516127) (lf 119859653066816) (lf 516127) (lf 516127)) (node (lf 106115288670369) (lf 1130494775867523092) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 891813890416492552) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309935) (lf 101166076264484) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 101166210678822) (lf 1138821)) (node (lf 12953329821) (lf 136353669906516) (lf 12953329821) (lf 12953329821)) (node (lf 15235375299) (lf 1103469879702585366) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 909801896888844296) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 80999653353768227677749252) (lf 868363) (lf 909831583702794302) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 8486367067296275890234) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514207752328) (lf 1130494776941264932) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 7010528436916257636364) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 7114244107) (lf 1220629) (lf 1220629)) (node (lf 11215908654132681342992) (lf 8265123246295321624660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 16443179112) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 909808493958610964) (lf 3227927) (lf 3227927))) (node (node (lf 120409073901723) (lf 125355869110316) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224218816401005428890) (lf 134699301863432) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1843297) (lf 7010438362724686807048) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 101165405372442) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 864776899690758172) (lf 891806190077001770) (lf 872488965)) (node (lf 11476967587) (lf 126459138850916) (lf 11476967587) (lf 11476967587)) (node (lf 954873085387358340) (lf 137998776270870) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15973843120) (lf 7305577262904345001996) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187975) (lf 1035927979182309430) (lf 972886377069412422) (lf 1187975)) (node (lf 11068262641749675245580) (lf 8265123232001670463546) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436432397) (lf 1103500666968145956) (lf 5436432397) (lf 5436432397)) (node (lf 2056413) (lf 8781505939988143390732) (lf 2056413) (lf 2056413))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 1117015860944044118) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1130514570298343492) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 7010510428015306260502) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 981879282807259180) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341815) (lf 1130493675819008012) (lf 4228341815) (lf 4228341815)) (node (lf 15504023779) (lf 7305631303900850290696) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 828759099197227040) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 94567328825388) (lf 909823888732012592) (lf 11074183301)) (node (lf 125355399856260) (lf 7822284278442500816950) (lf 125355399856260) (lf 125355399856260)) (node (lf 927851487757353094) (lf 1130507970409906202) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 102261695397899) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 981890277923536960) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 137999850209318) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 6125012668180596998164) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 10469851164) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 137998776573974) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 134703731245130) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309873) (lf 7969849206241004863510) (lf 3309873) (lf 3309873))) (node (node (lf 8117414155484147122316) (lf 136351656640566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 1130522263121756172) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 747672310303211528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 6272640672762163413028) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9731907717) (lf 14227767307) (lf 108863999836230) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 8412670160794827784246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 1130500274231050272) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007269) (lf 7453205258689818394636) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1116998270033264704) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 1035937872303800392) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1130512369932877872) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1103472077786349576) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 6272523563778688778248) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3440961) (lf 6493992588950267789338) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 12885770304) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 134702523645972) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108012517094375590) (lf 101164197412872) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391859) (lf 882795693897973796) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 828755801064947750) (lf 155653)) (node (lf 53330676293661) (lf 123158724870216) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 1130512368053829652) (lf 5033746499) (lf 5033746499)) (node (lf 7047274597) (lf 8781505937789120135176) (lf 7047274597) (lf 7047274597))) (node (node (lf 106507) (lf 14630469643) (lf 972888582535184458) (lf 106507)) (node (lf 7046832167) (lf 1116992771199778870) (lf 7046832167) (lf 7046832167)) (node (lf 57729259970569) (lf 1103489671583268896) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 7010501415318493364236) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570256915) (lf 1117002668079775816) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 8412724213885960978504) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1130534360165761072) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 792714905257377812) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1130496974085505032) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101304989) (lf 630578721601978376) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 7453232287984164061210) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3408255) (lf 891803991053746214) (lf 1204359)) (node (lf 12953329809) (lf 868438) (lf 12953329809) (lf 12953329809)) (node (lf 6778593349) (lf 1130494776001740822) (lf 6778593349) (lf 6778593349)) (node (lf 15906676909) (lf 972852293282758664) (lf 15906676909) (lf 15906676909))) (node (node (lf 774698310208405636) (lf 837769595309211702) (lf 972881980096708670) (lf 774698310208405636)) (node (lf 102815948431523) (lf 8043681238323460374586) (lf 102815948431523) (lf 102815948431523)) (node (lf 7181262915) (lf 138001058660388) (lf 7181262915) (lf 7181262915)) (node (lf 1693419988130267224) (lf 855785093665898508) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14295408787) (lf 1026940568519524363) (lf 14295408787) (lf 14295408787)) (node (lf 12953460881) (lf 8486529211176512684116) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 909831586185822270) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195163) (lf 972858890352525332) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 8043600165833586163756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 137997836943368) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401054597152) (lf 5903651732698609958920) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391829) (lf 972862187813601306) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 981870490002604060) (lf 972870984980430890) (lf 2483134469)) (node (lf 15235080355) (lf 16643981418) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 1130534358420930582) (lf 1630279) (lf 1630279)) (node (lf 958563) (lf 8781316788803793485836) (lf 958563) (lf 958563))) (node (node (lf 1433739) (lf 954865384912748602) (lf 972888577166475338) (lf 1433739)) (node (lf 97318390292645) (lf 7822320312737077985344) (lf 97318390292645) (lf 97318390292645)) (node (lf 182523896823820) (lf 1130496976098770982) (lf 182523896823820) (lf 182523896823820)) (node (lf 1941725) (lf 909804095912099852) (lf 1941725) (lf 1941725))) (node (node (lf 819742003734659206) (lf 1117019160754192486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 9150593986731289870426) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769429) (lf 134703462613062) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 765694407004733462) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 9150620983040286703660) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691405487) (lf 138001058463756) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 828752500516749320) (lf 1876069) (lf 1876069)) (node (lf 3244383) (lf 101165808025632) (lf 3244383) (lf 3244383)))) (node (node (node (lf 73735) (lf 94567328989228) (lf 891817192172601406) (lf 73735)) (node (lf 3691372583) (lf 8486367065097252634678) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 137999044706330) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 7305604284502109274124) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 900825487919087680) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 981890278997311552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130855776895174) (lf 138001058709546) (lf 130855776895174) (lf 130855776895174)) (node (lf 3285391) (lf 693635711844433940) (lf 3285391) (lf 3285391))) (node (node (lf 14564139157) (lf 8412535038512355262492) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 16845283408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 16442523728) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 972859988790345750) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 119859250413626) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 1103464382010146836) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273252903) (lf 7231889363602151653384) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178857) (lf 7010528450110397169700) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286731) (lf 3539321) (lf 828759099599880230) (lf 286731)) (node (lf 10625756967207516225552) (lf 136352864600136) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 137998642053140) (lf 13624713411) (lf 13624713411)) (node (lf 8121032805) (lf 7969876220142187741192) (lf 8121032805) (lf 8121032805))) (node (node (lf 1155211) (lf 15033524320) (lf 130854232637520) (lf 1155211)) (node (lf 7046733833) (lf 9150620988537844842550) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745161) (lf 134700912476192) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798679) (lf 828753600296828940) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 116557561544788) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 8486529204579442917448) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 134703463465030) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293455) (lf 855765298430066708) (lf 3293455) (lf 3293455))) (node (node (lf 102815008792731) (lf 100067101294636) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276715) (lf 1103486371437723656) (lf 105015911276715) (lf 105015911276715)) (node (lf 794715) (lf 7231790284410349322248) (lf 794715) (lf 794715)) (node (lf 3342663) (lf 765696604417376282) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 100064886702087) (lf 91266445082662) (lf 1335435)) (node (lf 1335331) (lf 126458467762266) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 138001058545686) (lf 125907571876035) (lf 125907571876035)) (node (lf 7449927759) (lf 6051198665889813790732) (lf 7449927759) (lf 7449927759))) (node (node (lf 647185) (lf 900819990092513334) (lf 891820485338775620) (lf 647185)) (node (lf 837764100167843978) (lf 9150485882748046737466) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385788735498) (lf 1130511269615927332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1121531563521802424) (lf 972878683977744396) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14295408773) (lf 1117012563684425818) (lf 14295408773) (lf 14295408773)) (node (lf 12550856883) (lf 1026940568519524438) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1130522266477199422) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326235) (lf 693636811356061718) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236557) (lf 864785692227010604) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1103464381473275916) (lf 1564735) (lf 1564735)) (node (lf 15101296800) (lf 7453178234893030866952) (lf 15101296800) (lf 15101296800)) (node (lf 3539285) (lf 6272631663363885400096) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 85771235967004) (lf 101166881767472) (lf 9463472261)) (node (lf 1351717) (lf 8043618185729653817398) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1130493676758532122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 828744804203675660) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 981886982677020730) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 8412616123096857378880) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436465223) (lf 1130507971215212582) (lf 5436465223) (lf 5436465223)) (node (lf 974959) (lf 972854491232206860) (lf 974959) (lf 974959))) (node (node (lf 14563860629) (lf 102265050841116) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091751) (lf 1117012562409242714) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498056) (lf 138001997692998) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244331) (lf 909828289865531414) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682637) (lf 116560447045686) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309471) (lf 1103490769752735756) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604253569890156580) (lf 738665111048454152) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490145) (lf 891800692518862880) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 12214951990) (lf 104465953521726) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 900819986804178998) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 137999044902938) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 981890281211904064) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 954873077937373256) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 138000118448170) (lf 53331750363153) (lf 53331750363153)) (node (lf 3383707) (lf 6272613642368306118676) (lf 3383707) (lf 3383707))) (node (node (lf 14564139145) (lf 8043645193033766928412) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651826838) (lf 1130484879457419272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 138003205652568) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506491) (lf 6125039693076896153626) (lf 3506491) (lf 3506491))) (node (node (lf 253979) (lf 109964048269376) (lf 253979) (lf 253979)) (node (lf 106115691323553) (lf 1103472078591655956) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 792708306576998408) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457387) (lf 855785095276511268) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548899) (lf 3391869) (lf 909828290939273254) (lf 548899)) (node (lf 12953329823) (lf 125358553464916) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 1130534358286712852) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7969885227341442498568) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 15435874315) (lf 891817185193279550) (lf 1155085)) (node (lf 32438613270563) (lf 8043645209526441345082) (lf 32438613270563) (lf 32438613270563)) (node (lf 119310502125705) (lf 134700912672800) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130743) (lf 7969741114352389636108) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 123154362794070) (lf 12013756563) (lf 12013756563)) (node (lf 4362477615) (lf 1026937269984608340) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 16443179088) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 891794095449096212) (lf 3227925) (lf 3227925))) (node (node (lf 120409073885339) (lf 11543429164) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224227824150620029098) (lf 1103490769484300296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745551) (lf 666607518621007880) (lf 745551) (lf 745551)) (node (lf 3457357) (lf 882806692369694746) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 101166479114282) (lf 1597603)) (node (lf 3422904355) (lf 126458870415456) (lf 3422904355) (lf 3422904355)) (node (lf 125907571875973) (lf 1130512368188047382) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407076245678) (lf 828743704692031500) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647215) (lf 1008906381149601846) (lf 909835981749305414) (lf 647215)) (node (lf 26941055131661) (lf 981886979388653626) (lf 26941055131661) (lf 26941055131661)) (node (lf 119860392116362) (lf 1130514568150859812) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056379) (lf 7453340366678639755276) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 123154362876000) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 1026943867054456918) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1103490773510832196) (lf 1777753) (lf 1777753)) (node (lf 3490077) (lf 720658410730946582) (lf 3490077) (lf 3490077))) (node (node (lf 1279039888305635340) (lf 9150485875051465343020) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592311) (lf 1103469879031496716) (lf 4362592311) (lf 4362592311)) (node (lf 6913040483) (lf 6272613635771236352008) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 7305658338692754096160) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 891809490222497840) (lf 10000375941)) (node (lf 94569074278532) (lf 837769593363054646) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007083520195) (lf 1130500273828397082) (lf 127007083520195) (lf 127007083520195)) (node (lf 2056437) (lf 8781325796003048243212) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 1026922976333217803) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 8043735284817523802176) (lf 130304007577765) (lf 130304007577765)) (node (lf 647243) (lf 137999850012710) (lf 647243) (lf 647243)) (node (lf 210014640652350) (lf 675621313334919188) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12416376969) (lf 123155772080156) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669479) (lf 1117015860944126048) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 138002265931850) (lf 136903762026697) (lf 136903762026697)) (node (lf 3391789) (lf 7305766419586253045782) (lf 3391789) (lf 3391789))) (node (node (lf 8117288054694580748428) (lf 125356540198966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 864796144299262110) (lf 134699570298892) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820260036) (lf 7010510420318724866056) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424613) (lf 972865486348484640) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 12885426187) (lf 107764488208452) (lf 1122313)) (node (lf 1035923583015338118) (lf 954863182332723254) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 1103473178908606496) (lf 57730333745223) (lf 57730333745223)) (node (lf 958565) (lf 7010483400919983849484) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 1026926277485690944) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 9150539933640156676168) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 138000118644778) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 720657309608706068) (lf 3260681) (lf 3260681))) (node (node (lf 972878684649324680) (lf 8412616103305648078876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 1130488177992351752) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820241050) (lf 5534653800828964536328) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 7305631313796454940698) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 123158187999296) (lf 10805829787) (lf 10805829787)) (node (lf 869299194305118384) (lf 1103475377126588436) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720846534) (lf 909828288926007304) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342703) (lf 972878685588357156) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1071957877524906022) (lf 1204357)) (node (lf 15100813469) (lf 14630469718) (lf 15100813469) (lf 15100813469)) (node (lf 8338874188302428700867) (lf 1130491477466808342) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545428901930) (lf 7969903241739952013320) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293082253) (lf 1138794) (lf 909831585313407038) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 864793390150582330) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118760746303624) (lf 1103475378200330276) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528440295513) (lf 7305676342096147333132) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 46731190509587) (lf 9329000534) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702701) (lf 9150566961834990714964) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 16845832296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 909808495569223700) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 126455380754476) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227823600260169882) (lf 137997836746760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288977) (lf 7305586267904576503816) (lf 6510288977) (lf 6510288977)) (node (lf 3244369) (lf 7453340374375221149722) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 900805696709787676) (lf 891806191687614506) (lf 1409359877)) (node (lf 12013838499) (lf 15301689444) (lf 12013838499) (lf 12013838499)) (node (lf 1026930679425286276) (lf 1103500666028621846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973843120) (lf 7453151215494289850380) (lf 15973843120) (lf 15973843120))) (node (node (lf 1302673) (lf 100064887128118) (lf 108858631127110) (lf 1302673)) (node (lf 1351106279510458404) (lf 8412697184591615311930) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5033730061) (lf 1130522264732368932) (lf 5033730061) (lf 5033730061)) (node (lf 2056381) (lf 7453376395475658784780) (lf 2056381) (lf 2056381))) (node (node (lf 84023517546408279781031942) (lf 1117015862219309152) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 1035953265466703958) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 134703328395332) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244321) (lf 747680008495218710) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 1008900880974135340) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341807) (lf 1130494775330652172) (lf 4228341807) (lf 4228341807)) (node (lf 15369789635) (lf 720650712538939400) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 792721500716531744) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 972874282441506864) (lf 13221666949)) (node (lf 1026915284114751620) (lf 864791189785149494) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 1130511268944838682) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056439) (lf 6493947545257412608012) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 102263910383674) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 1008911876090413120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 909391) (lf 1103512761730449446) (lf 909391) (lf 909391)) (node (lf 3219847) (lf 6272586620770541846548) (lf 3219847) (lf 3219847))) (node (node (lf 12416458901) (lf 136349911810076) (lf 12416458901) (lf 12416458901)) (node (lf 100617327796375) (lf 137999045009434) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 138002266128458) (lf 15101272265) (lf 15101272265)) (node (lf 3359031) (lf 891795194960723990) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615890572) (lf 105565599039546) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 134699570495500) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 747672311913824264) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359079) (lf 6494001601647080685604) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13490004101) (lf 14228217940) (lf 972886383511928902) (lf 13490004101)) (node (lf 3288653861) (lf 981884780365398070) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 134702523744288) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007253) (lf 720652911562194956) (lf 2007253) (lf 2007253))) (node (node (lf 1543675923) (lf 1008916276754251848) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1117002666804428872) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1130514568956166192) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 747678908983590932) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1008892084881113116) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576115755) (lf 1130493675550572552) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305051) (lf 7010393326728413020168) (lf 15101305051) (lf 15101305051)) (node (lf 3473729) (lf 6272640667264605274138) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 136352327729216) (lf 12819095707) (lf 12819095707)) (node (lf 869298094524989600) (lf 1103486372243030036) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1108016365720617126) (lf 7305766411889671651336) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424627) (lf 891802891542118436) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 7010528451209908797478) (lf 286725)) (node (lf 10625612834976808796176) (lf 125357748158536) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5570650179) (lf 1103492969312894996) (lf 5570650179) (lf 5570650179)) (node (lf 8121032807) (lf 7305793433487435923464) (lf 8121032807) (lf 8121032807))) (node (node (lf 221195) (lf 14630871130) (lf 111063023288394) (lf 221195)) (node (lf 7046750217) (lf 8265123229802647207990) (lf 7046750217) (lf 7046750217)) (node (lf 57730333810761) (lf 1130512368859136032) (lf 57730333810761) (lf 57730333810761)) (node (lf 974951) (lf 7231862344203410636812) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 116557292945492) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 8486511190180933402696) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 134702926594110) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 8412724189696705167388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814563866) (lf 1130500272620437512) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832803997) (lf 5682263782215928414216) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 6494019610548032061466) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3441023) (lf 891803992664358950) (lf 1335431)) (node (lf 15100813457) (lf 16643981398) (lf 15100813457) (lf 15100813457)) (node (lf 55531042054213) (lf 1130496975025029142) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 5534689831825006821388) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523466) (lf 837769590141796363) (lf 7453376426261984362564) (lf 774704907479523466)) (node (lf 6862972516324592599178) (lf 8265042167208377647162) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7181393995) (lf 1103486373316771876) (lf 7181393995) (lf 7181393995)) (node (lf 136905775325369) (lf 882806691430170636) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670547) (lf 1026940571136852058) (lf 117108525670547) (lf 117108525670547)) (node (lf 864788446912544912) (lf 9150611997831264501844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106587159) (lf 1130514569895690302) (lf 48934106587159) (lf 48934106587159)) (node (lf 3244315) (lf 5903651740395191353366) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 7084387488397454164012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 1130534357481406472) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961569) (lf 6272586614173472079880) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424597) (lf 84669375315994) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 1008892087766876188) (lf 855785096081817648) (lf 2483200005)) (node (lf 12013887651) (lf 7379535399074901999670) (lf 12013887651) (lf 12013887651)) (node (lf 47833655337027) (lf 1103469879971020826) (lf 47833655337027) (lf 47833655337027)) (node (lf 958547) (lf 5682272791614206427148) (lf 958547) (lf 958547))) (node (node (lf 1695883) (lf 102260353220619) (lf 118754235842640) (lf 1695883)) (node (lf 103915728511147) (lf 900825484362317888) (lf 103915728511147) (lf 103915728511147)) (node (lf 182524299477004) (lf 1130500274633703462) (lf 182524299477004) (lf 182524299477004)) (node (lf 1941693) (lf 7969903243938975268876) (lf 1941693) (lf 1941693))) (node (node (lf 10805764245) (lf 136348770959466) (lf 10805764245) (lf 10805764245)) (node (lf 11437512784544503480342) (lf 8486529214475047567450) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865737) (lf 138001997496390) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260711) (lf 792716003158392854) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 102266795671606) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405471) (lf 1103486371706159116) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139018789) (lf 7010501413119470108680) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277151) (lf 855771895499833376) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 1116987274916986924) (lf 909831590682116158) (lf 188423)) (node (lf 6912598055) (lf 864791191127326774) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453701) (lf 1103500666297057306) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 7453178237092054122508) (lf 2056403) (lf 2056403))) (node (node (lf 3288604689) (lf 954868683447631936) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 9150566950839874437184) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 1130507971483648042) (lf 5436465225) (lf 5436465225)) (node (lf 3318163) (lf 693635713455046676) (lf 3318163) (lf 3318163))) (node (node (lf 12416458889) (lf 7379535384781250838556) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925158) (lf 1103458883646619656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586635) (lf 16845176912) (lf 6107586635) (lf 6107586635)) (node (lf 3391803) (lf 82470352060438) (lf 3391803) (lf 3391803))) (node (node (lf 270367) (lf 123157785346106) (lf 270367) (lf 270367)) (node (lf 175926222913568) (lf 1103466581033435156) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 7305676339897124077576) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 765702103586127908) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 855785095410728998) (lf 548875)) (node (lf 10805829789) (lf 14227783764) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 1103500665894404116) (lf 14161584323) (lf 14161584323)) (node (lf 7047258185) (lf 882780300735184904) (lf 7047258185) (lf 7047258185))) (node (node (lf 1269899) (lf 15301640199) (lf 118759604682840) (lf 1269899)) (node (lf 7046832137) (lf 7379562422871689527354) (lf 7046832137) (lf 7046832137)) (node (lf 99135754527523827993837576) (lf 137999447359520) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7986798647) (lf 7010510422517748121612) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 1117009265149542484) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 9150611991234194735176) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486509076) (lf 138001998348358) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3326223) (lf 855765300040679444) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 105564659515436) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276699) (lf 1130507969201946632) (lf 105015911276699) (lf 105015911276699)) (node (lf 794711) (lf 7305577260705321746440) (lf 794711) (lf 794711)) (node (lf 3490121) (lf 765696606027989018) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597579) (lf 123154362793995) (lf 972868785957175334) (lf 1597579)) (node (lf 2617548835) (lf 14630600794) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 1130507970141470742) (lf 125908377182403) (lf 125908377182403)) (node (lf 13503516619794991923246) (lf 6124985642184786214924) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 954863185889493046) (lf 972885277557784644) (lf 253963)) (node (lf 837765199679471754) (lf 954865381355978810) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416439491) (lf 1103490771363348516) (lf 120410416439491) (lf 120410416439491)) (node (lf 1121531563521802424) (lf 101164465848332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670533) (lf 1026943869403299936) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388643) (lf 1035947767908483158) (lf 12282388643) (lf 12282388643)) (node (lf 5839052823) (lf 134702925938750) (lf 5839052823) (lf 5839052823)) (node (lf 3391773) (lf 693636812966674454) (lf 3391773) (lf 3391773))) (node (node (lf 15944730714125) (lf 8043645201829859950636) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 1130485979237498892) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101264032) (lf 693629114774667272) (lf 15101264032) (lf 15101264032)) (node (lf 3359063) (lf 738678306798600224) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 1116978478823964700) (lf 855780691592855600) (lf 10000343173)) (node (lf 6778363941) (lf 8264979114614571089974) (lf 6778363941) (lf 6778363941)) (node (lf 98531217785703672605851654) (lf 1103473178505953306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 7453160222693544607756) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1008908577555300359) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 900825485704495168) (lf 130303739125901) (lf 130303739125901)) (node (lf 663631) (lf 1103490771497566246) (lf 663631) (lf 663631)) (node (lf 7986864191) (lf 76972793921548) (lf 7986864191) (lf 7986864191))) (node (node (lf 10805764233) (lf 109961632350236) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091735) (lf 8486529217773582450784) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 1103512763877933126) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260715) (lf 101165136740374) (lf 3260715) (lf 3260715))) (node (node (lf 103914386137229) (lf 12214517814) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084410014100092207262) (lf 1130512367516958732) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13134604255219358924836) (lf 738665112659066888) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3514795) (lf 891800694129475616) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 12482723851) (lf 1071961177267748926) (lf 1237127)) (node (lf 127005875298467) (lf 8043681236124437119030) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 1130534358689366042) (lf 48933703852103) (lf 48933703852103)) (node (lf 1728691) (lf 6051252709085342334988) (lf 1728691) (lf 1728691))) (node (node (lf 10805715085) (lf 1008911878707740736) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 8265096218100487585864) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1103500667370799146) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3178761) (lf 7010483405318030360596) (lf 3178761) (lf 3178761))) (node (node (lf 828750302433935496) (lf 900805693153017884) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653868811560468630) (lf 1103464381204840456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733373595) (lf 1130534362850115672) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522875) (lf 6272613645666841002010) (lf 3522875) (lf 3522875))) (node (node (lf 4228112407) (lf 116561118134336) (lf 4228112407) (lf 4228112407)) (node (lf 106115557171377) (lf 1130493676355878932) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506539) (lf 882806693040783396) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 101166210482214) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 126458065109076) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1103466581167652886) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 891787499989942280) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740957921293) (lf 15436177510) (lf 7969885257028256448574) (lf 24740957921293)) (node (lf 58826892337187) (lf 8265006138411358617658) (lf 58826892337187) (lf 58826892337187)) (node (lf 119310502109321) (lf 137999447556128) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577781943) (lf 747674510937079820) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 123151745466379) (lf 14161240211) (lf 14161240211)) (node (lf 4362477613) (lf 1035944469373567060) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237829) (lf 16845832272) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162391) (lf 7969885233938512265236) (lf 3162391) (lf 3162391))) (node (node (lf 102815008776339) (lf 119858310889516) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 1130512367248523272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 712783) (lf 6272568599774962565128) (lf 712783) (lf 712783)) (node (lf 3490125) (lf 909828290133966874) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 7453340383171314171946) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 15033253984) (lf 6644129827) (lf 6644129827)) (node (lf 125908377182341) (lf 1130514567211335702) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960177) (lf 7010429357724455305228) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590002182) (lf 1008906381418037302) (lf 909835983359918150) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1008908577555529786) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 134701180911652) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3113076) (lf 855760900383555596) (lf 3113076) (lf 3113076))) (node (node (lf 10256777031044682629126) (lf 123152416636939) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 837769598262853778) (lf 1035951066443415638) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287348821) (lf 1130512371275055172) (lf 53332287348821) (lf 53332287348821)) (node (lf 3522845) (lf 6272631657866327261206) (lf 3522845) (lf 3522845))) (node (node (lf 1279038238836817932) (lf 954857684774584364) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148527) (lf 1130491476795719692) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 6493974564656153624584) (lf 7181475939) (lf 7181475939)) (node (lf 3342681) (lf 747685506053357600) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 864785695783780396) (lf 909823887121399856) (lf 11074117765)) (node (lf 125355869642914) (lf 9150422830154240180278) (lf 125355869642914) (lf 125355869642914)) (node (lf 127007486189767) (lf 134702523695130) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007267) (lf 6051225687487578062860) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1026922978950807610) (lf 1187857) (lf 1187857)) (node (lf 103915728511117) (lf 8265096213702441074752) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1103500667102363686) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 675621314945531924) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 125354795368476) (lf 14563860617) (lf 14563860617)) (node (lf 135802102669463) (lf 9150621013826612281444) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564368585) (lf 1103500669518282826) (lf 14564368585) (lf 14564368585)) (node (lf 3457325) (lf 7453340372176197894166) (lf 3457325) (lf 3457325))) (node (node (lf 8117414157133615939732) (lf 126456051843126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 864796144030826654) (lf 137998105182220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1099008066820260004) (lf 7305658325498614562824) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457381) (lf 87967910199328) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4899086345) (lf 13422878792) (lf 972885284000301124) (lf 4899086345)) (node (lf 1035927981061849222) (lf 8043735279319965663286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1130494776672829472) (lf 48933166964745) (lf 48933166964745)) (node (lf 958549) (lf 7231844329804901122060) (lf 958549) (lf 958549))) (node (node (lf 11879587985) (lf 1035933476740448320) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 1008916274136924232) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (node (lf 3326217) (lf 720657311219318804) (lf 3326217) (lf 3326217))) (node (node (lf 972878685320429704) (lf 9150485866255372320796) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16711688377) (lf 1103469878763061256) (lf 16711688377) (lf 16711688377)) (node (lf 1126020867820175514) (lf 5682227753418909384712) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375425) (lf 720660608143589402) (lf 3375425) (lf 3375425))) (node (node (lf 10805829783) (lf 125357211287616) (lf 10805829783) (lf 10805829783)) (node (lf 869299194305118368) (lf 1130496974890811412) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720846502) (lf 101164197216264) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3482023) (lf 101166076461092) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 7305766428382346068006) (lf 1335429)) (node (lf 106113677893777) (lf 15033172054) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 1103472078725873686) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 909801898499457032) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 95118293049477) (lf 16644104312) (lf 972881979022901310) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 9150449853951027707962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118760746287240) (lf 1130496975964553252) (lf 118760746287240) (lf 118760746287240)) (node (lf 13872496543863466164312) (lf 7453250294686092181516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190509573) (lf 136348770959446) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953460911) (lf 8412724220483030745172) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406036) (lf 138004682702958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 972858889278717972) (lf 3293463) (lf 3293463))) (node (node (lf 6862900449933387776138) (lf 11543593004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 1103500665089097736) (lf 12953559227) (lf 12953559227)) (node (lf 6510288929) (lf 7453160220494521352200) (lf 6510288929) (lf 6510288929)) (node (lf 3260753) (lf 855768596964950042) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 954848892238331932) (lf 909820590197129258) (lf 2483101701)) (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1130522263792844822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1949872) (lf 666609716033650700) (lf 1949872) (lf 1949872))) (node (node (lf 1433745) (lf 1116992772475125814) (lf 972886378143219782) (lf 1433745)) (node (lf 1351106279510458380) (lf 981886980462428218) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436383245) (lf 134701181108260) (lf 5436383245) (lf 5436383245)) (node (lf 2007277) (lf 891789697402585100) (lf 2007277) (lf 2007277))) (node (node (lf 10671546515) (lf 125353654567012) (lf 10671546515) (lf 10671546515)) (node (lf 65424633159703) (lf 1117019159478976598) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 1103500669115629636) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277089) (lf 828755799991205910) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682651) (lf 8265123224305089069100) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228309039) (lf 1103475376589717516) (lf 4228309039) (lf 4228309039)) (node (lf 15369789603) (lf 720650714149552136) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 792721502327144480) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221798021) (lf 1008900880973791243) (lf 96764003221552) (lf 13221798021)) (node (lf 125355869642884) (lf 8043645207327418089526) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035937878814244998) (lf 1130512368456482842) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 828747003226963980) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 1116994971498381370) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 1026926274868330560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 1130534359494672422) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 7010456383720266088468) (lf 3227907) (lf 3227907))) (node (node (lf 14563942549) (lf 7084369465202851627036) (lf 14563942549) (lf 14563942549)) (node (lf 105015642742935) (lf 138000521404464) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1130534361910591562) (lf 16711950553) (lf 16711950553)) (node (lf 3408183) (lf 891795196571336726) (lf 3408183) (lf 3408183))) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 137998105378828) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 828753601907441700) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13490069641) (lf 1106006) (lf 108864000032838) (lf 13490069641)) (node (lf 2617548809) (lf 1008906378532274230) (lf 2617548809) (lf 2617548809)) (node (lf 44535120437257) (lf 138001058627616) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023543) (lf 720652913172807692) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1035937874518523976) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8265123239698251857992) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 138000521101360) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 765693305882492948) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 85769021210652) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576050203) (lf 1103473177297993736) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 7305541231908302716936) (lf 14832853205) (lf 14832853205)) (node (lf 3506497) (lf 828753601236353050) (lf 3506497) (lf 3506497))) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1130507970007253012) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 7453340364479616499720) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506547) (lf 891802893152731172) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p35894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4240e081a4a2a70cac1dd8384935b314c30a8c6090b7450c8a983130d7a19a432e86b5062226b41ec83d507fa216c1b58ccb0506053c5c551b3a1da2dd242dc6b5062226b41ea83d922a6453c8b1835f10b618d413a84c9006245a48d091a30d6a0f641af83d507b630b40338ce51a2e0bac075831a90b71af418983fd0eb618c407986b301aa21742c9885a935b0c448a9916306261af435a80d103be07f40ff81f90c6a46841fe91b30be60f4419c89ad1a1e136418a8319185a3164297810123b526b635989af0b2626b28eec4d909aa47728fbc6b503fe0d3c1ec51c381da470a8f1c10922d1454e8f1914306221b8435e86bb23e607f48a981d7025205848a191f723f20a245d251f999b60c448f980c9069a09cc11c8cc0a3ef0a2c1478b8116fa47d611c8254a2a7252405e80c323ea05848a991f723f206b45bc828f192d47e65ba828f18d947de5b4828f17bd454e05e80c322a547d60538be9a3ea2fa45d581ab17652fa60d881ad17d147d65f58c49035e2eda8f1d1e323ea47da8f9c6b523e547de31383ad134219cc14283d2a3eb1ad41bb837507a147ce1ec837107a947c664581e3186d473e8e78c1903c230728f7c1df18f207840f18c5322b2309a8f6c135020203f45f4462d80d21c2c3a380b70c5a09b28f1c313232d2eee8f18bbb178147ae3598ceb221a33a28f4c8010e89479e07180dd16d1479613e828316f9478e15c82b5193d478639e86f390021bca8efc6b3173244345cb51dd99a6443466851db80ce02dc8d2813c8ecb208c3b251d981a20f628ebc6b323ab024c25951d381ce038c5bc51d1811a02928e7c1e303d231225ddc2b31775473635a86690cba07e4370836b07b1472e66985e71a85472640886faa1cf1acc6288c610bce443462f47f98ca21adc87387f8a38f015c05051c590221d2a8e1c08d009a02828e0c14903ad46fe35e86bb009a013c0ed46e98f1a02dc374870ea37b1c2405b51bb816e113c38491b990021e228dbc06900d633428dac6b3096546ce35e86b50cd219741b583fd07a146c6202852f08a546be01882aea35b1acc26b84db19fa443467d5159811e45628d5c71b026946a68d280b68dcb1b9405b51a790021c6a8d2c71b10021c22372c6e50e151d6e5c5828f1a391b9e071831b816e1c3418d86e70eb5468e0f681f118314686043808918a5467e02b8254a33b18a44ce519b901e1c5a36ec0670db9455e05b91570ddd46661868071069a09ca394c7f10e51465e35c863c995b32b45be846d196146561ed8206a3271ad41f4834d07a146463a386e58dca1c7409a518f811a028a8c6c1e90269462e0de916c8e87203c3a1518990221c928c3c5690309461635e86b90d6a0b8c17380910612460e11d82aea303203c3c2517f8e4a45f64088706a2f707e435a830322f30fb41ea51778e72082236cc10100ce1b628bac6b507aa03541ed84c922e7081c8b8c0b722df455c39c516d8d6a1acc8aac08f03452f8e8aa81ad011a2f8a8a7c6690cba01bc038836b229d45ae05e83268dc31ad40fc83eb07a91b7608080b70db31c1438387090db21b7437087390e4a1c6c10481850b1604da8b4c1fd2275459e38e87f10e8d459638b880f0ddd1c4e4088712a2c71ad412fc09104bd1d263738748a2bf15a48af5161904a1fa640b87e8a2bf12cc6af515d8e9202dc373870ca2b31ad4359915884bf0c24155425784ae007c12f515b811e456608781a6a2af203c3825155835206ac0d68c1517c6454e02a80a0a2a31acc26c84d51aa335448868d5ea29f1ad406480cb07b1453635a914b817a02fc1ec514980e20c348a3c23904e545160298080a2871ae431c514180e6102c22f513f804244f601a825490431a1c376c6d510421bb4409c8130d6d44ee35a86b321b3023c0d343d38d0243621e8c3d3019e0f4289cc6b5062218d43b1c0d107a91bae3758762848b090c1228670a26f19e41bb86aaa26b19e42aa86a8a2670c4c1ef51318d2a44be33c83750d5544b633c83750d5944ae11f80368ebb0f841a2877710461d72894c561223d449e3628638a24b086409581d68d4719cc35147fd8ffa1942398c7310f4f20243d351238f7e1f3c3b647a38f461ee641187b8a24303dc193511f8cf21aa23d7c8230f5d447635a839707320ccc154511b864a0c7c06a5119874e1b2a88bc3070551445633d85d50d8a1472889c01d006610ea888c23d04764422887c3972212024411d83090551443604984df082612da885d10b1c4211c470a510ba20e388c23a8e1287371ad41d0839aa2131ad41cd5107890e11bc70b510580e6116a000c009000a0004266846f0a5a113409b91038f1644063f8871ca1ff031c0668036a1fb19d42e790fb8d6e1f544048818847f08f411f8670a1f301cc26f845a8d5f1a4c35750f7806604c23e0c80f0f811ac62ad86b0a1eb19e435850f380da03d404050f18f0a43be4078798a1db15a45cc50eb8d6e0f7c40a88170ef143a61d486caa1cf208c40950e586160aaa871c241054d438640287d3902e1f4a86fc2bd21bb1adc3ab87f71035436e253856ca1b31a8486bc6d521ab200c869c8231041434633586610bf617d41878272a19f19cc34286a289f713ec27e8036a19b433429f854115954336563854915b929fe8668a6d0a9229fa866c53f0a8229c234fc6730d3d) (ReplayFast.packedGroup 6 0x204438d8707027602dc29782f505ee348c69985f308c132b62f98634876712940fa81fd03be034406780c300ca1acc35a8cad24da333463b91dd254a4a9c6629201055e0ac401880350476069425b8c9b0352334c04583b310221bec04d8bbd24ea0a2466343b38e0e1cec05b83b3040d4a9e25292a523ba07f4666926d03be019404482f5016e1c1440786ef19b601e42458cd4a54b00ec01e8bbd23f22fca951c0650082121403c51dd8d664772656c0d1019e030c3598cad253f135426e84d922a218d42f98cb18966350a656c1fd196232b41468d30995b32c49348cad253d451e17e8cf6995b32b43c488010e1207d40ef806501120bd405b8d7181c203946474cb1995a1e244008709067207d40fe81df00ca4a749528ca918e6022417a80e1016d32b619c9285019e03246b892a3228e0344061806500ea1acc65a910d096e32c41ff840d0a5e32b422652a5a4d24a7464f52a39ae20ce406880cf0192030c3598273006a12dc1468d5c9ae349a419c92131ae2185494e92a1993e4a7e1468cf4a53b033c06491469ae30ce494280cf0192019413982790472177c8d8929d19860a346b8529d8be632c41468d4ca5370a241478cc0a52f11b422752878bbe09d2942d159250e07f461784a5184a49a461382f503ea307407081df00ca022405b8705101e1e6406780c9250a308411c82750da631142f98c43186a30ec23c92898b4213ba942d159051a310a252c1f503fa45640ef80d1019e01942529285183a30bc07082f9250e4a5c94480b70e1220043a2827f1842498c613823304da177c31a922aa52f4564942828318514a160fa8075250a4a5c94cc0e123a631ea94bd285094a45640fe86690cba09841b7921303ea077c06880cf00ca0a0c13f8cf918f6328431587f10e3a1cfc948929324294a5626e9150a50b07f41438d31250a033c0fa827f050e4a2c252915903fa19a432e826106de484c0ef80d100ca4a3c31587f1252607d49488c96a5271acc35a83b114994a4639f871d03be030c03286b30d6a04d409d80fb0b1606940d48208a50b07d413f828725164a14947ccc124c633d2946cc7924c631ca945c0e1192d4a16252921303ea077c06880cf00ca18ac3f8871d0e7e325c90ac1df0186019435986b5026a081c07d9284894b07f4252833d232b0a1c698516f816e45bc10644a583fa45642528283242912968ac9195175e00ec94381fd185e0be40fa8c1d01c2077c03280cf251202dc38388110db61c1440787390df2484c05e80c30d661ad413184a5034a06a4103809b07b60ac419344a5a2b2034406186b3006603ec25b8017094a30da8cad159250e07f461782f903ea307407081df00ca033c94480b70e0a203c39c91f904fe30848ca9232a51302240428c2724ea2eba943c6b309aa136461b910d18694a160d481a4a507135405b521599f20cf46145195835207d48ac81df184230748ca9214a503077c05e80cf0d7a1ae41728c73232a0c9a315c2f3046602243858747016e09b42ef862b0c6a4542901c6b50606480a54ed1a70e4d26c64d88a9ca2fb005c05b917d0db5460e3e4875099431ad46508ce10122460a93fc34f243d49f61828634a4f749ec63752638476498a93dc37f19ed49e625b8cfca4ef1c3c228878d8eea1e3293ac08d0d6a0b24155527384760952938c707016d45fe1bf80b722fe060a877c0b709de43bc382526f860a18e2936c0e101b231dc8fe8bbca4d703fc07e8c5122b230928f6c6b30d6a47b409a808f01f60692934c091245d499e91883e6a4cb06a40d692331789498e35a8091058a0ab2930c30f0c75466611c919897f3019406c926097df00ec01e8bef175648cc5fc5261813601e437986fca4bf040409a525d86fe0a72929c0f724a5496635a9258a4b701c4910525983fa495e18183d4a4a707d489d80250062456404786690cba45ec929836ea4ab022414e5253860203549288274a43b19cc90e52518c62450a0d1c08f0d7a1aec35986b506020c9c05e80f10346493e89d810903b9493618b83e6a497023c35e86bb0d661ad400e805b00ae06940d381f503b949261d883dea48f0bfc157522f8d6a48ba922d1590cd219740b791e306d1490e4128767902e1d9a920c06501c2078c1038135247f469c39e523d83fa0c341ea523b8a6a16aa90bc6bb242d116e205845a8e031d443e48700a473313491bc0f105a60c9a91ac15516e948ce04680f105a6471a918c8070ef548be1208307055d48b6628828318a948ae3698c44a4530c0413952278d6e201440b8814a44b007402681dd0349488e35e815b02c20fda910c301228d485635e86bb019e02f40fa9215064d487e35a83e907a1487634086a0a43707e48bd9169231600c400e918504a9486604786b30d6a069c0d186bd0d7600c400e8109242a095290bc59f0a5616ac59c521585a607723ddc8170f75484e3598a2f0b262892908c2851a61483e313863a900f2024403520d8e1a02da905cc5b22b230ba904d17b2309481e6169205a2b231623d2c8170f49299e25b8d2693630f6c35a8a67240926ae35a89ab076226c2533c3bb0762299a902c3b514a9480604786b52401480e0fe83d8a4030ab41558031019e44ea8ffd1ed183147f60fa918aa2b307ec8ac51f9811e1acc35a91f8a3f7023c35986b5007600f45e48bff23f3)) (q (ReplayFast.packedGroup 6 0xf040fb81ff019e030c35a877119be3264699895f19ee0abc11d827f1985257e1d98c6f010e077c0329151016e1c1c408874b0e4a034405e80c30d660dfc119829d05622f8c8af81868ee30f040ff8ca50ee2257c067828304fe32823b8cca507661dc49164ca589ba1b641d981df01a2030c03286b3194a484c62891b52342314c4d680b70c2a443425b870921ce317c1ff840d100231743c49296a36b0ecc931827f189932961e081f70ee2329463b827f2519329626e86d903be019404380b70ee21c1440786f9078207fc3698087019e030c35a8ce7055649d4158926b1791257e3698ccc8ee3137436c81df00ca021c05b870710221e441e081ff01a2030c35984b3010e137435986b50da62d8469385690c2a2afc25683810d9b1b343b846d9878207dc6b843c187821b64612477381ca30ea3b8c40708121fe236cc2871885129606780c30d6a08b411982af184d0f06334865d0266129436c91c7239a0eb41b783c08c5b1b4c67b43c187660a1c636828704fe0a0c19e82f903be03440678065010e257c63d928b251a08cc1bf83c10ee21dcc40087f10e8a18b413692811931257e13f8283067a033c8da837f194232941f98a5f02fa16344af821314c132966729263194946d635986b5236a2932949c32122c5471e8e391cd8db2129409980cf050e34c48e68c96a52312ec69351c78db204cc334865d075a0dbc8e3528584660dfc158829ca4cb166c27751c7867a4a4c1d891b58d6a164c52546d9894a04cc1d980d1019e030c35986690cba1ad46288c77239a0dbc66686d9193615a4669910d096e334401a852f055e33141bf91ab876a292a64dc3b525251b662528c7723ba033c09991cd199a19a432e836f0766314404381df01a2030c03286b30d6a1b6466282af055600d415884b719a615a452f8321198e038c177831a94bf1acc35a8a5f07762a5236cc4a518ee033c09991cd199a0ecc62886b30d6a0dfc36c874f952a164c54946d9819e04cc2528c77239a333417a91dd04221b64663874787e6332a36cc3b318a2021c0ef80bd01860194071831b05620ad41598bbd238e326a252c4a5250a1b643a3874f0672487c665474f894a4a1436c83b318a203840ef806524be1c5c4078739041a168466a4747a50a129436c9291198d1b6636c8283050e340a36cc7470672487c36c827f19491b661d98c59010e03840ef80d101860194931926519ca1b6417980b709aa46d4689474787660a0c3a38c5518b20fa43a7474783be0a0c0708065010e040492f92410e3a06a40d687f10e9e1c2c3a3827f23560fa45e2923319494a6619083f8a5230a3c66d44a58d6a0f6c252833907a24a16101813307660802252c3db01c20ecc0ef8065094a1d3c628808724be1c5c38e880f0fe21be438591dd016e4a14947cc9b051a336a942c3b318a2021c1ed80e1017a033c18a8cc724660c9c5de82b124d700ec935474f87661d3c936c28718d91d3e0ef828301c20194043925f0e3a1fc438587470e9e09fc8d5474f8e9e49b2940c5df0c6949b613f8287251d49ae0d6809aa49733dc9318cc28e9f01940ef925f0e3a1fc43a7808701c2034405e80cf04660bcc19382b10c560a7a8d5c1df01a2033c650823305e602dc13691ad0bbe461e31a8d04894b0f6c10183b30d7a1aec0ec84a52496021c35e86bb04060ecc0ec806503be492c92f871b10021c9c08081a9230e46aa925c3b3019e0a0c13f9238a357080c8d55239a47231528d5c6bd0d760ecc0ec80cf050609fc8d58cb5246e33f28d5c0d1018646d2252c3b30352077c06880c300ca1acc62880870202497c38d88010e4e06142b484b319a50ece0ef80d1019e030c35986690cba1ad48ac81fd03ea129494283b323560dbc9368ccd18ee4a949538cc524020abc1588031006a069425b81a919a6022c92583dd2526331c94892750fe22ef437f809aa4974a94936820724821cfc93587f117e61bfc8fc809b177946ae94281f501a2033c06186b324d2485494f91aaa42b1aec044808b18f247ac29785ad19da168448b51aba4d20ecc94281f503fa077c032924b19ce31e40709281016e1c2490a8801000a46aa940d26918f2034406786bb0d6a0bf467b86350be616b46768ce90b4214bc1de8ab6a42b4a140fa926918f203840fe8ce70766077c05e80cf0186019435986b50e0a1c2440788010df21ce438d8135242a03ec1ed83dd034a33840d4832725560ac404d524ba5020ecc94281fd03be0194925800523f604d417a91a8a4974a041d9928503fa077c06880cf0192030c03286b30d6a492c0d28031006603ec25b81350e3a1fc4385878b016e0bd417b82751a4e34cc2ef85f32362348a925c1f500ea492c94c81fd24964ac40d483b3250a07d40ef8065016e1c1438492ab101e200495487390e360ad409d92ad18f54ac617a82eb19f1492e0d49285242607d40fe81df01a2033c03286bb0d6a492c94092ab016e0bd417b829b190634cc31a85f30b5a34a469192af8b4214bc55b52ab87664a140fa81df00ca1c14384880f10021ce438d8135027603f495592ad8b1e0822955cbb723f22faa940c1f51ae1492e0d49269242607d40ef8065012a036495482b105260adc05b8705101e1ce4940823924960952954c0d907664a140fe81df01a20324032809b17f21bf437d84651002) (q (ReplayFast.packedGroup 6 0x20043c4870710221d2c3928705101e1bbc03780c70182138c6a1847324f20a749158183250f001403c527980ca08b400a8233089e4a1c669522b83520ac4053809917a50ece91783b28dc31acc1e086e0a2bf0acc42d46e1a2be15a4915818102fa08d435a928f1a4e0c441ec83d506720f6c9208c8b0dc2344a915c56922be1acc1e091f79a4e0c448fb8d12a33f1ad4048830b055e00d435984e1096d457e1bf87918ad21acc1e087738d6a33ac048922f06160eca366c5fb0c690f0604984e109650ece1578cd3047609fc65a4235876608d40728c6522be1e4406891d70d9a07e435986b5233e2afc1e086d324550f0606780d1078208d40728773228e35a28cfc6cd03f208d4072915f06fe34a28afc0cf01a20f0411a80e50ee6451c36681f924d218b28a3ccad1a8d439e6948d718da635a2658c6d31abd1dce36681f703f208d407283c124d21dcc67687910d661ad4694837f12bf14bc55a4791846a034407280c30d6615a44af46cd9ae208d211bc23905a6467a11ac3c10766034406786b3046e08d462f910d195a457a11ac23707660f0493491a103be03440678065196208d40fb81f916be4a2c05b870710221c943a58791252e32b43599297221a18b469990e7020206241bf838116c2349c36691469a67311493c8d32a52f30d46748d2324f304041bf8188830f06140c3810106fe30ba93bc00900f1439e6178c3721ce451a11ac235228532869348ce48c5b18b46734235878208dc94583b324d246840ef80d1019e019465082350f4207fc3ba8b5f0e1f1c3c05b4cb1846e49e40fc926b196249da947c569186d32c61e080cf01a208dc06186b3195a15a4658528d988a135c61b4b5f96be0bd417b8d23195a34ca5afd26919ce33a46568b5ea4f349e48a18235846a0f041d98201232608dc06880cf195a343a93cc3c1046e4a2c9349278a5170344067929524f732b42678d46a4f348b40ff926b05ea0ecc8d081df00ca02dc382880f0f32328493592778ad21b4c6a8c6b31aa1328611b83c101a2033c6568c871a9a32846a3526b8d66348c88685691a4d48b62b491eaa45718546934237846e450a8e6d1a1239a0624080922aa39b1b4c93d51c7817a030c05351b598f206ac5fb51ad80ca04da8c3c01f04e9457e1e09269076626b690989ad18dd451e30a84aca1df02f406180a29a070ebc1034b5f85ea451a533c33904e508de06880c30d6608dc26984cd12bf12cc6aa423781a2033c31a85df07820ecc93491a103be030c03286b3046e257c67a8d6705ea11cc05b870910021e24259844f080a35724afc23701a2033c31a85df07660f0493480c300ca1acc23c895f14ce1144227852f07fe101425b8c3703ee322a533d1a103be1e243c588010fe21c2438e80b705ea31e462981f7184e040429783bf0279257e1018065018603440ef83c124d20ecc8d080cf0c6a177c11b84790db20eb411a80c904024a241468cb91a2e0d4c91046d98d661e743d088010eea1e24387844f016e0ffc20282f5096e33aa367d1a118a6319417a856b8b4243ba11bc23507820ecc11b8c5b2326316211bc0d1019e18d42ef81df046e34c46b381ff08e615ac621423781a2033c31a85df03be019423c86cf0db2320c0fb8c2f020208da36cc2350782464c0fc8c7e8d9f11e406880cf0c6a177c0ef80650db207fc367856b820215aa36cc0d101861acc69485a109de1e744008789089e0ffc2028a668d9f080c11a83c1076608048c98c2c8ad7019411b423587820ecc0ef80d1019e019436c8c55046a33e40ff9143185218d465681010bbe340c67d847909b208de29781372206114211ac3c10db2034406780c30d6608d48d68d05195a33ec26984b319f908d61e092690db2338417a83b318aa0dfc5af91a103be034406780650d661ad405b870710221d2c4af8cfb221a33f46568d050c2a2afc15086cf0ad608dc11a87f8a1cf0bd41bf8013002a062425582a092bf0ecc1e0926923421b6467082f503be019405b870910021e2406880c30d66340c23c895f089e0ffc202927892bf034406785df0bc2461a36cc3b3078249a48d081df01a2033c06180650d66450c31a85df0be6257c17786d903ee439c05b870910021e248af828f188646c42978d5d08a60ffc25b515f87660f0493491a105de077c03280b70e0e204439280d118be33a461a837f020206242b49151a3ae350a873c0d101861acc26c84d51961257e8a183c101a2033c31a85f30bbe257c1d992692342077c03290e718f2320c64b8c8705d607fc23c84d9183a02dc2979276a1cf450c1e080d1019e18d42f985df076649a48d081df00ca07dc0fc8c2f0eb634c469184790a5e13643748450998f14bc8ed4cc38e0a02da4afc2030db11d6e95882ef19cd1b661e083b300ea4a6c3ad929d06a60d3410043c1878207dc36c8c7701c20ecc628808712be077c03291dd016e1c14407879919b63354650c5a1091613ba36ccca10db20f040fb83b3050609fc1438c9718da340c06880cf0c6a1aec35986650cba1ad42fd8cc10b5a359c88692630b42357467a8569194b0dfc55d4ca1878207fc8ca4be38d66135426c8d27221a348a4afc3c103fe257c17c919492bf0f040ff8ccd05ea0bbc6628cc724c64a3a36cc3c103fe1b643b8c77105f60bf4666477199be0be469946d98db2) (ReplayFast.packedGroup 6 0x4b1a0c3c4e101820054180926900e2021c0328187016e18c413a823925420bd4698828d195131de64182f518f1061e63b801508e60c0493480710766021c11a80650e0a1c1c3848773101e204440085df0f321c9438d827906720d4c277859b1a660fcc11581a924be061c6134d339906307429792c698ef005493483b3010e019435d82030b5a31dc05b85a119ab1acc35a8abb16860a6c1de8ce698ef11cc382880f0f324a223b9c70910021e2438388110e4a0f0437092bf1a4d005600a84cf19a900563b980150d6a0c0c11a83d507d2345a5e2c6cd2285005600a86b50ee60c0c11a83d522f60ecc35d86b30b5a2f1463b85a112461e425e2c1ed0d6a0c0c11a83d507d20eb41d986550d6619745e287910d5624b41438cf78ce60f4a5e2cc97046a0c0c35a83d507b62f1264bc23506061ad41ea83e922f631fa5e2c08700ca0bec05b8705101e1ce42d0820c802b450c11a877306061ad41ea83e91a2e1dcc0f684e30d6a0c0c11a83d507d2343c3b986b5060608d41ea83e919961dcc27086b5060608d41ea83e9010e00541798d130d6a0c0c11a83d507d212ec672927517890056239823506061ad41ec833900ca02dc3828709101e20043cc87890e8a325c370801504d9325e8bd85e52512325a66ad29509921acc366910d09aa35523b9c77324963352082c1890c2e1b44081c10502061fe266dc79909dd2fbe04882ff01a92f7e1bf88cc8ee7133c3b9919519991dce3b98bdf0ee22fba66cc0f701a92fbe04381eb00ca02dc66d848919b21b4c0f5808707661c1c408872517de34cc0a98d6e99b71c1c40887250e0a203c37781eb0766021c0328cd906fe4a1c0c44cd98da633da5efc1eb0766021c11a80650d661ad4366830500e644346528bdf19b6331424582f506fe02dc382880f25922ad25efc1eb0766021c11a86b30d6a0be4660848b1aba33d425d837f17be233407880d49983019405b8705101e1e64143827f1aba347466084bb25122f7c64b83f3246d329635a809105562ef619180d48ee71dcc5de8d2309c6450a64cc4bb179130566738bf3897649d45e44bbd8ee601948a181eb0992021c27084e31a86334417c80b70e0e20443a582f90182031c04384b9097634dc5e7927500b233a494280a48ee7021c0328445099a11cc3b986cd0ee207b405b87050e12203c40087990f1213bc2c78bbc97df1aec2d683b30d661ad464c8cf70b4232925dec445089a11441ff84052566472c6af47738ee633340f69143099a021c03284e11a4e2ef41e085e51a612ef63c488010e1202dc25d82f3179249d4673477388e613342228313010e01940f587730ee2139405b87050e0e1c24407881110021bbc3928789177a33645f7814700f2002401e86e1182a179c5f94bef819a0ecc0bd823500ca1af435d86690cba4b040a28367029601e40eb803f17dd336604381eb00ca02dc38388110e4a0ecc0bd91cd24c614bc610827f18492ef638488010f12031c23984cd00ca1acc94e477383d613340438065177a1dcc96580b705f214bc2948c2502a63362965c77308e61334382880f25931e642c784ee8ee713840f58473099a021c0328773258f01943838709102220043928789257e11325dec4e103d613340438065258e1dce05b82f505f21dcc662927509762ef2963c4e1019a11cc2668445076608d403280750d6619a432e86b50e0e1c2440888010e4a1e2495f844d0dc24b1496092c3028a12741b38371154a0ec456452c5a58a17942978c24a58b14bc62152c3819a19a432e92c1028a05641b352c183d6034c06380870d6a00c407d8107055e06240c2837f23694afe0f583b3010e004c202818906fe1dca8d2c0b7234a04da95ec3ff080a4acc6aa52bb861e43c295cc17b0d6a07848e78c83256f0d7c1ec52b581e24ab2878c4cd0c6a177c87852b38d6612de04984b6a1e3114487884eea55b01c418080d4a5572f5c93a8cec8d9b199432e86cc995b0c3c65652a58602451c65684ef0916353293bc1eb010e4a92925c2871acd48be03292768d9b0c143664cf799ee02449178cdf04fe492a953d2a71a864aa62658d46a54f134c2668d54a54b040419e91daa4eb0bfc93a529fa326345a94ec44d07fe12d21d9c3b322854a2e0a88d12a4f313848eb43c18996019420283c08dc301941e0c473089d0ece1d9830f060a034c06285690d6612cc67e828319a50ece35983b323aa0ecc37083c10ad208d435d86b51a4e35541ea91f722f61e442d68c8b2457168446951f78d7219023c8d11b07d2453a1d9c6e107820ecc2b481ed010e08d435d86b50992138c2708d431a4e47dc6aa83d9251e039419c81010a5e16348ed8ab705d616b48bd8cfc876715a435983b323aa08d435a8d2719d60f54048922f0556334c190828319f90ece35a80c709c20ecc67543c18d660f043c882f5251615a40f686e1010e01949478d550202039426780b70e0a1c1c384880f102220043cc87250e961e243a28183245618d42ef929b1a8632b4669833d046609b2915cd55099e031c06680c109c6350c239927924560a72945c6e10d661e4417a83c10ad207b404380651aaa039426780b70e0a1c2440788010f321e2494586350bbe4a6c6a18cad19a60a1c6ae529b899e0394032847309de162c228528b810e15a46aa80e503da019426780b70e12)))) (q (q (ReplayFast.packedGroup 6 0x5411a8071195a4ab488d8c5f01ee0c8c0d143c1814a12ac00a82350cd2197436680732236297c1b7915924da31421d9c445099a11cc1d986cc877b023c0468093176612ec63043b3802a07cc93480711ae208d403292ad223603dc19181a30d9e3122052c4ab1ae2005411a86b30d6a031c26484e103e60f040528c651aaa45640d3808b187603ec2978ab5077a0eca1e0c01503e6138c26480cd018e35c4182823500ca1acc35a8d5118be022417a9159034e02dc61a80fb0e12200438d8135232a0cf466840a5802a07cc27084c9018e12ac6b88305046a1acc35a80a519b2318404482f522b2069c61b80fb0a5e2ad41d9c3bb23b502966b7926903e6132406680c71ae20c1411a80650d661ad40529159034e00c407d82750bbe0f041d9878b05ea1fc4613871d1a65029600a80c1018e0c1418984b9097631745d98059014a0c84636828d247135be00a81f309c213240638d71060a08d435986b5230e334c66c8c6105f202246b7518783e613240638305046a1acc35a918722b2069c01882af23960bd48e6c2f91989472e202808b08e635c403283b3016e1c244008789258a11328c3c01503e613246b88c5105f20ecc5fbc5e518d912ae6b88305002a08d435e86bb0d661ad42558c5b1a52023c8b681a7004a042466080152416316c8fd921300ca132427084e31a4e461c69144ab9ae20c1400a82350d7a1aec35986b509562fdc8d7cc652327023c8b681a7004a0424660d19301a92fde6b884ab002a08d435e86bb0d661ad48d78bf7195a317c047916d034e4ab4084919297ef1acc6b884ab0d9a44341828bf705ea02240f984cf1936334c6ae848b198146be1828d71095618d42ef8bf705ea022403284cd03e602dc3828709101e20043cc8789253535c600a823501c203640728c8f17ae462c63244ab83e6138c27084c9019a031c5fb82f50112019405b870910021c6c2558d71232b005411a80650d661ad462f9159034e30d401880fb026a0ce49144d71802a08d403286b30d6a326c6309159034e30dc07d8d3289572fdc04482f503e6132403280b70e0e204436d84e309c2031c6b88089002a484c11a80650d661ad462f8cd11a86069c11984ab01f6042400b803d180935c600a81f309c2132406382350d661ad464d8c6119a635be8ac81a7186e03ec663c33d198d2fde1828015046a1af435d86b30d6a35bc6b8926919da314c0c3808f22da069c0848bf7255a464e07880f703b92fde00a8c5322b2309c35986b5011e08d40d3810917ee00f4909806509c2138c66c8d51230f12ac8a8c4730a5e01e422690e7a3021bba650c08f194135c66b78305046a1acc6b886cd00e611148868ca523d633b46628cf50116132c17c848b03e633026b8c305018e138464d8cd89adf036407292aa9aa3005411a86b30d6a317c6508ce899b3005411a86b30d6a31846758ca1a35e069a64dc4a72425325e675926319690ece032808b0dd20f0200ac01501c6039467f83b3002a038464b4bc982a20dba5b2d1890f0d0ece00a80e501b2038c67f8d2925560dfc00a83b30d761acc35a8077154a34dc5afc55d0b512cc61ee8a9494bf326c52f485d86fe0cf452641038a5e30a200ad1f7002a0c0408184c9030e21748a3929490bb061c26484d323ae35520c3c4c9099a13442658d51195a4542081c1ed030e00541809269046a1ad40818b3107b20ce41af885d228e450a42ec08700ca33b442e82f7016e1c24400871b00ca497c61d4b318206061c00a83011662451c8734b3190ba1b4c694485d9ad2138c6a34103830e005494f81871a52021c00a92690602061c0818d7100ca18d467685df1a524af46b382f508f246ea081c187002a49a41d98065020634a40c38d708207021c35986b509c235546948b65020633b20c3c1ed030d12ce2d08922830f12cc6508015046a0c0435a83d522f6061c1d986bb0d6616b469b8791064224ac14c885c8967021c0328187002a0c042598b5f016e1c1440787992286061c00a830124d201c41d982350d661ad465692a51a4633a42d0837f190e233466c44b3a28611cc0c38015060249a403883b3010e08d403284b30ee6320c07b80d5011a024c9488bc88ee733542b544b3802a0c040c386350bbe49a403883b3010e08d403286b30d6a12cc07b80d5012623343b983bd016d12ce23983b3010e019435d86b30d6a16b45988c7718f202dc1bf8773119a12ca598c6b30b424a2449186d8830f00540c391931662450c2718d0e995348fc1064b319662450a650c01523263282598c187002a08d418086b507b20d7c8bd86bb0b5a0eb495c92690766021c03286b3165632a405b8d3705362d0c2c78b309a6f1acc35a8abb0b1e2ad2654c4e1030e005411a83010d6a0f641af83ad22f64ae4032870910021c6c6548c37020234ce297813699531c24400878908e6061c00a823506021ad41ec835f07aa0304063807100ca10141e0844d0bbe14bc25d9187175e2d8e19080a496571aec2d686b318f2309c2d0852f1655061e8a1801524d20ecc04380650d661ad427084e303da061c6918b6319d2350c081c37f05ea2afc05b86170da21c1c4088725020606220c3c08700ca32a405b81871a660bd46844d33802a49a40c38ce499ab1aec10185a10b5a3352654c18708e61c14407879909de13842398d090b1e) (ReplayFast.packedGroup 6 0x21c05281df01a2033c31a85df09da334c6ae806905f2116c61b8101067a1b44119919104d91b461408c9688b735540ef80d1019207dc6458c45099e02dc382880f0f324a24232847d08b634ea276c0a5019e030c334865d0d6a2a1c1b786d109d9159e2ae85b089db19a432e8a8706de029410084ed10ba084419091c689db159c53e837f0e8e15a419e84ec950f029406780c30cd2197435a8a8724ea0aac19083bd02aa0d9c42e4a87814a1aec0fb85ad149a11145978ab50d7616b435986b519da31e491685a1150e0eec55d4bc58d7616b400a86b30d6a46cc5ce8b7916bb168455d47478d661ad43a34b2f8286029255ac37f156929f667684bb1781293652680a494ab05840eb4a4d81a22f1242ec56914bd1d1e52a84a7149913b63a38a5e814b02948a144ab802a04163698ba6814b029493a810518c20f061e08c64820b029425584e3052204146938c151a5112ae35a809105fe0abc0138ca4820b021c08280a501220bfc35a82af24ea4a9c27684ab10ba334c61b8d431aaa2f4c17c833d0202292e29780df23b5217632e866906de1ad404882ff0da30aac2b4832114bd159e61d84bb175d13b600a83bd173112ae01880270cd219740aa836702890ef600a8b9d09762da2052c0a5020b07b40f98c5a814b450c334865d014a0dbc00a8305020a316c6308b7518a6319403680f50956138c1de44ab98a2306419e92130c2e2d7435986b518be14bc5258a7d06fb1b441be8566820b029408284ab00e6138c18286690cba0dbc15080f501aa02342768d27193234a2276c6b30d6a0dfc45488cd11ba4a3c253833d19a512ae334865d06de08d48d086b30d9a12ac6938ccd1a4630bc297856914fa09a43188b2e89571b3435a837f095613b4947856919a6350c19e852f149513b652f82291a6d12ae26486bb0b5a34dc94785690202334c6a18c45198d0a86334865d06de005435986b517022dc45c791b310b9041618286690cba0dbc00a86b3170a339c6758cc5184e01b407a833d020a138c06a88bd094e22ca082cc270d6633a4297856914f902968a184ab00de005418280a501ee041406a814f16ea005435986b523662f7c5c74105814a0054082814f16e90416052928b09c646dc26480a5095608d48d0810510221c1c3c380b7029e15a427191b70992005435d86b30d6a2e3c5ce8b9706fe10141508abb02a616a2150c58f09d904160a7874b0e4a15a400a8b81171e2d64119837f020a0a82052c30500de08d400a8bf716ea319462480f501d202941dec3bd01a92fde2558bf70d9a1aec2d68445060a01bc00a86b519a246cc935856901ea0dfc6aa8c8b24560352668c6bb0b5a0c1403780150d6634dc1bf8b8f1a52320c07a85a1124603525fbc4ab046a02943678bf7188b35540748c8a97ef0dfc35d8bbb8b5a2ad62b48d3689db13b422646cf9a5203a4641462d802a2de40748b9c895712ac31644b3a382028a255c015170a053c6768305002a2e1407a8c5319d601bc11a86bb0d6631e407480a501aa16b42b484b2846b08d417a82f3199908d68e68ce6814b138c8db84c9234202dc05282350d9e0ce4255921318b63184533c4a714bd216e2b48d128957132427191b7016e1c1c408874b0e4a1c14407879901820c1419382b109560dfc6948c831a4634c43c8c47125111b3e26484e3236e02dc38488010e8a1b3c6288c5f04662fdc13646cf8992138c8db80b70e1220043a2870710221d2c39284e3236e03041828327056212ac1bf8ccd1a4634c411985e504d912ae14e8011046606242b48cd2846b1aec2d680150d7a0fdc91a8015046a00541bf8155236634da11ac155171d029638587f10f8e1c1c40887250992339c6758c5319d233b463c85690b42166429492c319e100560528c45046a1ad418683d9069a0f5493486bd19a212ac1fe918b230a005442d921b1775005662280a5095608d418686b507b20d7c00a81f1185112ae66880a522f6456400a81f103ce307200ac01524f2450a00acd71014a311411a86b5061a0f641af834d07aa49a435e84ab002a45b4367821b07f91b3e35a8015046a02941ec807522f6491200ac6b5014a08d41ea801524261b3c62982eb05360a4c62a917b14ce1e44190885494cf31946248c190d761ad427185ad255e317a255c0a5188a08d435a830d07b20d341ea807100ca1af43598cd1011e45b40d380fb09560ff410f80d50992299c05b808901163362533c0a5046a1ad418683d90672019438488010e3604d405282350d6a0c341ec834d002a481a255c6b30d6a023c11a81a701f600c48b681a9014a0c341ec835f06720f541ed926900e201948bd8ab509560304264808922ea02dc5338c1c99a3029462282350d6a0c341ec834d002a3162660d25924060fa41b54c45a3ee029400a82350cd2197435a830307aa0f641f4920506d5299e032870910021c6c533813487670ecc6224c5d99fa338430a8d048acf159c3fc40a5814a47da3add2b10eb6338255ac6bd0d761acc35a91928d9f00544d644ab984e490463c43c189762eca052c0a522850ece30a8c26814b005411a86bd0d761acc35a83051ae2029462d8d29011e45b40d380250212330400a920b18b647ec03284c909c2138c6938d23080a4542052c305002a08d435e86bb0d661ad405291af014a00541de83b30782)) (q (ReplayFast.packedGroup 6 0xcf426580e9016e1c24400871b0e8a04d403480fb002244ec13680d125010a768ac808f002a2e045cc8b7916e20be40f2833d020a02960458069002a1ad41828b9d0c5a132c05b870910021d14052826d045a08cc1578b84814b0c1400a85df0c6a138c5d285e5172d028e0529269014631844d68a8718be134c202829d149a49a48d08c5b189207945438c5f00d6314c17a8c5501ce02dc38488010e361e24382880f0e720f74187801516ea01c4334865d095608e41de827304ea0da42ef820d02ae113c229853d18d112ae62a8c4d051631b21deca8718be01ac187801516ea01c411c827302c2055419c91fe853b028c63080a524d226b45438c5f09a6316c62982f5002a2dd48d08c6518da11c414e8b2b18910a7603581e501d215aa051c0a31a12028c3a7829c81470a741de80a302ce053c334865d06d2216c52f40a3853a0ef40518bde877b2b8c1bf80a3014a49a400a86bd0d661ae435a8b87095613b44af8a95062e26a45c582df04720ef24afc01521d913b605286bd07ea49a400a8b870d7a1acc35c86b5077a08e45be82df056646cc4d443bd802a2a1c5cb830f00e21acc35a827306a62dc48d9895e81470a74334865d077a2b8c255814f02ce0da468f80a309da344a051c0a5053a0ef493484ab0d7a2af435c8b3f05ca013407b808d0436028a59fc0f706022cfc1934abd82ce2af259fc3f301ee0c0403886690cba053c1b48215245209e4016925125590ef614e80a5002a0ef45958b98877b029414e8ae3077a2cae0b380f7060201c4334865d1656007c00d922904ea0da49288b2f83ee0352595c6650caa1ae455e85d7150e03dc03886bb0cd21974333814f01020da40b4815b2452147c24c803508812af603886690cba48840a78368877b2a1c3c28015172e0ef42028a87002a2e5c5ce8ba508e201ac1bf82f501ee0c0493491a10caa1acc33286b90d6a2cac193923705622df42eb823124ba1d344008789089e46cc3028abc965700541f98b8a95c7029414e801524d22e140b38ce4957708e412d4ab58282046226bc4cb09ae35a214ec29d23ed233e3068b3e8f8f1e4464780df176d1e4607480db17ad1e1626992a88e972a1c9348c7919da4a9c67a8ce901d211c40358405089e1e14407879909de168c0b68cf08e4b00545c2862d173a2e5c5d282f5099601ac202845b88e246ea14ec0a524d246840f6829d1a4e15a48a184d5002a2e3c6419269150e34a43678d2319aa168403580b70e161fc43e385990a5e14a461781571a590a760529269053a33ac1bf8c8b0d761acc35a85ad1aaa168455d8593156d0a768a181ed014a0c0493491a108b603d454388cf15c62cbc14e832705622ad468b872501d231fa392c0b70e0e20443a587250e0a203c3cc856916ba31e4674879119e92ad618080f5064e0ac49348b2f119e1aec2d681ed156a02dc38388110e4a1d2c5958ced0ad22d761bf925d00220622595c1ed24d215a452f8353252e34dc1bf8b2a853b49a45978ae3150e233c55a829c965f0bd463b8ced0ad23352571c3010992134c93d4ab58d7616b49348ae3156a33b2571d26901d22ad463c48cf8d7616b435a806b19d2351c643837f0b42233a543c4e319590a7635e83f7150e07b493491a10caa1acc33286b90d6a02dc38388110e96175c5718ced197215a414e4ae38cca195435c85d7016e1c1c408874b0e0a203c3cc86bb0b5a49a457186b30d6a15a4597829d86fe08c414e824f15792cbe3598c7919ea1684944860f16812b8e35986b5193e31cc1bf856916b92a1e03883712441116e00a845b1709293662c801502ce2dd2150c09121c9029605282a118a231541428c6c8e9f00540b38b8e85430a84052874f199926c618586348ee701b402880808e9f484467c44ed8d6a0dfc27642a18e9e0a8400a89b085430a843a780a50cd219742b487731792297a150c0a50d7a0fd4150874f02ce12aa3a7c2a11962029415086bd07f22cbc25542a1802a1d3c15089b1949a2e62150c0a505421d3c5e289b10d6a0c2c04882af04762b8a3a7c2a10d6a0c2c04882af047602943a78cd319fa09f465a474f814a0a84048830b0d6a0abc11d86bd07f21d3c5438ae3802a47945c0474f8d761acc35a8c7b0ad216b467f85a115c60ec455d42a1814a00541508b990e9e29360b38d128e9f33ac1bf8cfd0d7a0fe464583dd0d661ad43a742a1814a29345d989b105412f7e35e816707e90a860528015054246cc0a88772978b00544d88b86976715a43b9801502ce2e12598c70b016d293635e80a507f22cbc5264a878ad21af41fc86690cba2a1a597c6690cba15a4543c77314be05541b74a4d802a1acc35a8b85170e2de48d9837f166126c62b481670ee71af4334865d06ce0fd452f46d1899602dc07580e918f5116e1bf8bc4814b029422d8c5b18c21b444d6927507811b466288c6d0da2498c1408c4c8da3318463284cb019e034431a85df0116314400a8b7503be1b4406f80e9176626c462446d198a608cc17c8069002a2dd405b870918b220043a2815504da0cf460c445b88b61b440528773040126c6107885d809a43ba3b9c0150e8f2e3c0b38d088da3116c6938d29099602946988a4d088a021c0fb8c830d9e49ac5f98ccd00d200545c781df017a03243b9846508fa451469044ed8c2a26c222dd143149a) (q (ReplayFast.packedGroup 6 0x7bc033808f0d761acc35a916d034e077407d80ed083a040c25484d7826e08d638e87f10e1608d2254c52b1925107603884c901aa0c3c26b4103814645b40d4810524d21d6c0d181ef00ce022c08180e707ba45ca081c0a30d661ad404781a701f600c4045810524d21d6c8ac8d010206317490b410380e20c3c543827319f60ce40818cff01d2476a0d1c08b020a49a43ad86bd07f2028c8ac8c1d18520f7420e81a309a64a345438c34883b49a403588f9186a2a1c1d9437d8116456400a8b8723a62dc45bc806703de0f741be8b6d01fa135405b87050e12203c40087390e36083409a81370672162c52f437d802a2e145c38b590d7a1acc35c86b523f22da417182b5135626bc4d3861706f9092e08280a322b205ec00a84ed0496482c5c78d27199a320c67c81e302c2022c07382ed17fe03f40b68d2d17c60cfe29591a48497028c8ac84ed020a00541258b9919a633f48f88c8b186e058419e80e707ba30240c3816d0e2e35644078739041a168c6aa424b814604148ac86690cba0dbc35e83f91936297a11ac08b0da202dc67f80e7191d068e8ac8c1d1852079407383dd016e1c144078739041a167c61f418781fa04d2082c23500e2028c04786b30d6a04140fa81a70062494c9144105846a028c0828d271a1205ec9058015171e18b403880f502c22ffc07e816d1a5a02042328c8303c6019c69486cf0996168c0c392290062450c89d8a8701a2348c29792ba830f019c19c81350e2e203c66d4105846a0c0493480710146456435e86690cba1ae408283f706d2068c9099221245209e41728187003e00c42ef91f901e2020489d817308ca03440ef84951a26484c52f808f011612a4125806718fe345c68780e90db24a22125d159011e30ec60e8c3501d24a2403586d8820b028c11a8071020a48a4018913b2426061c00f80bd02da058401a922122861aec33386550a3e01c404086650d722a1c24c85d70881061e11a9269014600545cc8b85049618545d34105846a49a40519159067204140b0833f23e233ac61b8c0905ea019c07e81350e3a1fc43859159186e019c9348ceb011247c46228d55030e02da1dec5c716690cfe35c8639020a028c316823500e203d40b686bb0b62022c180837103460ac40b086550cce147c04084650672456433286b9150e1e1424c81f30e1a0ef435492370bae149c0688635067e177c033841d0e961f243a8829f046231cc90b8cbc8e1b028c8ac8105046a05b41ba926905ea31dc6138cf519e21d2c2cf852b0c0e2cea354c6bb22b2199c543878501160c0432a851f0cca1ae41de92370bae149c06886350bbe0cfc033844107fe1aa440087090f8a02dc3928c93191e14ac2ce870c8e4b2a1c3c280e9228e358c297859f0e1b129c2cc46a980ce1e2438d844f026a03f4602433f98763074074833e8a4f023c35986b5034e12ae0198440877b456435e86bb03ba1f1c8b680d1067e019c8d491ec867f30ec60e8c3f186a167c035852921e1041611a80a3002a2e64082824b802a2de40f2808b060249a4038808f0d661ad454387250bbe18d413a80d10062069a11ac0a3011e1acc35a824b03ea069c0188235053b1ad492342358146092c8ac86690cba0dbc00a82350e8e1acc35a808f03ea069c07d916d01ee462c9099159053a086c19f83bd09da299c6758d5f186e35545e9808903de04d426880df23510ef635986b5011e069c07d80252426456418280d50992138c0f98a6719d630dc6aa8bd31a860224525433f90b630b219dc01517150a761f9816714be00542538b988497028c1258d27002a2e3c04786bd0d761acc35a829d24ea0bfc1578031034a07740b08d08853b022c641817b2416078c666915909da484c11a8ce70c2e34a436784cb016e1c24400871b1a12078c00a8b8f16c205840b68bff1a5a03f409a813706760cfc29387f88497028c8ac86690cba0dbc14e9213011e1af435d86b30d6a092c93a82ff0779092e05191590cd219741b7824b0ee21af425583f70d511b3608480368c5b013c31646a98e9e484a316c08f0d7a1aec35986b5244912ae14e816d02c21974255862d01ea01340478b6289571af435d81dd22da077c9099159011e1af435d86b30d6a1f1c0ee81a501f632c4276808b0766135c05b870910021c6c09a833d198a185466f441d8e1a1c7c05b813501fa2fac0748c0c84970c1405191590cd219741b7829d2426023c35e86bb0d661ad41259275077b0abc01881a503ba488c0b0874e84970c1405191590cd219741b7829d01ea01b427692130d7a199435c8667046a0ef404484ab04961aa41fb832714be0b948fc804d02e6020424b8495083a07cc36690ff099203ec4af885b026a1c743f8870b016e129c622485b867a332a354c29d0caa19740b6885b0d520de242dc29d02da05848ac84ed07b6216c66991f11916311461b8d551812356419e80fd0b4632a409a485b853a03d4047885b009a2d8a4afcc2518420a04621485b8d760a740b685b1060a0ef490986bd0d720b9442d8299094e34da42dc6b30d6a129c4d483bb134912ae05191590cd219741b792130d7a12ac1fb874f94ce344a255c29d0cba05b4255862da23e0de2276c06700d23092255c05121e6195433286b92432034436684930642175412b43bda2b233ac6628c7923de309c676808b00d2) (ReplayFast.packedGroup 6 0x1d6435b42dd85c21b1c16e47bf881610fa0e6c6b70eb20f820e5c1cb039a1b2a208c411081e19c23dbc1ed0eb51ed68b286aa85b7015c16d91d086db053c1b2c3650cc60db236ec1ed0db91ece02e90f68f57022492e47a1899e4a223cbc2f924ed1e5626a91b08f2702145fc47918d6a443a0c3c1e3030d1e3e0f191ac8dc313343704789802a46ca3c2c05b04a91e0e24491068d6319e4358407980ca01e22e6c6750b99060e0438182853f022414f4185810e06120c4c0870311113e035844e8137021404d444d80d61132229c06b08a51146035845084db01a4136413d80ce04f209bc067026d04e603381388277019c09d413580ce04d2287c6770a1d143633b850c8a1719dc28546a18ce61a82352c6730d49142633b85088b9f19d42e745c98cea17222e5c6750b951e0640487fc8eeb20243f0476190121d823b8c8090fa91b6640b86d88eab205c3aa472f902e1cba367c8010d9d1dbe40087b28e2b200438a475b901e330a356c80f0d591d663c187808eaf1e0c3b747518f061d6239bc7830e6d1d3e3e787cc8e971f3c3df47478f9e1eaa3a2c7cf0f2d1cfe3e7878e8e6b1f3c39a47258fee1fb2391c7f70fc51c763fb87948e371fdc3eb471790461f9a386c8230fb91c2e3ba87f48e131dd43e547078eea1eda382c7750f411bee3e487f28dc71fc43da46df8fe21cfa357c8110d5d1ade40f86b68db7207435b46d9902a1ada36bc81b0d6d1b4640c86b68ca31ffc32840178dc6005a367c6df002d1abe36d80168d5b1b5c00b46ab82021aa6033918c8ccf161c892465580e248a2316c091222d18ae33c86ae8153023405445d78cf6175a139c07104e512c604984b0896b024c25a427b80e209ea13bc07104ed09d6038827484f301c413c42af81220aba153c091054d0aa604882a88557024415546178122438a156c09105590e5e35a83968a3f19f428f45758d6615d22bbc6b30aed15e635985788ae71acc2b9445d80e611720a2c06f0289028604680a0814f023405345d58cf617522eec67b0bb9176633d85d88bb719ec2ed45258cfa1492290c67d0a41147633e851c8a4719f4291408180da02022bdc6790d55149e33c86ac873b1ad41ce43998d6a0e621cac6b50729068604781a0833f023c0cf41a5811e0692276c6b30af5117e039845e88c301cc23040a58942029214ec0910539135e00a91de89671a4c88f44ad882643e2254c05121e5129600a8ba688c700545d0441d802a2e72204c0151731101e00a8b96878300545c943b3802a2e1a1c0c01517090df600a8b80867f00545be429b802a2dc2125c015171d08d600a8ba483ab0ac412a41d38fee1d5a0d3c1d50d92074a0d1c07308c5041636483f48207405419e8f4c814b028c334865d014a456466040a581461ad405283d12526484c05180a5243e316405286bb014645ec2b4921f0d6a0f4467285ad06421acc69b8299137e163c4dd40a581460c0c334865d0d6a02941b581ff07aa4a4c08180a50346041490941a38cba19a41b580a301ea0234026917b0d7a1aec259410587821af435d80a322f60764081865d0cd202941b586b3020a15a4422814917d10416051917b034e07b42b480a30cba19a4052836b03fe0c0c8a7810301ea035435e86bb22f6076404586b30d6a33948a184e30f8e46dc0a48be912d20a6c8ba41038676029619c92130206028c8bd927f239e13b404586bd0d760294931927522c60764158810502c247b45f4871b10021c9c1e0808b0202129c0c24105802a2dd45bc91b316fa2da40808045035a036c04d81850df202de4078722814b028c35a830307d20f54061917b24fe473c35d80a5016e0414179829b17763142082c1a314f902de35a80a306060fa41ea917b24fe473c06180a50206022c08281a3016e069e64784bb176d068e35a80a306060fa41ea917b0d7a1aec52a885c816f03448e784ed0d7a1aec0ec879102c247b438e87f10e1618ac8ee80b6820b1af435d86b318a631e42b4816d02c216ac67881d7236a167c4c140a5802a2e045c282f30c2a02945d3410381461ad418183e907aa034405e917b24fe473c276831301160eb43598c25183230745ad84a5251e135419382b1020a309c08182f315ca0a7c55f874d0ea20e041ef88010f921de43a28793102e09b425687fb0d0e101c2048650820b028c93f83e918324a3c5ad917b183a0c4c1d686bd0d761acc93a81d9175e06b4875896c8207022c61383b305e618d461d85df01d2457413640a38206344c0518105020619a432e915906d2484c35e83f514ce3422081c10501460054081816717322e3c04581f522da06ec0d4918b22b200545c38b7123ce2da45b682ef00ce07bc02181a301361bec40887072505068e00a82b1056a48045c24103820a028c0bd8015049649a43ad810324162e3c6938c8319f2019c0f181610116039c5ff80fd02da34b426a833e82071af408283f90146456400a86bb02062e6467e8c8b186e0f740b68d590b5614ac2cf8adc8207041412592690eb61af41fc80a306fa05840b681a300ce07bc08180cf09aa069c5f58c9301fa14ac26b41a78d7616ac0f7823501ce0f74033808b011e1acc35a81a7034a06a48b942358d6a3404295859f15ba0ec455b41a780ce01c401880fb04e60ce411a81348207028c08286bd07f249a43ad837d0346))))) (q (q (q (ReplayFast.packedGroup 6 0x228c73a82b11b86006c0168d05124e39cc2b28d6f1a5a0a6431082591ac624fa6b7c0c5005a09cc41b884d06560a646b783ad07061da43b886211092183412785b70b9535be04980911add39ce6a88377114639d46e18d05124e024c04785771ce5349e69682991a4d39ce422892b053234b2693c0c501860f646938cf89a5b02446968e73035a06bc7764e739a5a02340488e31035639ca740c08d01223a040d68fac9a0b024c04786cb0cb234142bc8835110e0234047817d17622f9c0d88c469b870314061809307b2028a493cd0f1aba058401682b10f0a0314139808d011e249c41b88b302fa026476e8e56924f343c6ae8161005a0ac43c289271dbe370a777c08d0122023c0be80991abe39741598e5a9dbf249c01682b10f0a343c6ae83e90122358c14c824f1cd1358e046808f109a347c04c824f1cad249e01682b10f0a05846878d5d0236024c0488d6307d218844938d6f127d358e1fc83ad011a023c6b18299109a347c04c8d5f1dbb396413f8d769ac70cac1c1876d0e6a188442489270122023c0be81b71ac6357a6e1c091049e357c68f82991fc6370c1418fda9a3f347c4264ed38b0a088c0ec4e75874e0234047821b19fa069c0ec811b025616045f1c673111a21f45f188869cd33f9479b833d1fb535c628584f511653576049808f0afe35726b7c299094e40dc7a0833d201135a6253861e9ac70ae47c34d5f811a02440478e571ef20ad47bd4d5d89f215e26aac21b03b1351e6a3833d1da63c9c0d88e469aa3030c01581449a8f02340478f6d1db606c472c4d3b967e0b9269bc62305c534ce392876a9a631b5c38d85c89a5b0234048808f1cb63dbc0d88edc9a531c9430d4d27877622f2691c3bb11653486172801b005a096a5cbcb970c35347e0be892a99f302340478cf599ea33e2689c6851a2533d667a8eef035e39d267cccf91ee1344e1a286a30dd62032687c02b003604c2682c02b003619f4098490d921a151449c4d0184360fda67fc8af0a8a22da67ec08d011e161410e81d88ebb1a1419583af0eb933ee0d881ab1cd12f8e2a284f517c61b42612cc250a1133e676f81b11cc133d60d581ad1c6d33c67c98ea5035e3c1a676c307048209d2675d2a319d3459409a4ce78602337a410c6291041339614c88130eca0e0a670c247049219c266fc23904e93366034822f0d59335607b83f3064d334e0808c9a99a30a3c80d4ccd85f207cc8de4cc78d0e1b52662c0f7198707e406a4cc189c6118265ec2ff058a08ec15346a1a1c21a8265cc5b70b9932d625d84b91c712cae339864ba44e433a1a3cb2b08990d061a0864b068d1c0615a809b0e024952658c74f0db51f5e02487d6995b024418480d499530c341394ca581fa04047144c9f822a436264dc06723492a760f48183153a04da64cc05f006d325e11882b724a9324e2e08c878d2e19c2641c0d3018209d400f808098ff07ec0878144879f07f41c88309079d31ee30d83ad05220e5263cc2d901e2474263bc3c3065a0e523e8c55f21e91c3638687d098e7157c636c5850b5531a6306869e98cb160c3654c5d8212067a62dc66b0ba9316618483d698ab13e428e4c4d8e6e06da624c7710fd531163108640987f18843654c358cf2110e1d486230d9510e621c8021088530be02f8442985b103421d4c29a23e197c2eb4c258e8e1b6a610c2030b5530762bf84f90a3d306627c8522982b0ec41c3471790261c5c30e4c09843a16c2602c68117492ffe36b87250c3d2fe633585d70baa017c207843a97ef16045f9c1950ae92fae218911497d31d1c40586a297c71e9c2854bdf8d021a8a5ebc30907a92f262df85bd006d2f1627c8572977b19842b94bbb863a2ef25d9c3a10d95088691883e08427088410980d4974f154c2d44ba58a6a1a8a5d0c2030b592e76095851e973314ec5c34b978e4a1b5a5c9c3210c792e3e11d82a89717022c0448b7c970f489c3514b85810e02145c0c20503692df62db861e96f313d42b64b75811a03bc06a4b71803a09525b6c40b09224412400c2071002026a5b4c059231d2d8e02d825a96c307b40f981f11e552d76033852f0f2a440c09e4b5b8086019c06d8b59030e466c37c4b598362026a59fc67b04b52cbe2c281dc9657439c03c4ae583f6043c0cf4ae38aba16ba56ec09b1002082255fc1ef067a04d255ec05923a118de31b86ca952b133c26c90b494fb1b1c31c4a6785ae1b2a52fc5870d95295620b84150ce1293604482f522fd292e8b381348207040c83349bf882210ea1f8c3f10d9526ee0a78f4c935f0c0c07b83ed064d26b6267875a935701bc0ff80d493530fa419349a787de1b2a4d2c48900f2260e37b896d8e0a13ba4b4c05523a1257e8cd917691f30f541eb83a310312176182832690b701bc59748238032463a40fc055231d20560788057102920761bf81eb0305206e1eb8819865a442240bc3c701a9205616991d090231004226480f820e0512404c05f087520068e4873a86c30d841ad86708fff1b5c38e84c48ffb168c10447fba202005a3fbc40b22091fd6205843a8fe7097401a843c8fe319e436547ed8d8e19023f3c59f0a56082491f81368fc704dc8cd87108fc314bc09e47dd8eb645da3ebc50702411f560d481308f9f102c0d147cd80ae463a3e5c4e3081611723e4c1c9231d1f1e026918e85c3) (ReplayFast.packedGroup 6 0x6ac6bb4edd9cea37ca769c07300da37cc2388dfa9d4701cc0368d9508e2363a74cc07300de01b46d184711b3934ee4998e5d1a753a1631085d49d030e9419083fc9ceb11cc23f907086e71a541b9857a9ce718943654e6989e6142272fc3ad06dd397645a82691265393613691670279391e1ef8dcd8eb220aa6e1c6cb0b0e10ea6dbc07300e211e414390249b6b36cc1428db69af70a1c1478fb09ae30b141934d6f8b021b2a6b1cfe1050e37326afd02d04fe40026aac28304fe3fa269dc07300e2182422590269a6f09fc7114d2d80e601c4691c5bb0bf5347e3618d3a9a0b1bd43c58473245e113267fc2af05520cb4672c3a1072d31de2008469089930b60108029005e00d427d852097c7138c22e49699f7e0a0c7db4939861a4ada395c0c1017e18d2394c40d096d1c061228272800f0dfc15a8007030600140088700800f1cac39491830dfe1eac003809a925715a40c4470185d61c02491c1e9020204f248ec06703e2483248cc41b0ce11d4e179826c8e1703b4040429f853e1d4c385862e921f138420d84b0921b1b5c39286188f7b1c943de48d3873e31da398c0990e6122de35a839f0d9521b62db85c890cf16142d64865884a182c2e448558d8e1b140ec885392d2075a426c5bb0ba9211e30185b50b9213043a287d8907f175c2ea805f185920e62168435006d1cc60dc87310a1912ae00e84aa906f093c18b82c2905b0ed41f047fb8aa63072054c0590151192e80290150c2a40721f7c871012d09662ac8526812f025c12c88df0ce622a4469809711520314016827307de21546a880c3011a243441c80991c9a3a3419e83d91d490ee681a8eaf056a413214ac4b92021096604b83ef04b215ec4168853119109662af83ef21e9025e1f7886d04b2025c14a855f0a4e219406380c501861a4c431863507b218a41dd906e852b0fbc48680c50186024414a884d05320f641dd9030852b0fbc1dc83ef052a192c14c8093011e1fec49542959a4615f4049808f0529192e06280c301220f64818409784b2243404b83ef10ce213c04c864b0532251a325c08d01223a6212cc09707de024c048883710ce09646ae892d0c96251a12cc3ef012e20dc433890f0122211c12c8621128e190414c8313107e40d415e8281200920fe33b90dc84b3243c433802f003600b44a0844104b210a41278fee906f0fbc41b883f1163244c2c68918915f1a4c2bd483f907e214e2c9858f1245211e0628845805a09ca41fc3ef106f15ec416c093011e198427647fb8afa0a562bc8661020b157c293409787de3544049808f10a6025c41f8105106e22dc42282951166128e2be8576852b22bc4168673011a020c048808f02fa1adc40987370f722de404c84a31cb6391c0db81b5052a047c08e87fb030d21166ae88b3077305f4046808f0132397a082c8530ce6041419583b8820b214c04b83ef107e04144228093011a023c04c8e5f0aee347a422c32b0ce621341dcc3bb19c904161f78853012e20fc0498091108e15f44588299020a0ee44224105865619cc14c8ce50d6e0eb43a881049163214c04b83ef107e211c2be8d1f1a59211e1f7884701320234048808f1d32341472f483f921a20fc45846518ca2210e3a38508907f243404980911aba248c49c864b85320ee62539032812f023404780970c9620fc1d383b8907f025c3258d5d108a162c421464b8b3622c432586850ce6349c41f48b1811a023c1d3821b03b2069c2c0811b17c5192e2cd8673011a023c41b83a70c9633fc45786db0e8e086c0ec81a70b02046c6b8464b874e023404783b98b0e355204bc64b012e22bc6ae88b30b1622c204bcd5107de025c4294105820a026418982be812f1a143398093011a020c048808f0db22014351853f123a0cac14c8ce51f123cfc74c903307720edc04b84d519a5192e33985450c9634da6a3c6270da934de2a286730db220143518683116134b6049808d011e397c7cb84bb1f31349e2a28b8687df0fbc43888529a1f05f435b875722a533e66968cf906fe343a626c54f0a3921c61d2808d01220c8469b43ef87de21c2493c08d011e161c09581da921b0e9c046808f1da5234e4699227219e14fc46448359dd206b471643ef86ee228c6a88e7507de00b4158801b04aa20d4062802d04e60ac40488fdb121a3f8c1428fe6921b023c0488f79018a00b413983e919aa349a41ac0c5005a09cc1588091121a20d44938dd1051a402a493c0c5011a024413f8d631b2e35ec1f48cd51bc636d419e81ad106d20d60b381611a5a20d2486c091011e3df41408f8e87a719cc1dd83d287df0fbc6a88377114639d4062802d04e60ac414c892707d2335433988bd109a2434687811b0132313435b4d0f811a023c6a38cf8924f0fbc36480c50186249c1ec83f89a0b0a64486c673117a347c342857f0afa24345c349278562023400d802d07d634141bf8d5f04aa249a682c2b1003600b468243ef9aa20ddc45183ef1cea343a6b1c27f04fa37826afc2b705663a8a687c3eb018a00b4139883510da343c046809101323a2c725833d1d35349e7348e81106d343e14c889c9a0b341412a8d5e9a0b023404782b705663972493ce85056a3faa1f7c377114639d441a892707de0ddc4518e751a0a349c6878d5d110d3416158801b005a0954777493f849e224a493cd5106ee)) (q (ReplayFast.packedGroup 6 0x1c5633884110c5b170c01b444787b20f5c1cf910888870904316426b8c460c9a132c5850885098e18082748143151429d8914803301bc03680190142098c6d080191d31098e037847308f23d9a055c4f50a1100664d3826308ca00a400c8f071b16028438a89a70156098c6c3826509d63f82132c16b01fa1194038806d00c600a400c8447010a010c70d8ddb1b7a134c20281e30362036c21d85050aa6156409082650e22466c356826b030d169665885a4888f11940b5806d1b7a360469d8ded1e2e111c7c3801918f2299a69dc06d1c36134c04580711bb603f4176852f1003078c0738c9a889309542ed4447819603248f980a284cb03f43ad87111b49098e0558d8c8177036c40040ab814211e42398d8b134e1c540b580711afe3644131902d1abe0a0c232846d08e634ec23c801501760b6c82f82d30155098e23984791abe3b3c23c847300e240b40d8808501c200f40318019004e098c38c91c903aa026a131c1e301c200f407e81870f1e09941318447089245f26afc47908e601c46af4d938dde466c2834d9188e611e47eb4d7f934e119478b8d7e9b1f1e942844d7f814211b42398479216134ee7c38d3c934f3ec4050477b8ef6201c90e49078cc2447a3a7c3e70b4a1d3c3bf482388c61b2a3f1c33b0d951c5638a806d1da637da38ac0a108f211cc845450783e213a629781368143028403984e920fe122c83d44e989d2141c050469f8d3e11fc24290bc8d3f42a424590ac8a0f01cc0b58f3e89d30284274807100e63ed41438fce89d3141c27580a1091611fc2748d8b01c200f423280730052006434f80fd03c6082439e87150242141421d90ac8d3f01cc0378f5e8a0f02840398db7217913a60508d8b00e601c40d481b109d2409475f8507246609fc7fe450780e601c4812828320a513a66c581a90142122c0d8807310463b02247d1c9013502ae06580bb134e0c9a050c06d00e601bc6ce8d8b1be6123c0558dbb03c603f409b91a70e7a384c07484eb041206a40d88d7f00da01cc05d801901420ac427485071bcd13a6074806d00e601bc6ce81e301fa04dc8d3873d0e3247140388dd70192009404482f30466326c92a84e906f608240cf81ab1b55141e05d8019014201c4039806d1bae141c1648dcb04fa37aa283c0bb00320b2c05040ab80e601b4055816b1c2902ae036807308ca00a400c80ab0a0a141c21d8e06815701b4039806f0a6a046c0648025120e02ac6bf869f1b5606840de81708d3f01b4039811b120e02ac6bf80bb0032463c036807300de367407e81e9026e1c6438980ab1afe14d408d81a90242011c6e5817101760b6c0368073172a101c0e540ab80da01cc0378d9d01fa02ac6d581e90fc61a7a055c04300da01cc0378d9d01fa01c46eb80cb019200940d090d903520484388871523361bf455f81371bfa02ac0f18391013636ec6f382b1056a33546f549078a6a3074483448f80da01cc709848f0f06385239fcc1d08751a7e02181af0241123e247855308ca00a400c843b1b1914c6330851e891f01b40398df300de36742958e1502d636ec23280290032384c2d0848f0d4e15641ba8d8d087e34b469d448f80da01cc7098df300de36742958e1502d636ec2d085311276123c20f8d8c891f184434f873f091d3636039806d1b1a381c709847d1c2d363673c8e0f08ce388a6c5cd911b1601cc0368d8d1e9a37ca6c6cd911b2601cc0368d8d02ca363a6f0c2ed1bc139e62388eec9b1b362c6c88d8d1b25244606680c900de01b401480250d660a6c959913b0a5e1e244884de185e637826c6ce7900da11ac6c64e7980da05946ca4d8d82ca36326c8cf11090a364473c8f7500e63c6273ccd8b00e639e2788cd911b16364c039907102ca3c42789c62110993a8e2cc87090e41364623c846d1b16364c0398e7902ca3c4a6c5cd9308ca00a400c8d8b087614646c8847308f23c826c8c06d08ca00a400c843b0a323a8c6c84a67819602ec4d38a67064d362e0398d8b1e2a01cc0368f371b1d3e4e0de918e9b17362c7bac1651b2536661d181a09b1701b47ba8d8b1bee11e48454d8b9eea3e4c0368d9308e6362c0af8db90b4216b4036806f1fc236627bac07320f601b40398f751be53e4e2328d931e2f00a400c851708753b7e34186a29b2701cc76f8d931e2e05747d88fda9e2f05742d74d9380e6364c7c98f1709123c527c9c47708e63c7a6c9c07300da364c6c74edf80e63b7c7c94fb180e601b47d6910b1f6211bc7114fdb9e7e3f6a7f0c52f12293f6e039806f00da36ec70a859f1b3a14ac48a4fb180e601b48858e249f5b11dc23c8473218d3e4e039806d1be637e42378df69f13078c1064f878052006433e867b087d3dee8af83809ef302942044f7580e611cc245907e9e9b37ec2358df09e8309fc7f94f3f9e7e122424590be9e7f42ec24690bc9e6f122c78c4f078aa610ea6c9cd9308de3642777c78b237244048de800b026d3bb62358e0a901716ec2eb473f8e7e202a2fec5b50b9117e62fe865f0bf13b7e76f848d08ee41fa76fd07d08f2423a73cce79090a11b483f4e79a0e211e483c4e6588da41d26d2c1210a0a158a411c0bb104536266c48f75035e39e26c4c1b10356399261fc67b187d361e06680290961334e0f48cd29af335e46c48d73035a361a6bccedf1af206bc6d24edf8362) (q (ReplayFast.packedGroup 6 0xf8e1d086b521f2451c1f187f10ade0e64884866d06660cb44bf91df23ba0f5a4bfc0bd01a212c4010840d231e0b942ea825a8b4b08140e643e38b4a286487c85a512a216948a391dd234a12844f790f30d6e0f8c50991b50ca6195c33d8a15121a189c31485f5142d0f8e3ac820507c60cb441689cc8b4b451c2d2897f197247744fd4cb9874219dc51b91b50cb60e541d686b70c821d64899497f8742451c4bf857d236a19ec33b84a123ae46547f5497f8b4a19dc51c8681170e206629d8a1e8b4b43e48a3859b1972169440c858f12fd20668ee89fb148a08142a283a10cf608845d989d90ade20622d2d0f923ba166c2d291c6a3bf02fc069831d09620b8c010918ea3bb0c8432051c78b1e254a2d2d147197216948ee89fc90d318a44fc45a58cee43e42d286b710260f8c8698333065a0cd48e089db148618a489145a58a8a081433b86b70db2169440284eb219e0f8c199832d066a21a48e389ca87c71cdc3ac820507420e6c1ca817b075a2e041f1809506260b8a65cd1470942477c51b83a10cee32e451951dfa3be477452251dfa28e12848ee83a123af19dc51f8cb98db61b5c21487450e3613148eb8cb8a3bb15148ee50e186260f8a352c5c921c21a928eec6771fd5475e12691cb812a0b928a3d1cb228d473e25891cd89c218e28e5c641058a175c4878638a38f024c41c85d50bba106c12980369a4f1a0469351c18b76175c2ea82532377103487f84b0a36b15f45d951b18a0206742ba484789d6211a783ca3d1e0e28ea8cac5350b51451e14883a10d6a128487291470fe215f48ca51a1885239a28cad1b121db43b451b514789420a4487291a5232a46842be8bb30ca6195c33b91b5147a28948a384f3085230928dac6771fde1c5c31386290bea28ea8d9c6b5065a324a8d0c4a1052243948ca91a1236646c633b91b0a367183451e51b19fde46be51991ad8b1e28828d0d1950cee46847f351a9883212c28d2c41309be12c28d0c5450a762ce47f78b34a32b28fc8718a44a3271264029849ca1f316040ca90f89037068440d519183ea07e41cc518d8a7625f28c5c67b17651cbe3978778a30f16dc2e5d0fb0b9545fe188863c921b16dc486517782fa25d28bac67d17671ad45d9517381a20f5a366c0930a3a147c20686cca2db163c59648e1881a2382481c7eb0ee221b2470c5590a39227e3398675147d222600c890290e70064470486990622224439889f10d2459e1028221876a0882480c019120135ee3418d7aa2cb00c401982af01a612da8a8c0cf01a245428b1c30922bf07f41ea4b478c522d1a58ac53f1629448e34583b50da93eb610780d496f3448c5bc47bd8e8e1f62323c4e1061645422b6cfad0c8a191c30f87bd0ad93eb64098bff0f723eb28aec41b081a1752124c2490476175a8a8c2af006a12da8a7c1fb021e06828a3c53b144945162dd9124837308140dc51258d2617d288bc9ed076a272a7ddd04b0b423eea88ac56109312c462c6858f1621299e29f854915d91e0e53387828f4713d45bc87a30a11443e010825aa217194c365510789c218f2407c80f02ed43e62ba86590d662eca344c6810d12289a110c221219d43de12985daa1e719cc33b8a1aa1e307d406a50ef8db2201490e4877803221da876c58f1449439e0b9849702dd439650a8a1921c719d47f741b3840a06ca85ac5430a6e2802838c30b0c7540de1208307055d2bf62a185450a6e2bf2812c1f50455402e1dd91531ffb490c36a4e798b3a39e27f7c5b717fd3fae3408b869fcf489c3524f87840a386a776c5450a6e289a73cc5a1192137ae1bc8d189af714fc5c3400785de001a56ec0db15b91f9e0f387e6949b07ac5264d1f8d7e347a682c0e51a0925a66bd8968908f10944234ccd80d23332662c0e104112d760f88b5c98e703dc6f54c6f88f239e2495c1ed1255318610e8c7298bf0c0c6624a9d82022a725acc04316b11eae17a87aa8f4303a43d0479580d61e523c9c03b0f2531362c18c4c98a716047c3487b8afe21ea49cc1ff1271061e033818698a3021c359808b18c2443462f808918a649a4628919f18de199432e8eec9fcb1acc35a81a50066455406884b703fa028a488c06d00e62444203470b809a1c2a30bc3070c2d0b3e1678fe39e2e3f848e84bf3a3aa12c401a841917e60ab27f0c01f00423f6e1548fb181a612c27d6c64d0ad93e1e0ca85769eeb1b1c3628f4d832a3cfe2ba866f22113cde362889a9e2f02fc06082a91e2300d42584f078b722ffa776c5e70bfe2252769c4f91d3304ac2914e1b8d6e1cdc0da489b8a9e16a2445c22310cd21ee0ca89a690f308e413947ef865a0d9a3a5c6c501160214310889b11222e2c3f787450e96131421288791c36222c43d8885910a162c440487b8d8a226c310889117161fbc3a2808b010a13142128879085221ec20f87eb100e13e428e85350aaa228476f88809c37021c045841f085221ec2a7851d09e213e42b688849c2b0c0413c4ded8062007412d4deb87e608aa6dbc23904ed36ae33685fa9b4b459403c4d9180a247d2407c80f02f11d4e11987529b1b016c0984d8ba10e424430a90349b0310a465c4d7f8b06147a6afc0f70b5d34ee239869e99631a5c2dd85f494cf299c8854791a2120b143c8478394ce388c3c18e2494cf3eb479f47c781da1f1a4d3c4f90ae9) (ReplayFast.packedGroup 6 0x148a8c1c09913354586311811d0afe45d2892c5570a3d3f8e08d8c1c905b1a5c38a4449840a20b21f1c621089104761f1811d1431240e1da90ea8ee30c5c875411d8ee20f8c08e910d0942475425a84e1083610348928f75222a240a7f0c629052645846634903942a285c481860313fd3dd631086389b0f19e435a832d0d2a19c2481ca15142e27fc149842512051dc608e8d870ee22e4e31091d5096a13845c984488ee3361c1f1811d221a12848ea84e11e7e284450d8a150ee225444458a130b16283a79fc6231725361e08e91d501a603042708d278c722d46135863e968718cc1094997865a0e72350c6a110d913de27b8b188d4b1094352484390da210c3ec48478c4618e240dd0fb10d90f8e08e881b0d8e188c8ea84b501a600d415486c507c616b40688229006608741a043e3903604748ea84b50c42103420d84e1221a12841f19125132e44544234b09843607721f1c11d103612d42068621221a265c5a184f50b1a2d545a884291fc630941f18b08932f128408e881b0c4618844cb4b4d84e617fa4cbcb7d056e26642c68996908f28f451b8a41108e282a5a1c677169a349c5a14c9788523092634c4f518492e962c98b3496fb28ac2c68a329037047440d48658ca6195c2fa481ba39a47521a0c1a106811ffe516858d14690d0640d8398823b04743118f750682469431084a1132628644a88a1501321dc450d8621142a19d450c84a10dae243438e8629098a285c21284b30ac227fa3b8c5b70cea264c04c86810db21b4436b88050ee21c7443284c513fe107c24c853518d11fae1488b7c8683047431184a11eea0d044ad86210c461ffa38bc56121e90d0608e86231eea469431086c70d8a12841a087eb192e0adc4ab80990e2e2e9465c8a3e974b1a2c33b86d70da21c7440384c5083e108c5038ba509311c5e33b89f710261b6c86987352246189c38b817b0bf2110c79f4c97856e19dc3108e1b14751fae1a0811d0c4212843f58c97056e275264bc341023a188c7ba84a1056e1afc3118d870d8a46c47f0862112ae026464b4fe18d2e1ad4049919511a615c47f08ce1236600da64bc621065a19dc6c386230d8e1b144fb86db0e6a1c5c0bd919d1e7e0e5c2708f17079a32b23f5d1c70683047431191a50c421d2c1bd84a1133646a421487eb0682263c64b89a119731a4c89b4c97823a188c3108cb913350d064cd84290b6e19dc1da86d917fe1b4436d890d0ebe0bdc3b8874509ba189c6c084c5098217e464b80df04c2460c48e83409eeb1b142578f74a38f047431084a1238e128408e91df0b72186439291e58cee1b5a8efc6210c52471e15b8a3aa353188431186bf0d6a12844cd898d08520cb43f586972352138448784b1083219c28d4d1a50c4617e48ce844311a5467634b91a50c4617d42fc841b04e212c4899c0c1064e18fa3f5c6230c42266c2db919d133a18643f587710c0a172258fc63f075a44ca58acb15163d438631386b70eb21b4c870863ea2fb49bc3205147a4fa190287cc32d0d2e0daa872c75924993d3629d854715ed309633b8c2492971b445ff88070522433c7a6894a9fc719dc2a389498c163f9a261c449098515be2ad911e857f39a4512411d823a0afc50c43e38a6a126215fc3e30ade04742508a150cea0afa2d9c627062618fa08ec5b31e9a0f8c08e8677234a12844a4895b1fc6112425884e11a8e386c4ac4fe392b612844ab82b7885219dc36d86d11fde1d143b884c5056e36027a6c58107463d3208ec3e3023a3f8a48cc41912313f8e250856f0ffd386e36b87250525351e40585f90c7e32c492d4ba1849a202a261c4c30961223e29d8545166904761f1811d0adf473c224c03500421122261c0d301823f6a149c5b90c52186208ec5b3234a128408e82930d9215bc1cc9109075a19b41968677057e28fc4ea88210d161b6451d88251a8e4492149c11d07c61ad433b84a10db61d14149839f0fe228fc4d0842908430264262429389420a4c33b82bf921a0a5e3138638852719dc4fb8a3f13361fc404c86b70e6e1c5c0bd8a7d0aea13848d4411d8b66469408e86c90ade0e6488483ad0cc619b465c86770d021b64410882514761b5431385f4823b16cc1f184a1057e2e841cf88b71e7e196c0bd8395075a32e404486771336223c3408293052e026435b86db0db21cdc3a28825036a06dc26284c30daa079c074811f023a1084268917c97432e8465cc4290b6e19dc36887710c1a17225d0c67713ee266c04c86b70e6e1c5c0bd85750832473a38bcb81036a2e8451942bf8cee3fbc38b86b71336189c3a88099057e2fce189863c895f386c7f08fe30886024c5f983a3032a076406980d1095e43fc2ba81db223a091c330814702ba086c1b583d68b6712841f182911c3632e487283e31c3632e42218291234a128487c9147238e16cc4ad51d7862619028e3c581032a22dc32c8574a28f0f8c70d8cb9228d46d627080d4a28f110c14891a50942451a8cac39f065a0f0c1cb51478ffe19dc38b8fef0c4e17e478345b38cee1c5c5ff8fef0c4e16cc4ab8f070b0206542ff86610ae943e61f18f1721f212c401a910785520bfc83850f981a63f6e19391068fff19dc3ff4e1b806200cc7ed47ff933e28f421480990ffd32e67f08cb9006a112620d840d089132e6258824921fd25fe4cf80991c35)))) (q (q (ReplayFast.packedGroup 6 0x48b480682871bd149160ec815f03b5490e8438eaf0976422a920d0d9034d48fe2c085729157181c49948a580de41b480d8f53067a22941d888aaa4733f8c4fa523580de03241ea8364a45f14042ba522d850a0a3c6e94b998ce62e62915c9c9077627726e6c5850d9536062b18170902f0ea40c681c701aa0c1417143c5878a205a2a0cac50a822b4a636c1950af112be7c384af043a31b47c34bf7817e02f41eb4b298cc22e72257cf870aa612ba30cc5b70c3112be90c84ae96470c0c1eb4b1d876a0f7a58cc4f509e62b6a257c4af16322fdc6c08a1a96333e1c2af8663223d1e8e2af84b289ef122c5bd44af9b9a0e8c58c84af164613dc3d18b2896332c642578593163937366308f86992f373436a456f8d2615ba594cc9716512c8e5918b3289ef13d427b4d7b8ce635ea914c53f1441489e88d83fc8c5b170431647f380be1fca912c7050e81486633a8fea936f14fc2a289b697ef19bc5fb44af832a0e8c25747558eaa1de26c0c9a11462488452247ef8f7a3602221c32d08861fba7c3cf87243228a65148593143d488e29b91a0a4371a4c8974f87a432460a5d3c587174e3e1c90d5221894e0ada90dc12b0ab2147a7f1c58d1fc5186e2db861aa43306541d18bf70cde12be8848581032a12bc2bb52178ea21f6a694c6d70b6e34a22f4c2690bd148460a5815103ad1fae2708919096d1e8e253842901561e8c3d4817b0e4a1fac8844b2388522c8a8c3c675230d483633b90fb1b01482e1878700a40f1754902c05f04a9435e86b86a2a40719cc7f551ff8b1e2872872d0e50d6d47ee38987868983150c26051378cc644da8fcc0db23922d628fac56111c147ce2118c24a3e320e42ea51ef8bae175489ec05f227a10ea62cd10918b20e5a8f6c031006a140a8f5c30f04e5477e3418b98a39b188440544c189ea1304253858a8983108c275850909821c743d451c78c4217725d0c6211741470627a90daa363007c01a843a990f19ec2dd8c8695e7181c3088af28a93152456b519d862e0f7a2a4c54915892c8e2798c2495fb023c011917494cf2c8c57e8a67233946a686385a11fb13d3619a839496472c8c7a691a896472c4c591854115dd46a658585391675467658c853d15e9199e2c3812b0cce2af40ed51838b1e163450e5175872e0e640488334a2db023c0488398a2c3167c2ce8fc69f933f242d0909e866b0ccc19a8036a23b204c3dc90da998f10342584ba78b0e2e9a63dc5b90c5231ec66350a98b0e04ac2ab85249fc7163c56d4fdb8c421fc27c3c6610a22447a723ce470da93c1e2fd85f717ff138c8824ba78ab221ea4cfc5bb0bb11c5635a803706661c524bfc40d096920c608e86a5036e20c451b858b945e162c512487b82561492418c11d0afe2e9c08e883110f6256e2ac88e186ee43d243dc11d0cfa15fc5a684f90aea05ec43d81b711c227ec4ad8a37147a081433a897e906304742bf84f90aea05ec43d81b70cfa12845ff88b70c4618844ad899f113e20c25ffc11d0afe13e42ba817b10f606dc52289fb12b628dc33986db1fd61cd429a8fe303652d363118bb291c318847c341b7969a47540db86c5239906de5a6811d036e12d420c88e096fb16348b64b4d823a13e42bf81b7234a238425884e11eea2d342ac894a969b155460e90f502c212722ffc3010c7506de08e86a5036e17fc366ca310d43164c2c68b3a8bff06dc25a840d083204743508957169a475406984b5006a138479f82a911a60e7c20d803301a2443404984a1034244742ff83ad1fc21ffa350c11d0d4a06dc25a840d083204743508b7d169a16dc1d084b50066475406880d30ce612843664b7d836e12d42068419023a2d340db91d5096a00cc35083a101a2034c1a08623096a103420d8033006a47542708bff23822df25ffc2910ce6128478386230bb60b1431e46a1836e12d42068419006600d48ea80d3023a0aa43508b4d8b0e3a62350c0d10182034c350444388860e522ffcb870cc617fc5a68443061a0e625c3d109072e0c2415449578b0608a42d649498ce62e1a366c34105222ffa352c583174d1a861a086c71fb511d6243848108ea42a20dbc11d0cfa128427c857f10f615d40bd86cd116e188c31081b7113e257441889a0836f04742bf86cd0cfa22dc310887b0ce606dc4ab86a11e6e2554352860d1fcd1a9629f89528d43255c339894b1292253a0dbc6cd023a13e42bf85750cfa22dc310862302f612840db860d22c2047433e857f116e188c31084a109f215d40bd81b70b6e1a9434085570a3a107c35046a59296264429a86a4a2c3128408e84f90afe15d40bd86731061252629a8948836f19cc8c186d70d6e1c7439b81b68d4b182c352494b8afe13e428e8c1d081a017421e46cd823a15fc4a586cc9f0f2ecc261c6210985252e31084c30c4245d2366c11d10f6458427c857f0aea1b3444f89a112ba27f40bd8ba7147202647c3490d8ce614d47f548318db6026439a8745036d1b368b0811d10f646744ab811d10f6128441889590ce6243431385b70d9920c63398e1a8d9b047443d88310ce613e42bf85750cfa128489984b1006a00848d986cd0a6a252a899c0d3226546768b0811d09f215fc2ba867302f612845d386db0e6a1d148d4919d040a2e048c190e1121946768ce898ea35326648cec099036f13140db841f0236) (ReplayFast.packedGroup 6 0x107c3bb8b1916211dde40287a50a122b5c2c68ad48ccf0874940458b9a5a13ea260c58b1e26199c21786211016017c2dd84c11582095411c853516523c1a333cb550b172b0426085351812162a321c60715f515062a0853b0a8e2b1a2c5c58b0c86130429a812b1839190e53384c08b173e1c11184c10a6a2b04321887b0b15190e3218621044619045998a7c8c873e1c11184c11582162c29a86670c8619ac5ce46438c42175c5a290d9019e03445c9927a8b17150c456858b134113063bb85bb1e261884405805f04aa08e433d8027005a27ec56084c1104229f4318864290431fec6e6865d24a224445a185f68eef088c26088210cf618843fd92030eee27f44f583b11462290c52284a71fc1208626082230c4219ec3fd920321e627f44f583b11486208452247fb8d6a0e8c6e6477782561fea321c62122fa084c2d644c18982088c3bb8f130c864a2490186cc8eef3e1c260822315821ddc90189a113fa3b4c2c547779f0e13041119203134227f42c592890c87331c27091328b1727ac1d8919f0ef21ddc36c90d30c86162c36a49b58ce643ba261c08f01224422260c62117f2130c1118ffd16aa3e1c91f90f30db21de42608ae7156626d48cfc3b1233945ae31085d68987088c2614129825201827f5c0931fd545a635e80a308c645a49224ffd9ffa311219fc3b10709097e1d980a304be0cfa89ec1d902ba076a865c0b9018a0c9a814d0cb02d64244369906c9ffb088c2528b9306262b044fd862116aa0f8c599902917f229f47fe90598406499c5ef5029844612941f1862117f248fc91c4ffd9f0e07640ee8109247e43627f3c193245d3876365924f03b10f8e1f184b0894b034c2524b558c422d52456c673115a43ba5aacf13227a202a10cc05304312b065aa8c4495672acc7fe8c691581360602f85d4915b2bcc2a285470c0e2c1a439c8731112006467b83b511592e4e067916a96ab088c2c3862116aa18e4599913d1e252d56310880b04463dd4599c72b10b912960608326844727ec310867b074e12942c282231b9a07640ee8b5523c64a62252c3a707b627ec310867b1666161c45b86cb0d662e4c158832125624614171825304a2028c1fc9269055e467c8b28219094244348a891b705d2129486c83b30496135c26d8c5123ce07cc18d4b938c42161c10d8b558cf60e9c3658665116e24445aa85da96670e9c4fd86210cf63f9c59988b70d962e4c190918504360fe25c9c21b16ab0e9c0ec81dd25521e1211ec66d047a481a599c21b1fce27ec5998b55074e188419082e304a24aba5b8c1fd21b12d567f3862116aa04a412a80350b7e10ec2ea4b558b022ccc7f389fb034e2d1486c80bd0ee607ec6c04b4580622dc2599cfe7074e27ec3108f8706423a0417183f923320e440d3816102ca299c19083ad0b022e4c9078b3316aa2d1425390291c3a0a0c82c520f8c421a045ef880321a6483c36a4fe7874e27ec310867b1fce22dc36586650bb6086c488c91103b2077404792a90212478c02e80a31fd7103401b4fe784364902260d0f309823f9c51c44c1a1e63fac50d8a3109822832920c9fb25723dd4310880b0b02175c2ee86410b7a444c18f843b0c6a034402e9240a5772b041dd8a88a57318844fd83a725623e1a95bc0fd026d4ac619082e6952b135454a52af87f23dee18482ae84bf097c7bd52aba3ba0952954c03500621acc86c916901a24a9e95980a29d3313ec74c52a1a5420de2599c58f0d422cca93fc12324fd4a96936817100de00da47fc62911fd4a8e1b392a182b20dba94fc30d04e94a6e18886348317062c0eb81f70231162e2c58a38a52f14bc66949fba52e015c94d89fb1e2618848e880f125054a761d883e0a53727ec31092910bb94a5e4fd91c6a52b14042c0923f0aea12c40c990fea52713cc50f458b8b1616343148a2c9aab198c696833486af1ad41bc832d0ac610441ab817093f718844fd8d54a5230b4c3204b0395ea31a4581528f8d2e4a3693e867094d34964534528b8762291a6aacabd01e21902552c03d00f12a7e54f83b115492a465488dc51aaa3f7a944c4f9247d4a1e1b581130ce14a1605f80bd07a94a0e395863c9be727ac14c8a44938b11c42458df2936b26d430489c4a503154c2d8527d865e49f291ac071019648d293fc37924db05040b84a91a4da2a42865d0cb0da6429293ec331006d27ee4fd82d3188949ee31a863ea4f3368c2978e16a4ef3d242979054a2730c3c13a50d7a272028a7f1c68121ad2c6e8c18a04953f3f8c5654a69953e0eec5344b1196222c6a93ac60711fd370e21d85bd0bad27ee02c8dc290d321a44fd508da11a1b4c834526f837a043c0b7526d851209f46e94dc38752188433d85d70cca16f46e1526b9bf64134141901a841f062c091820f034d498e0d3817103f6050486c50b5a16a283c29e89fea4bf161c27d8037024e147a92ecead210a12ec84451ab83ba076c10790d89ffb2acc2118aac95d319bc1b34ad987623ff41c34aa5954a164c5514a49876246aa2a4c5451491150e2a48ad115b2150c57445498a92151c2a28aca9bd308742d74b1b9626164c58d4a91a01a35546f44a5b95220eec52d5259876a0ec452b4ae795ce163457452558216043433852538bca2d72925c5870a3e05ac0ee4219843202027d6c2191f59491e0fc83d4a45b)) (q (ReplayFast.packedGroup 6 0x642c7887e819711b485840c98b0e4462031c4311d090066031893b2262018c49d801911fa44a41e988ef116a018c49d891501960324039807100de1a4c1eb8e5d076a407c2978f3a87a7018c49d801923ea23f2066c52f068d028619583af0685018e03188ab12660334065807300de245449a86350c523da429790c080c7006403188fd0c1a35fc497890b0b763a140508915083e0efe5ef88050f4a39a2031c82f019601cc038806f00da018c01385f90c4e24d490e8cf7100a0eb40f987e91b8622d41e983b5077e2344477839f0c36198c1ca89150552165c93c82b106421b9c93b461b80e201cc2fc86270bf634b4336892f072a0a4430d4dc380e601c40378d838d2e076c336836e9aff18344978d058c4233fe218884c99a70c2c6708cfe997b17cc89c4c6d8b0231b25acc0db16b131562c08fe690e718944394c098afe31525d9c6b52551041634a837502091b9603386e48dbb021c36e4b4380ce3bba597c1e3256d1e3e23f804100f10d1e682847322021e3c0098005068d2ca60438cd2960719d436c4afda236489c31ec6c70c792b9e02e843a9583154c6bf4ab3860645fa54fd1470c7127ee1a88670924f18cc31f49018cc2198c08c48f98746023c04880c3018a23e457e48ad81da4742444c5bd085e1752003c0dd000d21ee6e185dc902f0ec44ef47e3a2f6028a2c5c66d0cbe0da2292d1890de113062f8867084470ec487541db8d2e17ea014c0290a4a3c4c217858709820ea44fd86210cf61f8c45681da843300e417141db93f6088c26083a90052149478984370c42202c12889270b161f8c21785bb0b0e19ec09581dd04320cec0ed92350d431a5c27d928c83b721dc014858709820ea44fd812b03ba076c49386210a4a202c1288f13086e10bc01b81930d4218c43198fac8d4300a42928f130b0e13041d489fb0256077410c8223086e18844058251124e162c0ed8c7f02ea14d43f183d10c7e496c1ab90290d42184454f46a18d424aea2c5c37902561a5c2c5924a89fb13e427e90d88a4b27ec11184c1075200a444485250fc621ec12882530b0e249c40b92351d3114962c3812b03ba05ac29248178446205c26089fb07521f8c444887b04a200a449382530b0e3a62456cdcd0d66244490488a5896a028a444c7e30052161c26083a9044627ec44488a5004a032491a913d0256436427c924a914b088c26083a90052249c31089fb0b0e10bc43984370fc613ec01b812703b6043c92588a501a60c7417189b10c7d22968af827506c9222611184c1075200a4493862110e61f8c1bc83d104ee22b4444801924ea2292456c621098227ec1d48587085e21cc21b8037024e077410c833b0b0e19ec31090e9098121ce2df82510bad205e444801924ea21ca3f1c0290b0e24023bbd037007217da0e1c249055d00e631982ae805300e42dd8621107e3c4c260880b04a610ec2058029005e2fe488982510752088c4fd867b0eee070c5738b2905c612a43f1881714ce45a23bbc0390b76188478984c11016094c21d840b17f209441d489fb0cf616042c28777115a12a42b188238f062c6a40bc3790d2e20b41a585fa8eef00a401791b30c820ea419182c524b617ec2fc86630c62205c3c840398c42190426083a913f6188433d877700722acc0e18ae7095213041d4862110452ace310867b176621ea01cc0390b02161436647778072222426083a90c4219ec889877704a609442548ce71fd63de4365803909820ea4310867b0eee339c254888904a2444c1298feb1ef2373421d840b083e16042b18a6715651dde26083a913f6188433d8ac117661dda560c5850b021aec310841f007219ec2eb866d0cbe16f44df80530ac6299c22f8ab38f062c0a411c67b0ac6299c411403989820ea44fd86210cf600e45598ae715812ca665e82af061618fa573c21d1b9a2cbc0ec8e1d0d66048c5b880d115af47540514ac193f613041d4803915661ddc12886210cf6158c5338ac105c612a44114ac1997a22b2559c039120313040e1c621231500e626083a9056227ec31081a90b0a070c01c856314ce3ab43bb8251115a12a46fc87930c22423a3bbc62105ca0b9c3bb85d686af0d5c83648ff8b7e45aa01cc1c30b0a27ec01c811d0ac6299c7569085097a41da439c01910e623fc4804543806e06448ba40398982070c2c282b113f618840d480390b7a102c2b18a671d5a41f42eb8641211e12a46fc84790f250d5e80782871bdd070e31083570a8613044fd83a906ae070c43d825104a6088c2c285810c4248e42b18a67115a0c4c18e84a920b249fc87f86350c7122b61719071055d21ee31082e505ce176c3bbc31d0b7e0aba0e1c3570c42070c2a1c5bd0ba9070e260822306f20d5c2c283a90c42177412982510ac6190419684c30f2212a40e181bf2549143e0918ab486af0d5c2a1841f04460de42c2858109820ea44fd8621007200d44108641062612a42b18a6717be20143d2905924c6046c2878b1086af088c26086210cf600e41bc832d0b0a1aec1d4802108220d441cb81c3037e0d5c0408323250500e626085430b0a16041d482b113f618840d4843b0072094c02982e505ce33b41898a670ac62f7c406875923060f9c1ef81e515ba3b4474a82871b05150e11185850a861ddc5ef482185ca0b9c18e82ae8eef088c2c285430b02) (q (ReplayFast.packedGroup 6 0x43d41eb839d02c2059c4248605011a023c0d3884b11b2416445d4849811a023c0d388b9109233e446b48bd9c5a171c71c445384ba228c34a80b9003602042b0912c84bb22f422980c501860974460894511b20dcc1ea88f70762031400d802d04ea096c6ea82811b8d230612e88bd08a6372c2f28605018a030c016894111ae0dcc1ea88f5076209d46ea425d917a114c6e580c500360244016808f065a0e6c12e88970bca1814430893f04ea370245ec4531b9615e42f288968af3031406386350af122a61bf88c1076a22a22bcc0c5005a09ec0498dd9012224146ef85e11285116e33180c5005a09ec0618091011e111c1ce845b117a250c46e85e50776375222dcd51018a00b413d80c7012218d422d8579120a179445d83bb11b124166e886151bbd15e66f186151c09116e062802d04f6024c6ff8d9f1bb23bac19e88ba88a703140618091011e114c22d86630d2e111a22dc45b08a6372c06280c30122023c2bc866d088e44bc297891e8af3114c062802d0bf645842fd845324f615ec2bc8941125a183c4828d9d0b1a24f22bcc4530126023c2bc84ed0cc219ac33785fb24f615ec93c45798126023c2be85790cc219ac33785fb24f636742bd89410c1e2412458c1ad0411116e22d8453018600ac458814501260d3c6fa48b188a622c4061802b094e051434b834f0af6251a458c0c300560514049808f0d2e0d3c1af81db0cd613b42bd892c88b7024c6cf808d1aea12ec6d044538bbe372c049808d0106024404788a3243635446cd8b6108a635d46cb8d9f05ea13642028da100d6037c22d4795a372113a229d21b1aa2366c34985df012600bc00d84d90a5e1e54491845308a210042328e09087e357477888b09247023c0498dad02021e2c88085068f2b177c046808f0f2a1e1c8c489231b5235dc1bf81011255248e3ca878b220214bc048808f1b4e040449183bb1c2136a62ef8795237213640f7806b0106023c17a887f237a037c6d74d9b8bbe024c0478dff1b52366c43fc1e9020214bc43f8794a5030fbc93bc091011e49da93fc091011e0e841cc5277873e0e62708c091011e369c6cb8b658f2a2d944954dcba4ee372c7088946a4f703140618091011e0d342234e11812638444a092791b3a49ec48284251c0d372e349857b06ea031401682731bae006c6e5527b805e006c22084a71aba24b26cec02f003612746ce849aa4f324f42c7891e9c3338642f18dd6a4ef031400d802d04ea375c6e5c28104b6372a6f3c0911bce024c7088e190c2a251c8a28942866f00d40198336a4eb188c3f852678742499c1528f4ca4cf00dc0ce9174a1ef189421b90f6a4c70b94927c0f1231d325e1d88c972539492e89385a8a47f2e8c91f8d64a42f0b0c90b85cca48b10a450d524188e632ba91fc4731a95489e9138eed8cf219f47768a0ea4734ab42fb523581fa04e2917c3791a35489e29a918a9ddb3bb450f521d9466093c4cc520f8d8216c2904c67d1425481e29a8e790b3e3232383c7070e81479e0f792b6a3c716d469851b781ca1e3a8cfc67914191efe33d867d0f7d462e36085a8966b14d4360867b0a8a18342d48b34a2ff18cc31d468f8d2e0dba2f4c68f0bd145ee4688e150c7545e68ae84b0a2df19f41d48a5ea2d3495401b516186b209ca8a3c6250bad20b693e882ca27b19ec0e5862515793676220854f08792cc60328b3084bf1af435c82df04bd2cc6033806b1b39082e2d0820a81c7019407182eb1661009e01a802d004e007c1d18f4ca26719f4359857f0d9544962be8585034122b602688aca2334a9c20680a2a1ff017428e438387760cac1c150ef8b0e148a874c6c30d82075a85cc1b1035639627c7d0650bca403a574c66115d12a6e04480871f1d299654d83bb14c941de11c835f195140ae2968b2ea0470794074870e9fd30c2c15740a18d1e09a40504f739ee60a2c140900c9ee73fa41428fde9de710942e44ef18aa2447a775ceeb204617848154eeb8bca178c85c4e779cee311c0d88bb09cef06bc0d58bb49cc7398c0d781ab1ced398e73181b11ee53b8e7718e3a9db73b6c7174ee19dc206b47784ee39de606b47714edb9db606b47755071849e28fa4c6c9d5049e263282cc3bb19e9211642280d4a05300fc03c4ffd84f209d41aa82449fcf040409b4fe1820206127e4c3a703b13da667082a69e573c842398f189ddf14bc78c4ed38aca0682756c2ef22dd3a660f28f2a9d2b14b42a54e5d880a134c2274e5b807601e2724c583250138760cf8dc3803a370a1c2c32b070937e604480871cb5370e019843c9b4b014412d82551aff18942ea497192e616344b847fd81d21ff2696d1611f9134a6120830704e52d5e5a78b250a8a2d5a63bc4df0826068a468c30f04f1226e2c1889a90531acc46847c38b3206148c487c28e471c8c4144b9d874a4a624d3c05f1fd524ee33a8d28877f14ec1df406f80de45d40878036926b07d40cf40178806012c00b493383f245e2292c1850a4a01e2497c4d918ed245626984050899242e2cf81e719891f860f887e091fb394c6ba82871c9123be2bf89a691a316043f848b581c2061c01e8da49157136c22880fd03de21fe3c59101026d0e5e0ca866f072d20be8a987670ef24a723f4d08f20fa179480c46e787460e5a30dc5871739165e5a68f8687a7161c09591248033) (ReplayFast.packedGroup 6 0x94015834d18be346490388f5185614bc68648f58cf219f45898b35167523ce09f86530cb619640b6816306d207f408c48e583be177c23280fb1aca23046208339026a1c843c688df0be6352c2668451089e14b42008d6b092e350246fc6530cb61964347836b03fa23660b081188b8f0c8418e804b0062194c32d82750b8e23040a0836b188205b44738d6a8b8f171c18e803104ea0c8402586530cb6188c46f88e511b205040b6836a91b3188c191801d0096237c46c48ed98663524473c52b244d239633c83791a1a179466448df8c7200cc46e45c78c4618e401985c711bb138c0d145c7809619ec6f685c711ba05b465145c78646012c46e801d010219ec24b816d02ae342c6158d0d0b8e14bc59e48dd8646007402588d9810219ec33e84ab0931235e46b85e30bca353a46bccdd0bc2333a025c04b1735233629d8af8809719f433d84ab064223240a08b6f00ce0ce433d8ded16f603ec01886231722012c5d1863903e204d438c84bf16ce0b245c1808904621abc2008281172a32f45bf48c98cf20de45c448c5827e0462461c53b147122e633d8ded118600fc45c48c381ca01e437b87050066007433d867d0f42463c2208bb5097e321245dc4bb0362322245cc03d17d922ce6768ce705c9005e00b88b308ca19ec33e84391a79005e19082b1117201d4032848308da12146b58d4b11820ce4461815902ca05ac45d8c11192a03f40c38b5b22022f7416482d319e632fc8d280890462005c6ad48c39172121468d48b9916622e45cd48c18cf248ba45fc0350042347a45dcb6f090a310245cc8b308ca0c8c04080531a7a22cc6b284811ac205b468a48b3916611f423d847f1ad62e8c0b68d1a8f7f01643df48b388ca19ec33e84391a82122c2438b911a7e05b468548a98cf619f421c4897979634d48d284bb1a71224e64d8b4310fb004c226487190e23fdc80d827f1bf521c6438828705023712438cfdf051a374a431c39b03fa0e5242bc2170b5d213e916926a907725a46da8dbe847b08f412b48019f560a1c6d847b9851a0a046d9477987620ed45274707822a067a37ec3b525151ba62b786408b2b040437e86f90dfe469c05b86df0d56340c0c1457988e6119c707456f81ea128e0298080863311f485d4181907e10e20bfc01f006a10fa011c02d003602e406280230d36213c310889310e205fc158832703020c6413a88d90af209541bc8f72863305fc42782b1003600b42b7418190e205fc158884f1126006c01681810ade23da0c0c17f004619cc18b822282ff008c427889310e2128c308817f03020c6446188d91e26107c218886310f90c6606280c308b60f5c93f4181803600b412a86e882ff22741bd8871018a030c1ea84a30046184433988130eca1ee436c882510e2224c42786810b2a225c0be817f10ae20ec1d48cfd0b1a23ca0bfc0230946213c44988710c2205f40bf8319030219cc36c87790126020c1d890eb253a477c1428315100215a47ab906720420d4c6a843198ce61b64402877911520ec4875929d17be164c18c859f0a961c1c1044897a382225c454c8f711ca341447348978126023c1d88c150daa18547ce487190e2213c449801b005a09548e688969127181c011487d98d221f2443c585043a159a441c67321d5218e462853b11911a0e3418b988947221c251888d0b1e220a430c5830b51213e011860d1125142e279853b0a15212e25390e28a9f153c2d848458862316c62646e9804618343038861239a218a2b7c2552399008e011856f24f1008e01180c7005e1ba40d1483585ea1b92374c0c7005e008c882869f8d2644a22b7c023018e00bc34f91050ade068a34fc91f0946164c49644a38126023c25144c78cc619b42fa44478132131a081c4790d3d008e081802311450fbe41a8ed886e739bc7b581af1dd1008e89880230186031c05c80c5108a0dcc00d802d07ae0fbc93f832704aa213a1f7c023012600b404783ef09da15dc86886c510950fbe1b980230186031c05c80c5108a0a1c1eb80930122023c1f78f7d2012401c2b488cd11da0ebc45943ef86e6008c06180c70172031442282871aa2023c1eb8b6100ca024c046808307de3e147c18e591e523e0426a847901b214bc17a86e912290fbe6a88373018a030c1eb82870046031c05c8845012622a48108f3b203e15a4297891286e70dcc1f780c3018a0dcc048808f24ee44dc223484f850e0a3c1468fdc907b2d8c0d34579818e02440478997253618ea081c1032262228a22dc091011e0cb41cd44538976405a12ec1af1ce1040e081825d018e03140618023017221146918693114509760818579107a031c06288a304ba116c31a84531bcd0976046808f223e15ec894816502d6069c6bc825c907b20f4312884b818e2a7a41ec0c50172006c040883d064d21266c48ee2907b47d44514579988a040a229c0c5018e18d4016827b1c3217942bc425d9096182441e410384ba114c42489410c0a251445f80c7018a030c01180b901260234048808f108a17e431389470b6e22e42239281073a23ec6a8884f24b2448c0b088250206403c75287d3050212f42e648b98cc636aa427c8bf0d160314061808d011e0f646a888df250223ec64b8203034e33e44274849818e03140618023017200ac00d8091011e020442291290ac247d40a286630d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164439681d90262008402e88970d8219f432c811d1259225e1468bdc83b300fc36086c30cf206a40ec8793176a038403c86ef0dea466c36f8897178e07941048bc30b360de40b2814b06722f645d685c70275225e0fe839107a91cb60af815d028e225c39681a90f262f5244bc6530cb60da469489228e5b1b040fc85a904551646605801706460c841588bd50f2606a40d881af191a318c8128d1503171b040b585a88307060c454818b08fe225a0c5c8a90306062c16288bf0e5a19ec33e894101ca01945e584b90f1e2f4437786f70e0a24f48c08bbf01122f848d284d105ee2f34277875b08021644226493d89c212c2396c8a90306062c16288bf00961b0433e86590562250c25d84bf0e5a34e2454c18303160b1445f867b0cfa250400b818317aa060c0c582c5117e012c15888a9125b354c25e8d3c91531b0433e86590e5b04740d48792823b12c425a80d1023a067c2ba418b996e060c5dc803b002e036419080790dee1c1415887930352062c33d867d064612ec25f8cb3195610343968441195e01742668bed09de06bc2cd902518951cb60c18bb9007622a42488cbb0a4b133c0e4c59d11bd060e169893d0a4a060c232847f0f7e32aa0c1c525127a1cb416982c9193a02240c58323063a188c49681a9037a07246258bed007a03fc039808d00ca18e4271807916ea216c62f86ef03be307c65384cf233602dc3ad8183076e04d2496c525127a0b4c4a280591956469449649458646463a292c93d0e5a0b4c0c58075064632bc2398cbf0a4a126c4a2496980aa04c24a2c67b233e1f263068a068a4b11cc16987c919662da40d481bd0392312c5f680ff007a15a40f685248f93016433d867d0f9124f61698cb68e5b0b4c0728cb683170c74190818b01c2036463892371769062e0c5872d08ca225c1698cab196e1efc920489788ca22a469e8473112d1cb60c5867b0cfa0c74190872d196e34f491b82c500be22fc220472d8316012c33e82b10e5a24f44a28c8517961e4c0d481b11b1a30024a2c2c5117e250e33d867d1283017c220493d8cfa31c46558bb90f2606a40d88bed123f0174098472d831619ec33e82d31956016439687c9881a1102396c18b05a632ac02c8c71009619f465987c900f2001401e8bed026207040d48c4b03c21ed4396846d8ad206120c5c31d064201040c5846d05a632dc23f8079123e1bda496c4b91965247e16987b5196d11b6190831d031601042368bd508fe01e43e4c6f70f6b1c143d0446d80960ac43da847f08da35148d284bd1aa51ed63da84bf196d1ed633e8793035206c46c684bf1815062e6388c8d246e12fc5da411997ca2d645d641078cf61b0c191862317762fbc0468d20809719ec33c8323064200746f6804b0232041c084818b06f2057409183390f6a307c6258c710d56038488086f5002e396c8c78bb88f6b19ec33e84ab0096062c08c812302ba007419187c90f6a0a346a047c981c203648c78bb48f6b0c8433c818b06f20ce408c8109020e012c3e487b492270a3462047c9851a1f223dac3210cf2062c1bc83390232059408481070096319c00b8c3d0f6a40a23e4c48320521bbc8cd843f98821aac635418b8232012c00e83230316038406c8c7d0f922f0a0c5c119020e012c19083230cf637b4651803f031600940158bbb123e132403a8033003a19e433e81771a2a24b421f8d0b122611fc49e491f8992048c0af822b1a32166c46f8d148317034408c81071856042462b867b1bda328c0258025005600c43608659063a062c62f857518fa03844a08d0b1226247c377822f2336332435583390ca9250633d867d0955247e025802500560c740188119020e19ec6f68ca30212315c0c58c5f18fa03846158087007e019407d89130dde466c3568507080634348868d108317194c32d836904e6248a08cc04b00ea19ec6f680fb0cb619e432c8321123e077c09f811903ea05bc1bc833903162fb460f8c71007a04d4070893fa2021bd4482c01700f1062e025803f031523b61468c948317247c32d8659027e04641908679009601d40fa816f06f20ce40ef88ed01f61b0433e89050b5a158c232818b00f233a461c48b9997a18e20c5c91f0cb6196409f8119009607d436186c103160c8c23288b8923f23b4025867b1bda00c418e891f028205641398ca3124709fc664491f81f619ec6f6804b11da00940158bbb120a00cc00e8623123e32dc5f68c1f007a24fc232892300f2364c657493f899219ec33c867d087e32ac23f893d0f1d247e02588ed004a00ac5dd8905099219e433e803f123e24b400b8079127b1bdc38292650ac524b602580750066007433d867d0c46248c220849a923f012c07d88ed004a00ac5dd89050c4630e448f86ef2336248c2838d449247138c31c491f8096244e00b9028920b03940708c8d02d63452476c8ed009619ec6f68cbb051a35aa47bc1ef04fe34ac1a68cd691e719e46f548ed8a6a239636085a91185237e07289a491873bb42e3c6790cfa171c29b853f1435171e33c88c32411012e191801d00960204190867b1bda00940158679063a188c31c85c70c62035409f88e511da237c1bc8ca305023322476c01d010218e409f88e50c6200c4329865b0be61954479918b11ee0da40b388ed11f6358461e8e790a5e287a47dd2070a5223d247bc0310caa) (ReplayFast.packedGroup 6 0x30ac0ab88a911e5041e5ac86ff0dbe06c4021867906f219f40f18add0ffa166c4798563092e052a023c32100020ce400b88c904061b0419182d30e1601342b388c311e6055c1a740018406005c19082b10002060c02388c917362dbc07481e3020e05bc5b5834d16b603f45c68b6705922e0c267872c820f194c32d81830642005c02388c9023205941b48b6f1736000402586c30c4608c4459826f020e016c59f410780020c8400b80471192188c36188b304de01c4083423183c603a433e8969038206a45b986ab234e1cf42d08208808f04640b18001046204640b681830d86188c1de8d290caa30ac6518bfb05ca338c116806701fa061c023870b01121c6424a84970d5e34342008d0a877b0004118811902da060c03886530cb61b0c191831d0c460da41a7801f009a09d4083c2e50c7218c401c83cd020d0d3e0b682030d8202042b38495092e328c68d834f0b4234521a7c67b18563434685852f077908c6028811c8307046400b8157069d046610186c10b62046410180170d82060c4548b9e830705841188c0f0406060a118c1610cf20c84000837906a6080c1588183187a10fc0c3870b0e42119438287a11ac1047633d8aba8003005c0008b7f023a335c664815511ce308a08ec16d1991000600b8001023a08c41a7c159171108c600b8203173e060e90788c2823b080c0008157241e055408cc8c31a310006158811d0462000408c816d18562d6c0b1816d17f504660b68bc2800308c40c1811d00960c84158859100020d3c08c8bcd18662d6c601411981d2062c3ce879b234e472408c85c783c614b409d40018cfa0584027813103522f0c6158d0d1a2a078c2d1800115b91646329865b11e610fc0b0836a8463060c08e80170ca6196c19082b111922dbc5ca8b6706d6078c06d8b5b16d605945cf852d02761c843828b9b031713342d1846f09dd060e08e8203002e1b04158818304622dbc5b38b5b16d605945cf85b11736168c5cf818b174508c632d8653064219e408e818306f20dbc0b0816d04611176010845c84630ac421f82030d821b0c0ee86790cfa16c41a785a304622eb45f281b1244e25e429d89888463168c07482030d8216c403986230c72138c08381fd046110fe5ec8c3d16b6303a1a7cbd518162d6c61c4231840608c407e8e770fcd08c6608818b8a5623d20c1c0170ca6196c191832105620dac4648bc318562d6c5fd804f0102124c68a814b897e342a08ec2030ca6196c19082d30306052c32d86530cf20c84311837906de18e400b82d3031601cc271810703fa04740b090e90f8d062e5bd8c1f0e1612544738cba83070b4c1648203002e1b04190818303160a045bd8caf0e1605b42b388fb1975062e5d18cf3188235946a5816101120bcc0f180e9099a027c60841838ca6196c0a5c36b11820a04651411d85022e8a04fc0fd0dc9005e04f80e103160c8433c837902960d3c1a68339023a060c025801720521bbc8cd827f0cfa308c0c386ab17e2313c0e08968813f062c190867906f2052c1a6809f030609fc63a414b813e060c476818b029605641188913030508c60c1818b02960594118828d182108c60708183064219e40c58379067200fc49f818682970474164818302960a34679414b823a01d433c83210316027c0c18379106a052c0b8867d009625a40e08339056208c42c880e1087d16466408c1b0b22311a21fc6790642062c0c18379106a052c21f828d1a5d10fe0c18231023a01d433c83210316027c0b8867d009625a40e0837906720ac421f8c3d18ce16462c886aa887f060c118811d00ea027c0b8867d009625a40e0803f056210fc60b87ab0e9a1bcc482443f83ca047403a86790642062c04f81710cfa012c4b481c103520de419c81830b8e331439e828d234e10fa2e3c1e503060c8433c818b06f20ce401f859b0b8e24fc09d414b82960d4c44b4835813e0c8433c818b06f2060c03a86c1023605c41a98835115316c4461483584fe335a04fc18b0d8205ac2d4809e8e5b022441a409f831619e4190815102d605741bc8339023a0b240c183230562027c6078bf517ca171c118872d035206f45f38a9d06fe2ff41a6889784fe2fc2396cc73204a077c0fc8be702762ff42c8c719080747143d5409f831619e4190815102d60de419c811d0592060c01f806506460ac44618cef187a022411880fd11ee04d438c91c50d5e027c639902503f2319c3d58d2a813f0ffc33d867d013e110469f8401080635248d28d5683b3007c8c7418b83060a3468d411d830600fc1918321002e076407280790dde466c08e8bc30cf20de42c883391752062c0b58159176a061c5d6418b8d822f6491385c70b62087433c8379067205440c58bad0d562ec22c8c67906f20ce43608165029605745ec8bad0b62225c5da411d83b2005c02582b10f2612fc25d859106420c8c00b82b10f2606a40ec80e5030600fc03c84bf0dde466c02586c10cf219f41bc83390e5a047409881650296057402e85b1190a34fc61888978b8e19660f1813a823b005c15887930352076425d84bf00961b0433e865918020474603472d83521b0433e8659036206bc39688bb023a3212396c16b03162394633418b831640922c8c1a90d8219f432c8d0b1a220476206811c83b3005c31186c303060934172804b0cfa0c8c18e83210562)) (q (ReplayFast.packedGroup 6 0x13a40018009000a00fc09a8e2d0e42469c673878d0bbe1b8471d85f31c8a239e26882fd2379230e22791b90f3a1e8245cc4650f411abe2718011060a1abc49f47b581c201e237fcb4308990dfe45485b08483004417482f1127e38ca008c8c31ae600442328e3f017a38d40b68e41094611ec71c41f7892a12b2008ce3f00220dfc71d84cb11cd004671f81df03ee38ac0088e3703fe07f47138ca50482390429581370f6a1c82120c8c30dfd004671f84e9132e230c6b9801103ee38ac1208e2f00d2077c17c856a802338fc274837f1c76090471780d10116021c0588e3d1c52104c0fd81fd1c4e38dc008852b220a125472041f79c7e13a41208e2f03be07dc0fa81f91172389a274c0e501d213a24cbc5df06fe38ec4618d73132e124c71c837f1c7631dc023499786fe38ec068846092db32d471e437f9c7e0904717806903be0dfc71381ff03f607dc71b8e291c560be404380e912da35cc239856a92db0dfc713896d02ae265a408c4671021265e71f837f1c4e07dc71585a11c8216bc237852915ed25b671f837f1c4e07ec714808703be0904717806903ee38ac07481ff1c6e0be4232856a86ff14bc1bf48b99c6e38a465282f9067a26a23cbc79d09dd0dfe71f87971c56133407483471ae60dfc3a647979c7e13341208e2f10c607d40fc8d731c5238dc072852f0f2d0dfe71f84cd048238bc296837f1c56218c0fa81f91ae638a471b80e50f2d0dfe71f80e9133e090471785c706fe22e2476c43f1ae5230e7218241050e38ba45cc33d1c6d22a6362864089d338ac4318d7286ff077c0ff81fd1c4e3294274428f915238da120c2411c4e10fc147424184820dfc14747eb8e421e3422842419a5238c404480cf04e600d400f827900ce02f41478863010238ac23287eb0be6230c1208e451c8238fc71b82f709a203a42d1896d20451fae0678273003e02f4147808108ca218c7158d291c62022413c85df03be38ec71a816d1c8214b471f80e9099a1144449878b05ea440471b813703fa32921bfc7eb017a09bc19c813310c638ac72188b91c660a2c71a8e2d00a21dcc12d816d0b7639046d2849306fd1fae4318e2b017a033c66f827504f238b419c8e43051638d4719816d06e20c9c72088ed06ff38ec56e8e3e851f390c6b981df019e2eac5d4828d051e38b471a8e3310f20d4c1a6834b06720d547138e37132e38ac0fa8cd51c52329416286ab1c621c641bf9189125606243698e3d0aca1fac7224b35a20604ea57cc52f08a126a604386e4932f35cc57c8e45051a38b44d489971c752be63698e369353033c2f98cde932f038429784d9068e38fa479c33904e5239e8d28e3c848317cc1208e431ae608e457c424184720c3401a802d003e218c04082411c76230c22b8e43135605cc47989a911cd090600f808108ca09047188e4505ee09bc01885df09b6265c2288b351626389a59ac8631c56078c5a180e91c7d265e0188b13132d1bfe37f8d72962707fc0a24af9851a38b245ec1ef124522e671388631c56294407a8301067209d42ef88bd0102119445c817321ce125471c8e3f1c761004266844f0f164404297813a917303d4180833906e205b41358e4110c638ac71f8add117238ea56ec0e90b8e267e0c587050e4122f64318e2b1c86014402988bd133e38e471a8e3f08fa05b403e8e410b4616bc5824a9981ee216a54bc07106ba19c4208811309f6140a532c405089d298e1ee820c94c30c3c52dc6d31c8900460f78067067a294c8de91db23d200441364a53801600347264a5183c60794713835f1c6d293e72180c1017a02fc05c89a51ae624fc47249a5851a390a4cbc52f1c4d15ae267856a931335cc4a2c28f1c85250e1c89036928338d48cc8e2c927f01b407a80d4925b0794177875a9247022417a91bc922738bc482c2871c8523ee2088c9891ef1e643d048f588de1d322c8c44f0bca390a201c24104720b7471f84cd00d60ac44318e2b01d223d41d282e50d8a077420183e91c69100e1208e310112090c11680311c6e0e542c882f5033e49c42018e2891eb090411c82dd01ea38fc00f808108ca0c04718808904d60b941d083d50f4238dc38282f5204523ce120823905ba38d40b388ed07d22e72476c24104720b7407a830104d62a1c53e82e491cf38b4472c28b1c65232607a8e330516390a461c495118344140608080917f03ac277459183ca07bc2c848bb86a638d214fc2f7053d22a61a68e34912f124c251486382ce38d241ac2851c851eae3ce91b90a5211423a6ce410dff05b471a46af8046390a2c8ce27029e38aa2a4cced1c6110fe0aa8e34877b147c30d8c5c869f0d3c53183bb15310d3e1da83b114a108c653283b50762294a0c1c18307621de41da85488307296c2a2814b94c20eec54b4119996e32ac25f8bb8820f0e84431404b83621e4a023c0171e3612f471f4017897e12e471e4001802e00040238b77009605ac0a88b9f11ce2dba025c0171712011e000804702ce05b40aa8c9111ce306a023c00118fa011c0b48d18808f000463e9227029e14ac6154001802e012c33c867d06460c84000833906f22324023804f029202040988163185611940d488f303c6345407485a30ffa1d04382818b09de343426591a51a21011e190867900020ce41bc8bfb0562011c5e180171192080c3608d15020e) (q (ReplayFast.packedGroup 6 0x3faa008c0e1019900260088d731226068c7198009002235cc92d89a51c59091605f82728013091471780111ae638fc004835e851f08e447d4009802200246b9424580220e22120c53f0a8a2b4a119c465095907960f9875a834700444c440b38c2a0a7a01fc2ff1ae10096694925b05c9005e1228274802300440368e430046005c72281a3004a00fc71983050c62035201fce3f004a068c2ef803f1c76005c7228e43004601b400884cd08e2079418780d509c202cc71e879d080a1e52012c1a3002e3914721802300da00945d58ba9017e03d47198e3f046638bc2f8828b1c5a38d4028887904720d2c01b822f11f610644b642339c86030405f802305d9068e01f8e3b1c86068c71785e5002e391401188631c5600440f28e33051e38fc71e84cd08e2101446141e5906a38ba0d1c03f1c76005c7228e430046218c715806d00220c3c4688ced2272337c5288e31003e38b446480d50102119420188631c5638fc2d084e90992022401f8e3b00d613bc2b5879f05d61b7c719820d07b6129201fc1a3002e391401f84e300fe11820d1ce43002e39143578e330be61642023c05124e500fe00b8e450d5e38cc2718e43004601b400880d5061e164200bce43004601b401280470bc617847178e3b1c7e005c7168051047200fc01b40179192390c02385df0bc238ec71f85e31c5e008c00881a3092638e400b84df255a23920d1c08119061172023ce3f0e9a011c71d8e4308e213a426d88631c561eac0c540478346030426f8e3f1c7a079431381a31c7e16cc4318e2b0b42137c11982970c4618844e08b4f16a6093c2db8047242d08ce89385ac83cb115c2518cb48347390c011806d004a068c7198285051638bc7168051047200dc20584171b49068e72180230482218c715806d002203d45f7893f255a38c41818e2f011208cc21f8e3700d2389c0f2833d1c7e09b427491e911cd003e26681e308de14b40d1800f1125068e23781a2851f1384182893e8347078c29686fe8167218c71584cd11ea168445f403f8816104c4b640099c6a0ce41a9834d1c4e002471b4025804a38ec26c8031079e38bc179830d11e60f3c71782f30166389c0f880251c7614bc0d18e29007e03ec14791db0112250c71842f3851e38dc0128e3b01f602cc71383630fc2469c1e78e2f03e214bc033803f23b6248c718830705e6296a1b1c3cf1c5e0ce40188362879f02cc713844f067a0f3c71b444f804a38ec2278e450bce02cc71381f10a5e00fc07d828f14a6476a1e7c8351c66009471d81a31c5202cc713803f01f60ce471a83e9079e38c4044828f03e214bc64d444f906a38cc0598e2703e2009471d852f007e03ec182828f19360bce0d18e29006600c4044808b1c6238f427082af033a12da0d1c0b31c4e021c0128e3b007e0a3c71f84cd252d00960d18e2f004a0e220d1c0251ae60bcc19c80310caa0d7a012c2f3067202cc7138031004a113c71b40258a92068c012802b0022115c03f8e4301aa0c0c1868e330b230a1471745498066007446044c181824412227c33d1c5e0d8e5308272834700cc0d180b31c4e00fc07d84c909be38f471f81f1011613a464d8e3f09d202cc7138067099207c401f84df1c7a022c3ad86ef006614ac22f8e410922125471c878f1ae50bce17980b31c4e13240f88e3f09d203ec01f84df1c7a022c37242f3806644141b18d73089e38bc179835f928a38ca179c03106be0c04179444f86c60e264828d7286c70d8c390870510c638ac45c8e3e86c702cc71381f10166389c07d813486bf02cc71380fb06be0c14180830305fe39147178e371c62390c2f187530e921c7c55f435f8166389c01f80fb004a00ac00880d5127e035c07b8e3f1ae638ac0f181350dca440400186f5132d0bce4cf8e450be609d2059c0b306be38cc18082f286bf10fc4c4418983120bf62b284b6816702cc179ce2f120a23b2176c011050a0a1c719893f1ae50a3e2748e3e84f70abc67282a8816722ec0188272807f00fc174803104e600fc0598e4505fa0a3a09ec363027902ce01f82e901f600c405984e309c238fc71d8e3d05da09ec19c82f306be389c29787e106c7440c48a435f806200fc17482ed04f62eac5d4810f02260d8c1af8e3719a61522179c47311ea35ca176c0b309c638ec2708e3d080a38fc01f80b501f600cc00e802500562eac5d485df1c8611c4227878723120bb41bd8335125608bc08b8e2885db02cc2ef84e11c7a138c71d803f05d203ec0188011055e38c417a8e3707b224e419c8b5d1c4d02ce01f82e9004a00ac018801101aa02cc1578e3105ea38dc5278940816700ac1748025007e00cc00e803117562ea419a80b304ea08be2f684c0816700cc1bd803f05d203ec0898501022e389c25b8e291c7a18d42ef85f316ca38ea01fc2e9004a00ac01880111c5e0bb41798e331c6200fc5dd82a8807f38bc1798e3105d200c415782fb1c8a138471e84e31c7610140128e3f05e638c41768e3305f238dc05a80b3016203ec019801d00560dec19a8391071238a4495872723721e44716822f0d9e00fc6b988f50b212cee0f3856a93531a5c13785f6933f134471f454985ea38c2004c1ef00ce13a4004899f0dde1bcc8c0919b026a002c00988e71c8a2a1c71d84cd0dc2248c2ef8548933f13a44cbc0790916390a004c1ef00ce) (ReplayFast.packedGroup 6 0x4cc05a805100da034c174830f061a0c0488c8b7316c61abc47380fd218a42fc82290a509a61cb254dc0e903c6019c11c8d2924b609cc8a480bf05d20c3c5b988e7217e411485284cd01120f7418d82b1056a2af476848e781d2078c03385a3001e40f484c90c101120f7426891711f111b960f180b5092e124c11c8f21218e42f407e852d0dca34a492d82732086417c174830f0112039c64d84db21911b962328493217a125c863852d016a3c8481587210f1a24548618d67040604cc028806d0d5f08e47f58331023a096c0b985d106aa19c4280897e816b02d40b0908a816b02d408480fb16de2e0c0f18b7f0672125c2498465026a469c39e86e5217e3e8c2d187fd0d5e06a476080ed103d1b9607d81e3067204d4390878d01d2042419880510472133437285df08a214b46b6810c8dcb33b454d88e6816b01b411c89a717062dfc19c8b6f092e124c232805116d6023c0628cdf0bbe02d485e90c309a62e4205ac0b50106023c0b08b8316fe0ce45b78497092603a4372907e816b031466f85df011a023c5c18b7f06722dbc24b849308ca02d45c88b8921792e465c6878b2202171c3558fa8971b1144532852d21892e2676084bb216d1b960f184cd001e1b940808fa896e72dcc82a410d821a321c12d4b83829205847a94b7f84722dde92d8273061e18fa5b9d05f001e418a5b7c15b02c23f125b5c83904b52d865b08aba96cf14b409e4b639e1e3c947908f191e0a0bbc0074abb80a22aea5b0ccb1092621322edcd8d123e176a12cc3750d2a09621fcc3f903d2078c0f78f7087f30fe40f081eb1e610fe674c8f26873b0fe41ce407180e200dc13a82730a02321a5afc4e122721ca4280822e8f6f021c3db4b538a5623b2383c1fd071e1c1a5a4c39f07292d1e86790d522452d0e4188988967f079c0f88f3495f32be47eb859d235109161228080962701b4027916895f3167c8d449fba4fa27ea569c089010a3a72517c625145e21cc41c4abf8a5214ac7aa4ab38cc619b42fb4a618d8e473452fc2d10c8129763648b5e94b70ea44ae4a53930a164c4c04a5182f623ba40dc6751035293e0798772948b181c3088a0894832acc1ea4a3d86220f523bdc77b07c128be51785d4826300cc0108130946f18343088acc945f2f2412985dc944b21cc8f84a19a226247a505c3b50762271a4ecc20525391ee633687b8938319b419891f0935b081464b48b991722f7a088c11116251dde33686630cd219bc6708776916304940968036905b050441646af83c222c2020c0410d5d269626c8af8801f03a4007418b81d2062a2bcc4710af1097e35a825e81c70224071494180622502488c6b51221001e0f5800685070a0c66846038aae180a2b5c6570ad510fe1ba843e90231334408499f811a4ad24cbc0d91cb524ce1818932925f14a449748f9805e23e2495c623125526262bf8bc48b2306ec2c8496d810a37e20fdc1fb22b5194633b86508a870e8c2a1494586624a1a4a1c6231041250600e929492231af448846678b0a199a49cc10924dd23e600d88f892570e9495849139d464ada482c39f22e923ee0778b6891eb03bc7c948f380b644aa458c0db116123b60f48fe691cf09dc13a833905d21b92472c059081a10f2468c1fd19592326310863108ae351a461cedd20f515ae32f866d0cca15aa460c7bd1cd10afe15f90ec8e9f08143a745978b02165a44ec559223d2266311916e90c709d467385bf0bad1f3e1928c448f571a4c8a28d2310160c3c43c409d80fe027407c46fb893e1f3c24e46cf89f20f4a317c3a70d9d180e09684330a4114e62da85e88a6319ec73942bf857e291448688c2857f14c450c855f0966290408289d9057e282c3018a3d144a188429c82690c1245ec81745318abe160c2d587ab1de2057429846038cea180c2da90fb1de5156e37d862e857f156c52288630d8a188479b88c10b5228f450c88050a6a10a43d282be90c715742ad85a90b0628642d786410c7245f407b8a451132227442b80d509c6126420f88628ab7156c461ca250b5215f42c98a2e9183230451b8bdf0a7e2892460c6c5180a16a245dc67d18c922e6918929c90c70efc51248558c1209a48134835813243741614801874620a23f0cb451b190cde19b8a548f730da41b5830d002d1eae2a890f48f2b16d420b478f85e617da3adc53f1dbd069e2c381dd034e0e8c27e429fa2360a7a3a6c49708710d1e26683468e93078c10447278cda0cc419788391d091c7e50386ff885227fa053c0ef014d092631082488d9f0dc4680436d86e20e7c1e1836d07ed011e16280468d5f120c30ac90b23c21ed22e4c9b125360e522d9c1090341164608481f5034115ae52a845e8a93292452e44e989c21ca222ec62310a9106e20d84b4889f2d1c5a4428d889e0a3440085a11ac50a363dc828d050216846ed444f889e3ebc2d09000889f113c22e827f0b423eda22ec5a11b7d113e69b902c887f158434a85268833188c8ee441788521722201c22715c50fe66cc8394879f188c3204389812601c418791b486c719843378368851f01c4147435f886214843358e84868b14ac1a2435385320e0a1a6c3b523390c1e29d91a085ff0e8c35a867d14bd0bce336865f06cd079626781e485db0c44661429f874e0fe214bc0e91359068e11c8ce704ae481478940cd80b2)))) (q (q (ReplayFast.packedGroup 6 0x14b483d409b815a026c0d78f98815b23b48f38f9e8137010c38c872123921e3412a82b1013602b406e845120a5001e7bb8c8f1faa3f347e38e7d1f7a06bc29680dd05de001c5948fb909a634a43578fd0810701b40288493016a177c24b846504060fe4041815519f6061c09d81d5027a081c09c80c5165e3adc8278719062e47e20eac0fd08ca08e492d830103460b5419c825b056210b46588b5b096e3afc5b38ec4830f02d467d8203092e124c028806d01d63cb461d8f5d1ca23d6492d804701fe01ac06d86af1e8629342698f6082ab01fc16d82370c8104ee10183f90e7a04ec8d381d5256d04f605680e720a614b43f5902a818b03f40288497016a020c10183f90bbe124c23283dd02723e4482980c5153a1cb41d7813d20ad04ee07e873d0e76469c8c4818720560ce47d08d29103a40ea041c20307f2427c7b28fa501fa06ac0418ecd046e41741ee80e7040e1cf439d91a72312061c40e83391a524102041c1ab0472036c02180830b2a026c1ee82b10346417209cc1d50a5a0f7482940eb84723cb47a38e511e66078404183dd1eb202ee8cc8f4e816b119403880bb016a3b542498f15092e3c7c29680eb181a014408e823900da04e4694925b04e6452477f8f0305d20c3c78680891e4607bc26d889301ce3bd40b38f088273096c2e886e481d708e46db929f22720ce47868f2303de178426d87eb027502ee11c806d00e2008c028825b1072045408b85d10176364405a84970926119408e807f01d6059c47a81390672055413a80d3198e3d3c844907b0a5a48d4390878d122a420a0eacf590a5a42520aac1f511ea1a5c65886e506d20e243f19184827308e4028825b0ba634a492d87ed05c503ae11c8c8f02e619c41aa8b768177364410180b500e2008c24b805100da2dfc05d83ad023a08e412d81730ba2174c4e0883906aa045c33886b312fe028a05dcb7f0672080c05a80bb01d60ac47ac904f16b60b4c75b40bb96fe0ce410180b5092e124c232831301761cb40758f59212a427c84d80fd03c62d9a05dc2030176428c075d19921cd02ee18980710046125c249823900da0bc455d8cb1107233b494f80fb017503167a3905d20a64184815852d0b8d02ee7ac904f212a428c81c909f03c6039c26d80890a5a326a05ac071004608e4028806d017501c60628071016a3d9a05dc10f16d502d60aa908a810706ac02181d5017501c6028823904b61e6c1878879047244e42f685f10d5604e40628051023a01b421685d30106024493489c100e22a5c7b184bb1ca60b2c456408384721e6c89c85df0d5604e42328493016a031418684cd1156023c04680831dae3d8c7a48f451e5e394c53280eb00860ad40d7848f0f0d020e11c91390bbe053c83b8155206a22f47df905b20a203a417a8082917b03ac175908701070234041808f099a01ac53291b9237a12ec75c81eb1cd522ae216879b061e21e411c91390bda1aac09c8493018a0c34028811d00da20e445590770226028c94748aba27217b42ef84cd00d611946218f631e923d14372808b14ca03ac1758f2f237207b48de479b8d5618fa09cc2390e5a04e413980d3198d04e6206823911ce04e2396c40d00a201b411c8feb01260474187887923ee49f45af46ab847201440368ce724b60c040d1825b11ce0b5421686ab096f2d8c25b46ab818a1aac0d182d30e5a053c72984bb1ec51cb673f84bb1fa51aae92d80b500a208e412d842d03460ac467388e70bbe0b4c2328493018a0c34266863109621e84232879d0f3646e48e48a651e3a2d64764430d9ebe055483f40c5816a125c249846504720c340628d2924b609cc8a48db7061e1aac7e7816720fd1aae2ef80670e5a133445588bd0a5a11448dc8a9b1e023c143558f0e9537479c7e5816720d922f67ec8167211d22ae2668721234e1e3445e852d08a11cb679090c72142432429688aa8b8f136c3f540c5816a125c249846500a2047411c806d0672031479090c7217a359c296923504b61c8421685d30f1a245486180931fd627045af8cb102733ec413a40c58672125c24984650472014403685c704c633b413a929f22720314069825b085a20e425880fb0272430482a903d2132134407581ef0e5904e654d8139026a14b40f790a4953713340338721234e1e3445e852d122a40fc82d86ab213922f60339063208a4294355c0eb1179171e23285df0b8e1aac390878d13491aae47385ed067202d424b8051023a08e403686ab04b62a6c91a852d1ada1b947d44a9b98261b9477345c791ce17b413880b5092e124c028811d047201b46a68f1904b610b42e986e51f4612dc0f490b7099642fc29585c6896f024c27084b7138201c22e3d0bf0b8e42da489c4bb1d811b96216808f1072045c94745c78ad21674489430d816a125c249846503c61b9454d8339061a33b42ef85c7030e1c848d3878d0e7a2dbc85f87fd035206c476082cb23852dbe2ef89a48b8f3c9478c84cd0b8e2d8629687ea861b119424984970dca2a6c19c8203026602d411c8051061a337c2ef88e704b605cc21691990c6212c45b08f2515ba3c625b0c0e903c603f40c3910316c12d8e27092b296c32d8481e9099216e132c3964b61899a2e32473c697016a125c249805119622d842fa86c50cd6170428f8440861b124c24b86e515360ce407481e30406) (ReplayFast.packedGroup 6 0x4a72170c67305c116ae45c8203040a39245384541a4061a0c53386fd0ef6150429a85aa8ef7233457845ab8b561b76306877a8b57080c33986d921d6209418991230b56189c333c6c50c751376547896722ce2a9a10ec21d0713281419fc58f1401087644586fd107208741c4866709ba0cfc29a812b183a2c6a19fc1a9067d199e333821c871308743338307954e163c551421d90721bf41c4821d060e1376565858f158d0c1e1838aef0b1e2bb2183c1a9067e1514502421d87121bf441c8a07043a2b142a086850d4620143d28306843b16140d4821d24760cfe19590cf168e22e46898805101a13743b3875907060cfc92482eb0db90e2641c8aa107122caa41cc82d0cce1a0e535868314d920b6538858f14d920761dd876514a20e123f5ca51105d1b7607386dc8fc745dc58046fd8dfa296437e83bb151d1ef667082ac8f3719d469840c98cfa03223c9c8991f0d1e1e5028d7b14011cee3038b0c8e5b3abc84584bf20f11c9e0d78792897b12f4390c721097612e47534721a0e612fc75444bd9d56420c25e907481d7252c4c44019803203aa0c3c019030d01c600c8070808f006402340838032020a38fc01911e51c5600c88b08dcb006451746af80322412355c01913f51a8600c882c8cd30064512464980322702316c01911a1186e00c87268c330064316429f80320a7a066c019019917c600c89a685db006417645c78032499a2cac019251d15e600c8bc88a9f00647a6454380322bf2280c0190a8513fe00c8fac878b00641e244fb8032497a26dc01924f90cd600c833489a700648ba44c180321c5225bc0191071123e00c8bee88d7006462f445180322eea20bc01916e9084e00c821287fb006488d40d58032035201bc019006d0fbe00c84fa875f09942574307860e2b1a1d1ceef1dad0e5e6128649129107d625381f4871314ec551437b87460e5c636437395ea10a45874355882e1ef48d043198a7e2a8a186c22907ed0bd66dc85a11bed0ba613291d085b715fc60c42d5899a11320d3c62522dd01b62ab81a70c35006600c88770aba01b2039c1e7041101b643b807300da1272056c0ad1eb50ad62c1854e806319f40188ce109f20682131c67107263da2112c22507f9032e1318e23019642f213dc66d0cc619a433785fb2416131a131cd3b0af2385a122c32b13a508de32f86610aaa2faa10cc5bf0472175a103c9b7137a14ec4dc41e1a0fe13640f04011952a387c86190b71fa600447b141f590da312430c41e1a0fe3f148458f53002237ea09ec13d07dd06b60f081af035a3bd20f0c009035639f20eac6c5161209aa0d1c6bf0c71061e04790f082ab1c7c2118a14827b0dcc0d881ab1cad04ee8c18a2882733f5c7678b5b1e41026e2be85830a0500e620584930981001e0288239000e020405f80c119be026c3fb8038826b11ac18c411da16642fc23390c6821b25ac0be8ac8813701b40288239023a001c1228081017202fc66f809b0bda12a48fb825b007204d434b85d304aa1c2c4df832d021904d621786a0821b298410c40eb86ba01c454b409b80a2001c04080bf19be08e404d824481bb07c42978b3513490316042808b1ccd02ee1d08394800f08e4003913900a2096c13182550c4a18ea05ac089010a022c74f40ad8a5e14ac84b408391621482038c6b30ce2011e28084ff006d001e00382390073014412d85bb1b49001e11c800704c644e431f40078472014455d85d304aa4a4411c806d00e2008c55d883901f601445bf8493013609c42e9842d096e17b434b83390bbe020c24b8465023a00e4056816702c2466405d804707f2001c05a8f1e815b037401c80ad047201b40388023157620e407d805116fe124c04d82710ba610b425b927d0bda1a5c19c85df0106125c08e83691a2e1b94589804702e6031482b8b5d20a5037601c80ad00a208e4036807100462dfc34b849301362aec216883924fa095413885d3096e17b408e831305c649a43728b13008e03ec13885df047209ec7f4919906f641ec8418b651f3102d678a8f1b09a602d201ccb7f157601b4038802300fe020c34b80510926026c216927d0072059c1b488c905d903163c889328073014411c806d16fe124c04d8abb0bda047401c80bb8dca1aec4888fe4807301b4028823916fe124c0388023013609c455d85d3085a12dc93e88390672020c24b803902e6043405d84bb191630dc6ac8add1a8502ee5d78bb717b62b745e74039847201b40388023157602b45bf807f01060144249809b085a49f412a85d32332339401c82e30c62080495640b596c204d2056c23900a2095416887ec808f020c0238ed4813708e4658825a810701c4011823900a201b45bb825b028220e2023c11b016a011c041809b00a23cb47a38f5907f23ccc07580ff03560f7407388ad0596081c7a1873b2312207204dc14f02ce3d3a041d0770175011e08d80b500e2008c2498465047201440368ce724b60c0402381a305aa08dc2ef825b19620ac44e0842d107212dc1cd80fb02823d847968f5d1e86394426981af14ca1e1c8c491c9103a2d647ac89331e65001e041806d00a208e42498071004602d424b846501fa001c92d830103460b5419c825b1962270421684b706d2059c1fc8fd51f9a2d9c7e840078bbe02d424b849308ca0144036800702ce3aac11c90890136)) (q (ReplayFast.packedGroup 6 0x3ac306823b044a088c03086730aba462c57182030c0e480c59e853b164a160c5a690e513850c0e2be86ca8447089401880610aba088c31380eb0d0218343038aeb15860ec436a882b0eb20dfa111c03101d618fc18986730c1a181c575822315850b6e3038b568477181c57542258062063a075c0eb11a600c40308ced07860e7c8ca802306e218bc1b683f507ee2ba41b2831f064a054c8a7885b093a138c63b86390d8a15ca075c0eb0062018410ac22915c5075e1148566831f18340ea8d7b025903ae07583cb07920eb43ae8371031e00c411284e11312075a075c18f06e21d7401880eb004608541fe84e1131218340ea858f11510856018837101d60c7c108c0d10c6907563038b3c831f07541e583ad0c721b1401880610eba155c0c781d78d0219cc36c88250c1a1b545be8ba5089d075601886390d8a29f41b883f7042a01843ae8557031e04963f18124831f13e41de88ee82e31a6c30088ce825b181c5a741258c1a28ca04ec211074e16040c7809c80c31834308873a806300c41b8812507920f2c11286310c7218fc36283ed0b5a00c409283c300c104960188371024a08a41fb86c90b59049634b803106e21064030839f088501863ae803106e2049405e80d1079608540a183f700c20d941b1858b0d7a1b242f98171025a0754040890d02ed07562ab883882e305bc0b985230aae128a092c67d00620dc434b802306060f24112863124a229f431f86390d8a05c40ea812d024a18642fb89a90bea0d6452a871483ab1b141f68225018208ec0ea81d70e1624e463c805905b62dc2112c02307fa03543f68224860700c41b88697004603ac1fe863114fa1e3c1fb826f0606051c38a836908b2131a181c697004600c41b880eb07fa18c431c86c502e218bc11dc68305b6387447741718046155c22b871f0be903ae3f683f4813b214c7e4406d80460ff48bf80d480c3008c53e854307960fda018c0eb0ef600c403086270d020eb433986ec80c3155c03685ef0aae01b48a1869700460f5431f809d00c2127449f8b4310390276011855700da18fc8a1867d0d2e0cac2fb846b127e19ac2e185c1093e180c350871502e101b634b802304e20c0c2fb86670e3d00c6075877b0aae008c27286310062050c44791930932360c215911904de17b4417403181d61dec2728631068a18cc31385570cfa1a5c01180d500fe127424f8455150e17ac4478433223212c40a086a1105e136c4c484f115d2144c28a8151006213f403686dd0c6e11441d5406d82a201b490880f10fd900c62ab802301aa01fc24f9119073a0274449803104760a943f1921d027a18344c346dd8fd620ec2c786dc9077167c41d47eb8fd622a62c9860d16811fae33987eb12fa2adc59c817d2239224e1ce809d054a02a2447c455150e1a3c337860309b51396075877b111e09c427285ef817a349a272c88f04e2450c2ab8697004618fc03085f5093a1c7c49f857f08361392030c26f04e2115422b85ef0e2a11444cf893f105e095c2198060911f1a5c01185f7156619ac1b786030282186243bc021096121b60118451079d20e633e80230932464c2158594905f19f41f785948f1f1a5c3c7481d8c62115c272841b0be91dee07586810ef625223f5c60d1659027604e8f8689cb18c422b84e4813b13fc06a845101391d9e2ae87668fc718345be477b8a6a100c3b3c3450c62492a3afc3450ebb480c201c4030c1a2c52201c60d111d0d16011855d0806492c42b83448dbb0e147f183b10c1a2ae2342c6bf0c810e163068ade845f18344fb40eb845e0cb436e8627146e03ac29a8fe307620e12117c6dd0c4e1a14305867d0d2e03ac29a8fe30d060eb435984f9045e4a8a38fc5c30e3d1b76342860b0dba1d9c26346dd8d0a182c51b869700461b74075875d04e209bc3af90370ece17d42e087150cd61a0c06089890afe148c31f8a7d1b8610f402c85f1094a09ac172475f8d0a182c34b87670bea1704258875e8ecf12b43afc9890d051d7629a8bdf101a1d6434b8b1f254503ae305868501d61a0a38fc66b0b821c5428f46dd8d0a182c5a186828d0b182c2a988610c151a0e3088b1a8c17480c308860d0ef516ae0008b9287bf43fc28f437f87c20f7c101831306fd15066af8533915216a226ec71f0a450e164ef860b13d10d1631980d48427161410985b0865718c422b85f880db04ac03641338d2e13c4335866f03b60dbc22281330a650c6613781da860f1694566421d98420732086c21d0ce604344e5830706560d142a0831909ba0e14501431986322a9a2a0c10d12ae0c1a26ec81d10250e163398d0e868b08744a7432b97be2014401876706560d141dd8385103a05f45014345a4322aa2195cbdf1006259c4ab881d12e10c1e4e5822113be0cac1dd86850ce60b8436c875f068a2bb2170c53b1401088659589ca821b087437e854105c2043426e8307219a08842d586dd040a0cac342868322a61da43b0834515ed1a0e0bd817d11de2bfa2d5c9730b3e16aa110c975160a081411044dd97be13744028803101a1d9c40e8759070a25c40be8ac913b22bfa086c2e10dfa043429a88608b571d74295896e844320bc3f587e2821b2f7c40288030ece16ac40e8385021a160c11045ab8b062a3c110c2210aa63082170ca4712c229642d58a7f0b5614d42c182e11842) (q (ReplayFast.packedGroup 6 0x2f4060821f07b20a7a1a7c0190c1a0d3a15ac64d0b9908be08682231a0a3c4c8e6841f049a08bc4c983bf132908be310822f12a60efc4a8422f8ce6190418988348447088c306899a84471a6c00c82b506f204341a9853504460ebc117831707870ed444143af84ae0064306898d12ca026474142b5821a0d4c30683af056a48a451943af942a14ec51042b584520ad21a9cb2b060f0064170c60d13a9088600c860d14f504360868a4484030ebc16f410d821a0b84183858706a619f45a6410d8c221a6c00c82e1060e161c1a98023021a18944398201111213ec29a8220860f0d4c18385bb05c221cc01190f707de189444483c307ed0f8e07782e2860f0064170861106a60f8c34d8623021a0e8435a88bb060e10641a943e38d36188c08683a10d6a22ec538858d168629ba1a9c61107c618841a983f10c72189c339881321a6448c4f643f18032272a1a9c3e30c220b848e6824d0c4219f400c867307ee160c45b83f110261d9415f899106a6277a1f8c69b005219cc1f843f78c221e1a1f8c9a312c220d41898c44860f19cc51b83b50c1a25d41838b0487c718443e442d385a618fa081c10318de381c23e8e12875727146fb847920f50e760cb88c4872f086412a42e185c218444ff42e1872e151c17043978c163c4c20f839686c729e42c78a7484df16ec01188890baa3c1c137803086bb19ec2e883aa864f0ea42984175943e142c50941418b76348c2058f06806310bc01841238c4a19a207cc0bf16d1026e1a5835d02e900c62dd8437105d00661938031003203e4011809b0dca1a04310863900662374320917d10c603ec20c86270626186c42283390aba050424e8123073a2b8c2d4820302b6059c2be836306ca24041d6817b07971b54412882b0f761d641f283cb0266164c56a43cb8a762c6456d90db15c10e762ae849d09c22b8c0b3901920fa3d449299084864f00643b380f8813700c4310801901f218e48be86410046186c1ce83272242129407a872b0c42213434b91cd086a10b45a2825507c608641e58d23190e124404d85b0873b006410a80f9803200c4310802301f2160c4448201073a21cc1f783c38e2a2b021cec019006218848be864101f2160c4ab91210b590bce1f885ac8403007421b839d111219ec01185d50cd6199432f84dc81f31a6c0188029003218841fb887304022bcc34084190c8218e4179825305a20f0c20f91132376435c298857d01f10f0e1fb80310c42006417982530c72189c34d8029040221cc06e80230baa19b432f857907863f8c0a08e5e85e7006401886210c72189c1fb869b0052080443980dd0bae19b432f83c31fc60eb4179836f02a205642d740f981f20f0e57986110a76190a100c0310c422fe478985bb222628641e1883f188a00c4789840b196218c48e686971a46001c33d91b300460b44228820106b211ac64986bb0b59080634b8d230146321c298834b06ba15f40d281750b4e08021fbc03116aa29121fac4a5153d0f9e01184b70af2175206ec275227217fa00cc0190062188406e80838862155c04140dd81ba480c0bcc3e7026614fc0bc43e78a8a14ec3038b3687931a8c4068759100a1e947348a1f12a627c44ec89e282f3181c59041338c0e2c5a091c621153d03e607c84f509e6287207ccbe90a11037600c80311a0a16ec1b38621109a1a5c8e6836b085a2324011861b01ba0f2407c84ff024612dc334821909623e1c09982410796321c281858102f20a6c1f383b11a5a284a1f3caaf0a7e2ac21e5cf79188904ce01880190c42213434b91cd06d6008c30d84630266321a091c12324d90d9e34b863304e217da099c01900621884426842d086a23242dd91cd1a0a09545a282191352140c31386330b0212c47c381790d022f7c7f188030f5e04cc4f883b113c505e68af857681f3006407c817905360d9a1b5c493000e348a1b3c6970062008c30d867b0b761884426843510e601c46828b108537151440c417980620064310884d0046186c34b867b0b7610d407c887300e23414334814101ba47342168179053616547f288d908c505e60a0836b000e118c0a1d25502e903e601880190792037468291cd049a18844268435119216ec34b80230c3602a412a87e1043226a469186270c66124c1e5814301aa05e40a880f90626480c10382410ce61adc3ac875107ce0b0c2cf8099231a25e2120c24113e905e634b836702f226bc42743cb8ce61a3c1d68fe30d3a1bb21e4c621109a10d446491cd0046186c3e7841900da09541e5814304321a3a06ec01900623414310884d086a16ec34b85df0046186c232867b067214d424b84911a4609bc25b807102820374643829b89e2107c5ef88051b1e2c4206ec29b01ba101a1e1c6211d0a20242eb43ab8a2219c200cc0190c220eaa1dec1fd14790ebe3e682e28107222401185d50cd616fc04143ab8c0e2c1c2c78afa873b008c2ee85d706ff10dc2bc4369895231120b9c175149e05ca1b1c36b06c60da21b6c3011ff90d8e10c929e80331a6c01880290c423c4c8e6805f0b761a5c011801911123c1c26d826f105e00dc1f787151fca2ad200cc05f0b761a5c33d8023236210ec5fc856314ce102c691800708c6321c3d98019069605d218fc0c101a208aa112c6b5075d088e05488ad093d03ae2538e1a80c3011c27640318062) (ReplayFast.packedGroup 6 0x196c3bb409d81d20272096c0e1068d04a62e189a8818b021c062411186b60442027d1bf003a3f9435e86bb0d6a1acc026804f235504360f687c281cf039c496410783ce0a5a059c0ef227902760f3820a810749fc2e3407da2da153a036c6231175009604e806d0c460434041802500da1a940c7406f8862471a012c09d083201b4311810d19fe19f400c869b06f200941d48587043e18cc03e834f07a23424037407d80da027431182ff004901be31b806e804b027420c869b00320de40368623021a33fc099834f07a241a4012807d0c6218cc03782d1246e44cc75291d5016501be31187ed208e041c037407da0d2106431f829f063a48dc92d8ea5201e0a1c6f784bf0976124c8d29092804b006404e841902660f440368623021a33fc1a7869b06f23fb40948019013a106409983d100da188c0868cff069e1a6c1bc807d0fda0b5c7529069004a18cc3188273006a12c4059c4bb20cd01f601286310032027420c813307a201b4311810d19fe0d3c34d83791fda41a4059832322664754833807d231e04b2059c28b208d009600c809d083204cc1e8806d0c46043467f834f0d360de47f68019013a106409983d10d360de40368623021a33fc1a7863f064600940598128826701b404e8623021a33fc00c8023033604cc92d832b03060ccc03e825a826702740cd832307421ad4036867d0c460434011821f0c6218dc2288133231e0b9415280230aae04fc28d82070e2904fe2ab83ef0a4210ac19a839d006d04ce086806d00fb10cc2ab807d093d04a6140900e80df0a14807406d80da027408680190d36008c20c837900de04a433d86e510e600740198277128212d409980d301a20f5c28080a304ca066c0ba9237027e05c20bac01901a603441eb91c702f204fc835900f1fda125c13f8dee82e341a4833812d89763a92094c06f0d36006404e841906f201b4086823b03360c4c18e813301a20f5c34088870032077409686a3101a1d6409483b505c104a60949068826701bc0ba41298b420f92037c09d083201b4086802300de1b9446491cd03360c74099845080df01b4011821f0c6218cc03785350426100a037c09d043e189c20c806f043e18c4011809d03361144319841900da0ea40c68129246e0b148889191107904a604e84190d3601b4311819b00021fec00c810d043e18c401184510b2e47540c6862706f204a41d68fe282530ea400c80230dce0e6413d82c908aa0cd492e8491092a04a2083cd2904e608e416f40b38c7e008c04e8451063a177c20c82b1003234a41398243006a08b408384b1069e0f44834906720de40c426880b2826748dc107406f869e3f8a036c09d00da02f4060886c80db006403680d101a60274311810d08320f5c34d802504f20de4037853502f20f3c31c83130c4e138c27085a90b5e12742be8203029e04cc340813f07963e3c832906710fe3d2a099c10d00da027431184190032009401181710dca01bc0bc863901a214d42d782030b5215f452e8627079e0c4c00e80330d02034c1eb84d302f607641e583b5026507664f786730a762c64570911d15b504ce00c81330a76181c5414133803204cc2c98a7680df043404e802302e21b9400e918f003201b431184190d360de4037863909c2157492e406f80320274086806d0336008c0b886e5003a463c012806f003202740868419063e034c13c80d107ae11941d081d880df006404e810d08321a6c18f837900461b94019801d01a609e406883d708ca01bc162854f03b31a6c00c8379027e3f8c7e08ea5201e41a4074808500d20bec59d406f80461b94019801d10e6471c4a185c709a601bc2d990e683370f3c04e417180320274311810d00da009420c823b033614d41e786390626138c24c841f02e20efc1e1822083370274086806d0032009420c823b013a188c31c8627168e0c1a012c0d30c4618c4195863f14fa09cc0ec8024832f066c030418388a20b14083406d80da05d604e8623153d04fe00c8607046101b6086834504464734789810d013a008c3728033003a463c34d801900da0de4340862303060e846aa822f05c60a8c31f80d50c4e04fc0cb8ce5075a0bb4873811b1fc61b5414d8825104e1e9440381750eb6283a117c3a108a2065c3c841839e26107c1178313030508be49386230386298417141838ce608bc120818321d508be3408bdf079220343ac8363163a27ba036c0230dca00cc00e88730c460e941908f3f231e0b8c4d88fe900da0f140cb86ae844702743118a9f0ebe043210fc8470139075632d827a82e305c40ea41259db642e412e8f6c813b027411181250c42087c31c864111162cca092c223021a221c111822f021a1b3c092422f84460434443875c8447043404e821f044631143108639042a2cca10fc21f013a04349018535045e063a11dc60d047508be031843106be16fc3c291c6843f480c04e817883bb183434d82da825b1834096409d821a08bc443810d013a480c1178d0503ba3e1c00c83d10d36095c1a783791fda48741a7853f0ce61adc3ac859f07c20e120eec10d013a08bc7c380190046087c1d38587215204ac10d8abd03b9081e22a8498813b08bc0868887013a08bc7c392030032090410383170306220a04ec019021a1d743108023045e3e1c10f88c900da027409d429f8c7e496c2fc421f817e))))) (q (q (q (ReplayFast.packedGroup 6 0x43cc15f84a7223a1b6c0d78745098902b61298a4f047500ae01580ad147e21842d48009005602b4506828b0afa189c518860f03ea0afa056c00910c210e42d486c50b5e12cc8be8641223e43d434a83f302a2059c170821f1402215c1eb91170159063e37e80ad957e02b2015c5a90d8a30a400485a90d8a473432091c70ade1f2c3c18a0c8013097c2d785a90b0a080447d822710ae08a400486c90d8a00ac222864110ba12740c7845102ce18c4459908f1fea0a0480c402b8b521b142d78227045200aa12fc5a90afa080427485af044e08a40cd86c504be00ae01585af0b52161410088fb10ae002436486c5031e0b9c22884e30c621274459816720fe404c1408ff084bf11942cd84450a5215343d891810806245424e8167137508062d788570b52161400486c90d8a080424c42418a520902100c22709c6097c0c7845101aa0c2c100425f844e08a4015c85d0c8100262d4857d04e613a442b82730a66357c2d4858524660c1443085af0b3600ac358816719aa002424e402b90ae16bc11482730a66357c2d485850afa1b2435d86c510c2462c2cd9233060a0c4c3139121007e002424e800702ce056c0a79243004a21b4318802b06ca0d1c1d683e10682251433f8e4713f900ae02f83d70d320ff412d842d00fa45545348cf112b90026158846509c6124c0c380d510da00ac6c6826100123b247678ed11b0a132c12f4261853a09847908fa70e4e388a130c4bb218a387c13088de853b00ec0218d9484e714cc2d4858524660c142d78499093e138c0b3822910ae4484436872c84c3133c26a90c284bf00f446f424188d224bc3c586e30a99061617e8184842719d41e2420f8482083c23c84711b79083e7e6848b1b75077625d8eae814b095c65f802fa0e2268200ac021006600bc01a86b50d66005412180a504c20df4034820f014610247bc83d1229a07747bd8b7101160ecc1ed8de104be44fc158919706220bb44d591a323a6135418d420f8d6600840198035221a46ec10740a58042090c19d84850042090c35a803504c20df40528213090102960108243006a1214130837d0d66199432e86b504e6487c14e8f79014a092c1c0910d09ae1bf42fd85e50642484c14c89b284e712140108243050a0eca130c6b90caa498413942138cca197413082850bf6084c1d944858042090c11a4481948e09a455542438d6a0204060914b048511f689f830f8b761a4c783887901a60c3c882914488eb0cb405d40318d2e19ec35a8031065a26fa231c675140d11662ac84b288af2b441d88aac889f280c2c98a008887205c4f6425184a6094401b4103820601e2120c2411b7d0dbe32f866d06de162a219c6210c72243c2708cc71d0908fe338823f022a17c2217c13d12b910765ce83a5040105d60ba89f68797017c02c882085573e1c155429f97c618e20cac195053e196c1cd417d8742295c1d2837914b60ea4364841d095a11848a083cb08be03040688a89004245540be918f0e423e6220eca85151a29cc2258609074a0de483f441587a2028a1c7c38f193d100e8cd91810a5e136443e850687fb47b411f42bd862e0af21fbc48b08e237f2154c2a903422e1a1f8cd79035a11cc42443ef89b2404a1f2c01919ed0f8e0488d8b128d0f865eb925705c50d1e32f8346835b06b47bb81ad19f63b921eccced253e0e5209cc1391ecd08061f18200879731dc22f84150ae50f2633b89fe86ff15ac8a085d4824f0dfc09343c58cee28521e1c24f13210f06612864d0f350efe48c84b487771fbc1ce43338cea0cca152c4f30d1a1942013c2a5004d08460678210875f461c15f43ab8cba442a1d3c035221d0e76214850c870b181429c4237846e44d2137ccff04dd098e900826286e703a459d41978186065a197c32f0c910dbe1b6836e86c700644da435fa44a1e821adc3a7053d07661d481d886a718841fa8c44869f034c3b141278cd6049c87743478cd619943dc4345a4aa176a07cc0f9055d0af615e875523390c2631180bf063a0c24100434384fa0d0a132c24f04c90cce21491e28657112c42a428b85160dca183ce631dc200220a5c77902950c0e7958d9485f719d48f142a9819e0aa417d42ff872a0f5c17dc39503fa4422170ccc10c710b6e0699172853f1acc6b741358a920eec5248a92823b047423a829f216211bc856411d823a04d4857847121550a7e23d846921790a6e70190a108e6426214bd26305bd0a2e2128423164d09ee2ba84ed0d8a473a13cc6b30605099633a85ca84bb1f2c3c142438d662b5a09ec13d1af109067eb84731f9d08e67018da31b2a36146df823916b508ee3c187f5043f08ec10f848d0902121c705423b843e08ec241847b1c4508ee70784892161087e10f823b08fa11fc712423b9c421214863413d827a09fc09242399b460cf46ee42218442374a117c22f0bc61794840422fa026178480e4223897e3aba110d01308e6405a10fd0b3215e122c7064213895a3de2081c03d00760022070c0e10419032e08180ca841f10741e08467080d082e1d5820a840f230c1038e651bed082e6fd908b08e641fa103ce7508ce37c20eec0d323b1076635985810a61066e01289b4831f024404682e4831b16e431485e882f3221c014412f8dca00a2093c12f024e15e20bac24f131d05c622f84150a3904fe35a87928267) (ReplayFast.packedGroup 6 0x40642ce803b01c23ecc0a38f39020203b4073c46501cd040629581f123361f045a985991efe15942c840e781ca133c2ce8cda81c3405c05e8041202200ec0708f39040611940bb84932026100c47b40e1a02e02f480c859d007611940a48dd300071e840f380e90f3a1e7c00186f30dbe265c81480e11d1a0c547ef92332019010605e9019202e042c7d981011e7205246e980e70081040607481111efe040407387e6822302740e082608217405c26780bd203216740a38f390a56042c0f88f7f0b2215942cc815b0f8a374c37991b6821702f480c9017028e3ce45a991010dea46dc076c15b1ba502f680b803b02be058c0a68fb31ba63ce405e9013092240448db86f50dbe03a42d0874901cf06a404e40bd82be3ecc0a68f3902c603b46e9405d9ba61bcc02e40b981d2168420187390e91027601c80b880bb265c746884f102a21c201dc09d0076057c7d9403b807600e402e881f2022098480b403b80760174808901704c2080c01c8ccb039e07040e8845d0fe100ee04e803b0ac5027680c803b14ce1a6c80c805d202200e404e8fb30b3e0904259901308be1184293802101a21a54040880e813b056c0a38dd31e72120c2958a0080bb00e402e80bd2026039c80c85290139039e0b18dd3029a3ce405e80e7202503b680b852f0259039e80d852f08f2280204eca0108ee027205ec03b00ba1fd201dd017017a406401d80e7140a405c05e859d2031039e01c847b091240446e9805d0101038e29489970dea1b8c2ce854a807704ac23280bd2032405c28280390076404c24c849d099a2da40ad81491d1a3ecc79c80df0b463a543b78796807704ac05e803b093e30243e3910d097900ee09580bd202e00e45b484931d1a374c01d8525203102f628c9011202e00e409580b9903e098204ec0811ba501d60ad8fb280cf11ac31f403f82a63ce201cc0b91d1a03b46e980f1201a019c7d99017047600fc802803905962a4201fc065011200fa01cc0b91d1a03b46e9806501e240340338fb303ce405c2d084cf007219b4331866f01ae02fc6648247054e098c1c68f7f201e021c1ee8eac80cf02f405f80c1082e3a340339017097e12ec80887292029019e80b809d00ce3dfc03a8e8d035e3be4071805d0431038e01c809d00ce3dfc03a8e8d035e3be408588ef0fa901d601c806711de3dfc04e81a901de3ecc0d58ef9021625a2033c09d0352405c2678039017a0454383819f201e0e4c0f9900500ce3a3407680f101de374c8068fb301c616841ee86df01c1019e01c809d03521c1c8078115017a067c1c9900503e6405c26780d700ea403407a8dd300ca019c4914075807202740d48707201e07cc80b80d7062601d46e980f31f6616840738a6280eb405c01c866d0cc619bc6648ccb00ea12ec5489015097e08fc808409d813a3a3405cc4530171039e80b823b06bd027680b84cf007208ec06b80ed01e203bc6e9900d1f6601942d082bd0222403c1fd83dd05de027439c80e703ca2b8c47842bda02e03bc7d985a101da035c79c87490e7a1bcc15e42cd8976103480a42bd9ba608ec4cb8e8d01e2213a141c705031509ce29681491e71086625f901081cf0eb41ee80e707f6238a100c4bf202d00e601c80bd017e030480b85a11f66105c7468201017302e480a4201a02e16847d980bd017e030420b810789763a3201cd01700723a3414e80b9a02e030425f8cc7202101fe0a38f3880cf08ec3798996807300e48098067202a022c0778fb301e240340359017047601fc01f900480ff03c407680bf15220b2c5c74067a02e133c11d80d709de03bc7d980ed1ba6405c11d80d70f3a46e400180f1201a03b46e9901701820bc4175901d200a12c478b803507fe0b347f486e10bbe172201cc06700724054209807f1d1a03c405c407f80ce00e480a841300fe374c07a80b9a01a0bc449e901c80ff405c267823b01ae260c11d89968073405c267823b00fe1e743798039201a03c407a82191d1900e680b84b920220a0c01c8dd280ff08ec80b84bb1d1a03c445f900c80cf405c26780671d1a03b407880ef201a01fc6e98fb3202e08ec06b800380ca1e743cc86f3020e000c03c407f847622fc80b4067a02e133c06b80c1010a01fc79c806703e21c3c38484bf0976404480a910d0aca16642958b6d203101fe06080bf017201fc7d980f31532080203fc085202e09cc083807f053b12ec80a407f80ca374c03f84ac84e708ec80b80d70dde12fc25d9011202a12b42498e5b1ba508ee80b80c108ca08ec80c847b08de40443fb9012847708ec060827316da4042140c1b112be2cba139d01708fe374c0768261897e3a3212fc4b9202908ee80b82212026119c80880ed04763a3212ec1571e7108ee80b80c10976331c80a42018402403210cc9971ba508061418dd2831f08648f541518d6a454489d40ad85460b8a01fc2eb06e500ae1d882bc8013066c00485af005602b452781510b521b142d7803f0c820fcc87a41518966097410f403f896616a436486c50b5e45f42a08641223e43d40a886630d2a0b84500803f10ae0bfc1eb818e815b02b4015824d0b5215f44308a311436080427a83bb057d02b601580090b5215f42c288610b5e080c51f895d1462286c50684f50846080439880ad134108064308a1b0012283421185a90afa28c427a858512ba)) (q (ReplayFast.packedGroup 6 0x2604225897680ff213440587ab00be1fd203cc4a7216d01ce1d883e480bb1a4c8e6805d08f9019e2288c4480cb0ed4723405da23e18848e68f130b7610d424883970bf5010e1278994808307ac491403f8b2a1c0201ecb49078e068201cca4314d23e3c8364005817e0c1491c400380863ecc01f901100ca00e480b8003202a12ec74688fb1996102c02c80411ba611940028ef9007a039403c86f10e2606a447a8f7f01fe0484282805c8073405c0019015052a001477c80411ba600f4032840b220a405c26480390392406201cc065081644145ff914100863ecc0a98041202e13242ef8f3900ce00e442740678082374c072901d0006405404590050c960bdc2ad891c807340740218fb3007202f406880d307da26bc13582c705920f8487c82da80830194088804080cb01940218fb3009a053c110406580863ecc80b804d00ca03940854065800640540329013122a1e3437b80431f6601340028ef9154a042a032d01300ce010c7d9815300990176059844080ab0e447bd404d9e72405c001901500863ecc25d84b91d1a404402c88fb11ea06a47bf81e9000a3be407e8003202a013438c918908d901360028ef901fa141c8094043800a3be401c81e7202e041c07485a11d1a00fc8088b690352082439e91a70086404c026809c8087405c0838e8d007e404401c8b6900b247441d4804300064054665840b00aa10f42c38530809b405c809804d044211bc032404d8006405420286f32372405c07480051df20b5403f8aa51ba5010e80b8003202a0a5402e901308ca041c74690170b42079c0028ef90072124c6e980430099017623281071d1a405c0f38003202a00e4202803f2022017480c852905aa1e2c36f80430ff9017623281071d1a405c2d080e903ce00e424b805d0e7a010c10440678a524062032c1572031013601e87b523c23312021c1a916d10106808803f8082000e0028ef9007e3ecc00181011d19000e01f8fb3202e03a4021901103ce1684026820903521f1c6e9847f000501360219011009a1cf437991b71ba601940fb901280cb010c808873d0de646dc6e991b900fe204201fc043202201340498039202e01cc6e9806501ca46dc37780b7017200fc80984df0826406c0a98f3900ce03540c381df03f23dfc675900f099e1edc1db818880cf024c026901700e600fc80984df18ee054c79c80432022374c8db86f3019e405c6e980e500ca00e4033900f03de249c267848f12464012033c31100cd00fe026803f009a02e4021901100e6374c6c991b68173001477c80fd007d01ce0b4804c808701340028ef900e63a340739013202e010c06f81b11f6605a46e9822102061bbc0a984031e7101ce206804d00b201cc05c8557088102e601c8abd10e6033402c8039231e31544bf407380b200e48c78abd081a332c21d81a711c9013600280e11d1a03b402680b900e6404424980e280e704540d480b90826137c0398f7f03da001477c80ff20321f5c38880b7030902e60708e8d01da013401c918f2032404c29483ef000a3be40398f7f01fe06a405c9011202e16740868565203613a411785f91bd22cda085c14f1ba501ce80b80e11d1a40642ce810b022a06f47d981e701d208243a0870500e61e8208ac0e11d1a1f1c076410b81c23a3407681a90f8d038607081071f650386076810b01c2044601c889682174064809901708de404c80c901701be053c79c859d099a100c66d4107800a3be4080c1b1008503b680c80051df2374c01e8525202d038e206873f221901ce23782332025010e80b8219202e0a74039840b01c6406480b80051df2010c2ce84cf11be374c886805309261cfa039c0e32032405c06f80051df2010c80980731f66405c80984cd203211bc2ce88df09de374c3cc8403029e3ce2039c0df0b46062c039879e81c7405c10c80e30072125c25140e3a02e374c25f901101c6265c37786f709761c1480a80e720261e84201803f1f65039e24884ac81c7405c1108233053903861009010817b1b4c80740b9925e47ec3eb409d9e7203f4283407f8a5214bc12e901880eb3114254916a80ab12ec21d80591d19010612f9016800b01540029011013a405a002d0170082404c03a901900aa00e4266846f000a1e743cc86f3103e3a344cb8dd30292056c79c8fb30a5a078c00940058082001403f80750172127457340b98082404c03a901902b6062c7d9407f80aa00e4206901516d2041a002c505202600146e98075203211bc03f80e31d1900168098075203211bc00282731402056c5714041a02e01fc74684bb008101fe01c8055103d01d603f901700ea404428c80752022015401c8b6915ce0b34746407f8aba001203ac09d00ab332c664800500ea3a3401c805505d101d6002807510cd01ce36f807280eb01d41009011035200140dd8f7f00fe374c2cd9017203607a406c848b132e12ec37786f7202a02dc3828fe10aca1ca426484ee80eb01d40028163040616ba020d1a5202900ee39c83150419004e8c0919b089a004c09b4005817a406480b803b01c206a40028f390292374c05c80411f6502e6002807e808311941af890a800b03840d49017099e02f480c859d007611940f8852b0082374c073919b020204dc7d980050c29010607081a9202e0104808803b08ca124c80980b900e9038680b84cf017a) (q (ReplayFast.packedGroup 6 0x6145eb80a300aa021c0428e6d0da639820c2c17d027a45420bec6b5186a20c4045808500aa031409e81bf1cf6021c045808501123b142d089210ada24da083c8e90762231a02ac055020e188c043808b011220c47c582c90c81041e1d4862310520154628889902fa041c2c689090cee204a0bec08701160224478892113ce284c5bc8c14820f021c04487650b1a23ac60a88ca80ab071c02a8c34814745448b290d880ab022c04280890d6a1acc62880551782041c5e9405598a22ecc35986b523fa05e402a82af0146034c8ea417998a245640449215184d05460a888a102ef157c4704107a2ca041a0afcfe518a1056e4908593122d05460a8805c82a7163c42041518b1e22020a7c58f118d05362c7891a828f163c42c413d8b021acc61a4137970a20ca096c6b5082903e636282970d8a03e4410412b8c460c8420e4027804e3e1a092c5b50c0a0992090cd291c2a0b7a08ac45f228230b2021c043144104463c19141043d013e1be804f048504361d2927482173d046fb41078d660542081c3310a1d0026004924a8203170c18c40ff83fa0e3a076c69704dd00561e886b3002a2292073ca07002220b2070c75321bd037e46e8f74817f16e415240b5817602b6162864081431894320405d8066106402e40798a2e10e2019c0ad006628d4259853500f228140508a13252647ca050c03308b228d203cc033146a1a7c056403380f200cc00c8a390c1210fc502403380f202843038a3900ba22343048605140a28cc3729129027600cc330819d04f502864e989f513ce033489188270ec2028203cc079015b066c51c40a9875a11d203cd1310152281450f844b13a6017431185df05c201e2054c9f5087e274c02682be80bb066c51c80b5146a02b4054867500ba28ca056c19b243628e2054c0b5146a066c51c84b30152156450940a98152279c12289d3057e02d451a89990532066c51c8a1f09e61a4402e8a330b6e1e043b48382815302d451a80a914663c4c20f819b147218842dd80e3111a473435a84b30a6a1a4c33c8b45047a44fc260835d09e2309450940a99f0e02d451a899912aa02642e2819b14721a4c1278257015a10943078e8901523fea05ac5df057e266405a8a050c12037c31080bf13ce0a640708889053e287c225903d04920ab2070c2bf0b72284c33b8629172d02fe3108a050c123e1c05f40df816a281430482bf146648748c340b5857e02d4519921d0c0a461a05ac19b1472287c34682bf0b72266411b8a130cee479427986d90e4a1fe44128293065218a42508b9702760a644f38c7b016a1b245de40bf940a26644aa80990bbe287c1bf844b1d82470c05480ca816b066c8948a38815b44a4502409d87420c7405640938d2a44d203cd17b10a9017e259805b8c423c4c3d5849108160c3c4054059870a1c342fe405789f22fe2008c0110afa024a026c629031a1c8c891403d8a5e0a02008c0bf121a004432e86210cbe02fc2a980df0baa46c4071804d007a157c1bc866317f2321c879809d14850136008865f00ad0076310865f23dd004606f8621017e154c00e85d501c646c401e80bf01be188400e85d50bae016400891990282154c071843b081620fc5fc855f01c205e40268235080e3f943c4837d004a17945a5404d8cf619c41a48378802302fc2a980df0c4200742ea911300b2038c21d85d7236220fc051855f00522fe433d8671081603840ac8165009a09541bc82b106720cb41a581a50c82493c02d80250272113c11c84731226004202dca0d07e2294a02cc01d00af02fc2af80df005218842ea855301c610ec205883f01c21904105924f24860094506403d8aa61884955887a803b02fc332867b0cda154c06f801d137e16ec2b5841b033602fc2af8a4301be283405f85530abe0afc5188a1b144e129c211844b214d007602f804d01c202fc2af866d0b7e007401e86210bba094c02d85bb01ba015c0bc80590836441c05a80df0ad601e404986c9061a032c54f815909922cc41fc80e7033625da073c307035a35e40928cf5236e039417c9156812701342d640798c42106c32083e90979017e01e86210bba094c2dd83f50c8101668a781a502de0aa41c5839f254100f605f855f01be00a405f855f0b76017c0cd80590b7a037c2a98ae7003a16fc33680e1009a188403c892b220e039c01e81a480f302fc2af85bb00be066c52180590b7a037c2a98ae70ad6106c2df80e1009a1884049816f229e037409e80788127017c0cd80590b7a037c05f855315ce00742dd862117f2157c070804d0cf605642d6864106f219941b68a430ad6106c1b78079027a07f48924079931626144bb80930c1201e2073c0dd085d038e6c085d681c3037c02686210cf603842eb91c70cca19b432f80531c9226fa070c36901bf013457140cd8c520afa015c2990055013602686210cf602fc2d3864122fa037c89082d1169a1b2c92380cc81bf188405f86410b4e19ec1f682f3019b10cc05140bf8c42002431c404d8c4201342af8c28809b188431c8229042e089c05f80090aba05a40b58153239a3304310867b033623fc52180cd169a44e4520833b009a0d9461f826902f9033642e88ff239a44e4548409d813a28c205fc5a7001102f629a911f14cd02e60178ca2816f3f6c21c40b385360fdc84a84791c01027607582be8127) (ReplayFast.packedGroup 6 0x19b402a80bb054633941d084c30b7616f432f866b0d6a21cc00886250cf614040c882530dca049c2ee8017005202dc02981bf051a0172079c011046e162202ac41901e60b6c06083a10cda130c2de866b10621894898805501fe13b40ce839104a20b945b485dc80ab0e8433684c30cd600a402a86e481ff004409d40fb83361b32079c5bb0c4a2a7a077c68700ba25744fe89eb019a26b2072c773045605ba06cc67b0b122d32039c0110832189c06c805d0b1a27cc03989e481b3004436640b18336290a019c9f9002202c485a80328163004418980b109520044504862106fe082c3c1816b041e168402e40b180661d3c4ac407b8c42033c059801100f61bf44008b1a80f718840678609046a039430480e90ba248dc31080cf016601ec8bd81a90b0e0604105878306a62a540f9815902d605941588b31041e0c0c01e82f904d204e42d080b0807b377474b90271e7a40b406c803c81d3188406780b300f61754332866d01ca1b241ca80cb0df902ce03d801101d216040598b1a81d3092c072c621064e0fd2070ceb91d1e0a1c6be408587421ad40429274817f0cac56780bf1589035e3b984a30bb1033e254856f0bb902c607480b0813f19ec1a2400b8016027a058c00b0fb901ae0058cd88083002c666403f80161ab200cc5bb1d0a1a5c2bd8697007e00648e6836b0676008c02085bb085a10d426d8c870ba604041f3867b00e201ac2ae86cc808300fc01186970cf616ec00c84910c5647341b5833b085a10d426d8c8700d60a3c001843121e6094412684650b8a177c19c86130fca1d0c4d0828501c100fe2dd916b0b7602c40ed800720fe040401f8041093502c601f91a5210e422c68e86970b7619ec2f989450162033c09140b19e26177c2498dfb08ca00fc2f98003067209fc7fb85bb06ce2e3c4279035102a1d4c75787430dde265a01fc19b0b761a5c2fb8cb1025209c48458455234a02c42488493007d02c684384b920f100fe2dd85f71a3a19ec315849f086a0f8c01f84b700d7044c0a14041800e37ec2e9908b0082421c270917880830394266806b08ca177c72e878b23724404058832d065e04cc1ac808f206a41b40208f9a8163347464380b1096e033e04681dc81630ce407d8113022e3d4c3548f9a815f08947c3408b9b6e048203dc46119820b8406980c116a100ee21286fe804f21cc31081c31fd20c7431d4013804e1402007c00f0e1612b4921400fa0fe022c84584cd01e63f1407a904d01ae1c2c03d80b1211e168c23780af02923d4c296800f03c6004c01d40af9f8a3abc78580af16b20a0c38140b18116422c0798fc501ae1c2c757815702c63d4c01e8f0a815f413475782b105720ee49398ff6807b078c2d0803c8117422c25190790e16088a044c68b2015021e4ae80991341021600885888017066c057800b10a202c40438085011206d439a877f24990226058820500ba022412780111121022618b808501120aec0e9877d019e0d34435400b81de022c005815a8117002c043808b011203fc008856d0016022c04490e3124903fe4948593123503be0058884819f44c445040a38cea1ada005c2bf014605440058087011221bc60a887480171dac3b687250e6a2e2c005815110ea04dc44880c580220172058c00b1065028e05783a11142002c0af80a324ea15f40a6893681470e8405188a10016057c93a857d00b9028e0058153011602245c287330e6e1c9405140af82a221d2005c00b1141003662a812e80170544630800b1f0e003202ac1910205003643a8055001a21bc1ba8087011602247cb903322c60ec48334055801a021c0458085025a0f4402a80af114e0ed47ce8eb51a4a07140e3808b011230fc46a8fef11b502be006805507a2022c1d88d25010e022460a87570d6d0156478858f11d10036005800d028e217a006c00d029e279a006c055001a2254043808501120e1c3b581d30e4a02bc49b8b8b05822e8449840af80aa163c0438089070e1dac39287571236022c04480a38c3e191435b4055820e163c3698054801b003402a80870112163c34388c715b223a2006c0a3015e177c63b80b1037a05e400640b1810a022456985e71d161b4c91e8e9a814702bc0058679010a480430b82a122c60aac05180cf032615c43de86950d26051463b8895016203143698e8f0bce3aca062cebb1d86395429781348163002c051858124020b3c0e287f0815f002c05782ab055a034c78840af815e0224043800b010a02c447889e710be30543b581d31eea487416040b1810e02244b68f8d18a219e42d08f6f0e96072a057c00b09c2189c4b6808701123e3402a85a11ede03bc43b91d080ab021c045808911e2279c49b8c151a661872006c679038a071c3a586ca8017061402a80ff018a021404580891d3e05f40058eb5250a18b2005c08b01fe021402a800b0da63b2a005c055010a022c07f817d018a0ef475a813d03f6393c083852f0a563af4763800b0ac23302005c0850116003400580af0162177c2f98e93067a292c1364185827a05f402a80ff018a022c04280891d3e034c0688ca081ff05f409e8055030a03fc4b6808501120ef474d8089010a25b40fd8e4b221a2b4c297810681ff01544b6808501122f040be813d0cf2061c1e880ff0d2a0efa0c3c08500aa022475086d31d3506160be813d0c8e)))) (q (q (ReplayFast.packedGroup 6 0xe2200ac00f000e0afc00e8629002e00543438a0708c624ec3768291075a04aa00ec2bf001e001c50380230c0a1f7c00e818d1395008e00780071606281a00ec687002e003c0038a0708c616d406682bf172e008c3768291015100560668017003a003c0038a070c0a1a1c007800708c600541d48829057e280c01380290046086c7404029801e001c50380150cf21fec09f803b03e9009e1ba800e8047110c376401d93960afc00e800f13da01340038605140d007600a85df002e0ea4045800f0cf20d6c15f89cb140609a402780c9079203aa00bc00f000e005a00ac00f000e00545048623002f26440928a06802b003c2598679000e281c31180170a6a02bc00a89ed1322253c00cc0a301321d4441b40178d8e003c35c86c524ea00544f68991057e005c503824f0056277a00bc6c50d8e003c35c8fda802b005c00c8a090d8e1b1435c800f0c0a005200cccb9001d005e0078007140e1b1435c810d0786095c1bb8ff6802b3f6c503400f83362832006c60506a9001e006895b000e47d41bb801d0af50036898862100be31141fa80078016003c32f857b001a189462280cf000e21cc2dd80dd223e020c062400d801e197c8944007801e16ec2de85d1000e037c88a4007801e001c62285d1004e18947ba85bb08320844520913101d1001e00786650cbe001c62282d1187e447c00885590b11001e00786650c4a16ec33584190cf617140ec8015187e002c32080170ba2001c7ba80310c4e023c0bd8ae5001a0664228834f09c60dbc88a80cf01960224073401790e618942ee83cb01f10056007866b0d9215cc00785bb0c4a3dd48be84e10c69003e31285d714be44c400a8011002e003c00584190c4a35fc0628873004644a421683d10cc21a4c06e8f7511ba2a7c13d831f15ca00a424b8018805344a424e86a700060bd414381e08047015c41f911300fe3dd42768211033d005600b800f002216243128419001e44c4011800b002a1fc2011d12901e60eaa00bc625002e0eac44e40179afe08dc03a86252266004428b851b09660454411400f801635fc8988419018a0f4400b84b321ea003c2168f7511ba12740b380199a5a163c09a400f8966003a00bd1310ac2016c007c07508320f4431285d7004e190418e807b046202ca006c5bd10e61894128803707961772003c00b0022279c0cd8007083218944a689dd001a19dc4f0823713c6277c29e84eb23ae1d3a006c01113ce16941da9131138d001e00584190022001c0778a42800f003400588730c4a19ec2dd8f1306c61a5c07180070bee0504318917900e6003c337861b011e13b2003c4190c4a21cc005800d000e0d2c2dd80e30d2e0d8c008867b0d9a003e4518070800f16ec071869706ce0d8c8e68f13002219ec00c81410052001c00786cd002e41b41ac83d5018601c200bc4570da64244543820a801f0cec00c86970b7619ec01180ed0ac6027c04d80710d9900364398625001a063c32a863e801b005c129841900160de40cd88730022189433d83d114d241b43668023001a011c0078f130066094401c88c9086613b40cc8066807316ec20c83790072035c1ab403986f241b40018323050a411a019c88922ba10b409884ed0ac62b940b9400f87a229a468480390d320cdc007403184f6457427640178832002c1bc819b10e647348a382770b7a003e0018a4307a229a401c906d11ba178c837400b874210640088625002e175c6bf80550062002c0a086630d261a5c007840b220a2ffc069863f058a0bfa007c3790006066c1d084c30bf218c40c1800f109e0a14527904b20923eec2388b0a801f003c427400b802e01540188d7f083e18942eb80e310620e84439841900221714158837f00c2066c031916d00a6222403780ad00ea19041ca8399063a48dc194866318fe15ec88f80bd02ca05ac025803300f602140cb84510992002c77e803d1f6d002e134826701ce2cfc032804101c23c3c7e580db0015019679a8f5f1dae23f422581b112c501060208d951b0a2d6c6df4041967e01dc020800b234e3bdc1d1865880670044019404b802220c402580338066314c3ff404ba46e0c4c2e286091402039c13480bf00ca3ed477d8dd700963a42032c68d0bc20192037c3790ac6299c3f48a4280c7106403082db25363dd2030c055002e35fc31285d70d6a004433d832d00c2018c444840f0822361c1b083510052158c098817280c70f34196845b0c4a038c2eb83a10d6a1064008867b04a2018c1cd8191022e043c08486ab01ca0c8c39582d305c5018e31280ad0bad01861968625002e02d42eb4031874221cc0188277065a0f62018c62501c635fc1d08873006232a4694839500fa102c0ea40318c4a038c6bf887308b600c202ac0171afe10b431280e30bae0e8420c805511f21b9419a8191015a442202ac0171afe018c31280e3106221cc20c801100aa01845fb8b69013a0f5c0cb80d880c3005c31280e3106221cc22d86e501fe067403040559afe10b4029c62501c6175c1d0807d058a028200bc6250cda015405d80ad00aa02dc3368017033633941d084c30dca0674008806f010a1b3200bc66d0b760154062865f0b7a1ad433d866b01760a8c00b819b00a615ec88f816d0c4a02b4041c16b0519014e22f80110c4a020c12985dd00a610dc2b18783067d020e04186cc816f) (ReplayFast.packedGroup 6 0x13600091f50002001c000804d02ee0174027858f141d013e000804f02ee01748d6800111c214d403e83c0809f013401d8154809b256c000403d80fe000201cc45f0059006629b8a22802f000487a801702ce006200bc001002e447c34986c50c72127427186fa802f000488f86930d8a0b8400b86c50dd201da018c4b300010066000825900be160c470803105b6006457c805c8033000412c8019006734b402e40198002001c25988e10032164c4f883b51501006630280188063000425986c5153d009687a80008047058402c40178002447c34980588017001c000c03d00da0004005804f002e0f4c01180171136002a011c0730cea1adc39b800b002e008c02a805d00e206e408d855700dd008e031800b12ae00ca00bc07300fa00e400b401d80720bea00dc04f0099002e019805b21e6002a00cc5931445003e00c8083001e37da00cc0231bf5005e039881b057d00462c6921c8017000402b86d10f4e1b5c38d88130eca004400b8073001616140188061057e019c91082b7070e128400d4017802201cc00c8063002e0074012401980320ec4030803180e600c425785351bd100fe0848ed2803705ec00d4017842a005a01bc03f0df1005e4ab888b02ee166c008841900e6007402b825700fa019421c80171ff2173c3ec87db0e8a1d4402a805b00e2047c22382c31d0e0b0404488df0e160a4401b40658a6a00440bb841912ae007403980170b9e016c4608064809b017c026407f800e01fc03e8a230b1e2d3a037c04f00be147a011c0872115002e00c8063000201bc038800b0b06226c43085ad014e019400880730046022c1f58eb10b26370c288804b126a20c4026408b9d4e1fcc00e8e82801701c402b805500b6002c10a8040801708a42d785ad0a6a002c05587a90f5a1c7439b84210ad206d2037c00100ae0154101801100e616b42d7800b0b0614d402d806f01561ea438e8421094e0afa00cc0010116015c00c80548117000402b805500ba0814872400f88e2003a044c4e7001d021e239800e810b11dc007408388f2003a03fc609001d01f6307800e803715dc00d405f8afe006a005c57d00350006005841900c601841d8805f0c4e188c01e889f00da006c019800121d60c4c31e406d8b26019202fc41900c600f444f800b00c20ec434486ec807b0044019c05d0b1e0192005c2bf001601cc44f85b700621b5c3928033052200f46b4801a807b1064018800b00e60afc01982911276227c02a80630c460e84000805d040a4382019c419113e01cc36d87350da201542db80630c4600cc1d08399072a05ec194832d00be1a2c1da8781036e01b400d8989000200f402e824d23962e02036c3a10d6a163427a805d00da016a018c03310620dec00d83a10d6a188c018858d00b901ee33b8a8b13862bac1da877080ef126408e800e80b3044400740538c0a0162019c053006601da029c4190742188c029807d05be0c4c03d407d88320eb4019824d057e002c01e80530742188c0ca807c807b01cc879920d007901f601980fa80f743cc03d403d807a284a029c4190016227c029831300f70eb4875806280a70afc1c88291001601cc029801b1276438c31384a10cce15da029c00b00e60afc148884a807b27bc2d2805280670f3c31183a10002006c35a806d0066004403d841900fa03441e681ff03fa0de42d7807f010600f4255891f0e9a05ba041cae3002d01fe31183a10002475203ec3230c460e84019830908320f5c22d80d50c460e8400880730d6a01b415f85b700fa01bc3cd407d802201cc31c86310c0a02c203dc07b0832080c1d6800b113e0734031407b8832188c0fc8a4080ef2d0c07d40758b1e017200cc011003201ce0cd8a3e80e3066c043406f83364912033c19b1be501960cd8a2680c7066c4fe4061833627aa02fc19b13b5016e0cd8a1a80af066c4d0405583362572029c19b12f5013e27c801a809b15cc00d404b91de006a023c4eb001d0106211800e807b41cc2b48f948073109400740379b920acc6f24001800209e2019c0010ff500c60008dcc805f0004365402d840e003a015c6050099008e212889b001d006e00d80111456006c011819b0cea28c4082855f13a212cc51683b50c0a0ccc10e85831421008e01189f28053109c007402780022d32012c429056a0e72011c023033628c2011c8e10abe006e8ff805c800b19d405190eb0f3643f4375864f0685000634280010cfa001433c867b0872095c00d8095023200760cd802e80370014007801b1aca2f74385923f17461efc00e401b800a003c33d8679004a00bc5dc8cb70e1613da00bc19b0515001600286c30cb6130c046801b012200b468f90cb012e0dc400d8091005a023468f819b0055001623280050336008c07a80f7093a0c940148339000219ec33c8257005e00ac5bd8c7102ca056400b4023804e066c3608022804f066c00286790b56009c00084a510ba4ab443288d71485009e0008026800b066c36080050047075c02e86790b1e289a002c00501e2469433d86790002095c0178cb7196612ec5dc4005804616ac32b865301aa001435f8a9e805719ec33c8257017100a600085ab0cf20de433d8257194605d44c68b23076a341a013c67b0cf20292011c4e30345007623f8d40802f307c45a8bec802b112439781b2801f0054504800f0f46)) (q (ReplayFast.packedGroup 5 0xd41c287df0fa61e52001c04b0d4a001c001805f008201c2001c013001e000c0058017002a009c008401780be015a008c05f007a004412b8060802b017c00b4013801e001c0018049002e019428e83df0a3e018c331842b0df6127406380d100da2374009803f14fa019a007c01b18ee003c024849c801f017c02c40078cc2017c0324003809e005400180070086003c0248d2c8007017c00b80650cc20144001851e800f001c0358e49000e01ac0178022800f001c00ac05f0045001e021805f1c9200ca000c00100a200c402a806900be001c15f805d0b1e283c03e8014803f007c022802909e60afc03e8842800f000402a91ae8003033451d80cd004a000433a8627000e2fcc4814007819a00e2000c623000228ec03e83af049e2672000c623005a288c0008213000e013459240078db61d1c50b922300b900060008006804b033401289d6805b00b4004402580aa01ca011c025002e014c28f40038046000a020c161000500960ae8002800b01040024003804a01bc016805d008e000a039c05d0b1e273a038c0170a3d0136026807a80032e9c000406f8fa20002036c04d05b501ae026814a80d344a40004067809a3162032d11f0001018e34a800080a31a4c00040498aaa0002022c04d13dd010e02683d0807301344fc4037809a27da01ac04d139100be2a88000805b158400040218a6e273a00fc04d13e10056014881a801f0134505922a800f00544ac400380021c5c0009131009a000c003907b09c60b6c8464007803e000c0608773001d000e0008007000200840018069003e00942ac8c2f074e095c83a9105056241ec016840102ae058c385816900a23d3c7848eab1f86096c07e804916b208b401b40218002007c4578001226236da00fc001000e00047f9801f004a157c90e858f0085007e7f980250562007c82580211d560b741448df702ae058c0b48f4f1e123f0c5ad83391a5209f400140218e160a246fb401f8002009468b801f1d561c2c16c82d70216000c180802f115e09d403c80350071007e00082b11fe6009402288af06460c74031815702c605a42b780811e9e3c247e19075003e008407e8b5904ea117c37c800320f610040354063800200942ac810b000609d401a817f007101868018dcf010a3ffa02fc5590001016e2af800080af005c8a08170802b000400a804b0d4a001c03a8a231442181400e4053920e0002025c459000100560008093000201342aa8017226a198428e841f002a12cc11b89f7009a27e44e4886900a5005600a89cf113601d200ac0151136017200ac0010aaa1634025806f02f6046c00a40558f460002027d1310001) (q (ReplayFast.packedGroup 2 0x4600e89d6801b00b4034867f009e017415f85c50002003c33a80070b6e004400683b50dd90036001800f13ae273400689ce8023000c0038011005600844e640118006006450b400f80a201a4001807d057e00ec40d4007801600dc00380390006014401880690a6a007a003c003006e01140668605009e) (ReplayFast.packedGroup 1 0x402e805b0002002402e40018002002c8d64001809e000c2e28001000e003403e800f00220ed4891868b104e1dd41c28005142d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35894 : (runProg 6 (evenMask 217) (s35894,get4 s35894 0) p35894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R (R Z7559 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R Z754 u111 111),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u1 Z1663 1),Z6138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z6851 u104 104),Z2668,Z2668⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z7753 u28 28),(R Z190 u84 84)⟩,⟨(R u20 Z974 20),(R Z5475 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1832,Z6314,Z1832,Z1832⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6947,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4498 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5681,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6520,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,(R Z7116 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z5027 u107 107),Z618,Z618⟩,⟨Z1464,Z5980,Z1464,Z1464⟩,⟨(R u126 Z2384 126),(R Z6726 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3619,Z7323,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3880,Z7599,(R u65 Z23 65)⟩,⟨Z799,(R (R (R Z5384 u26 26) u90 90) u107 107),Z799,Z799⟩,⟨(R u38 Z1717 38),Z6180,(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6874 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z294,(R (R Z4307 u26 26) u90 90),(R (R Z7789 u104 104) u116 116),Z294⟩,⟨Z1049,Z5522,Z1049,Z1049⟩,⟨Z1871,Z6360,Z1871,Z1871⟩,⟨(R (R Z3093 u28 28) u64 64),Z6981,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z4623,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u120 Z1223 120),Z5769,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2186,Z6572,Z2186,Z2186⟩,⟨Z3430,(R (R Z7165 u104 104) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z647,(R (R Z5206 u26 26) u90 90),Z647,Z647⟩,⟨(R u126 Z1535 126),Z6016,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u47 Z2463 47),(R Z6759 u104 104),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3696,(R Z7378 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4087 u107 107),(R Z7678 u104 104),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1763 u102 102),(R Z6226 u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z6897,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4372,(R Z7832 u116 116),(R u71 Z322 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5564,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6396 u116 116),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u126 Z3205 126),(R Z7020 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4688,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1362 u28 28),Z5817,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2250,(R Z6622 u116 116),Z2250,Z2250⟩,⟨Z3475,Z7232,Z3475,Z3475⟩⟩,⟨⟨Z683,Z5293,Z683,Z683⟩,⟨Z1574,Z6056,Z1574,Z1574⟩,⟨(R u121 Z2547 121),Z6793,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3750,(R Z7444 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z87,Z4232,(R Z7726 u104 104),Z87⟩,⟨Z917,Z5436,Z917,Z917⟩,⟨(R Z1816 u107 107),Z6272,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2956 121),Z6923,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4422,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,(R (R Z5621 u107 107) u117 117),Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z6452,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z7060,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z586 76),Z4954,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1386,Z5918,Z1386,Z1386⟩,⟨(R u76 Z2288 76),(R Z6674 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3575,(R Z7278 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5330 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6098,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6818,Z2619,Z2619⟩,⟨Z3787,(R Z7496 u104 104),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,Z7572,(R u1 Z7 1)⟩,⟨(R Z780 u12 12),(R (R Z5358 u26 26) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1678 1),Z6148,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u20 Z2676 20),Z6857,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4286 u26 26) u90 90),(R (R Z7759 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z982 20),Z5486,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1836,Z6326,Z1836,Z1836⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6957 u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4559,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),(R Z5689 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2157 u46 46),(R Z6536 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3385,(R (R Z7132 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨Z1475,(R Z5990 u28 28),Z1475,Z1475⟩,⟨(R Z2396 u102 102),Z6733,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3645,(R Z7333 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,Z7619,(R u65 Z27 65)⟩,⟨(R u76 Z803 76),(R (R Z5390 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1729 38),Z6192,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 Z2836 63),Z6885,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z298 u102 102),Z4316,(R Z7798 u104 104),(R Z298 u102 102)⟩,⟨(R Z1072 u117 117),Z5526,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,Z6368,Z1885,Z1885⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6995 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4635 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1235,(R Z5784 u117 117),Z1235,Z1235⟩,⟨(R u47 Z2194 47),(R Z6584 u104 104),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3446,Z7175,Z3446,Z3446⟩⟩,⟨⟨Z652,Z5227,Z652,Z652⟩,⟨(R u126 Z1546 126),Z6030,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6770,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3712,(R Z7393 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R Z7690 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z5421,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,Z6236,Z1770,Z1770⟩,⟨(R u57 Z2940 57),Z6904,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4388 u107 107),(R (R Z7848 u104 104) u116 116),(R u71 Z327 71)⟩,⟨Z1105,Z5590,Z1105,Z1105⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨(R u126 Z3209 126),(R Z7025 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4921 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1368,(R Z5824 u117 117),Z1368,Z1368⟩,⟨Z2259,Z6638,Z2259,Z2259⟩,⟨Z3505,(R Z7246 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z689,(R (R Z5314 u26 26) u90 90),Z689,Z689⟩,⟨Z1584,Z6068,Z1584,Z1584⟩,⟨(R Z2581 u54 54),Z6798,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3756,Z7457,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4254 u26 26) u90 90),(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z926 20),Z5441,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,Z6280,Z1820,Z1820⟩,⟨(R u121 Z2960 121),(R Z6927 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4435 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5636,Z1129,Z1129⟩,⟨Z2035,Z6468,Z2035,Z2035⟩,⟨Z3328,Z7068,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z590 76),Z4971,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1390,Z5956,Z1390,Z1390⟩,⟨(R u47 Z2310 47),(R Z6688 u104 104),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3593,(R Z7292 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5334 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z6108,Z1637,Z1637⟩,⟨Z2635,(R Z6829 u28 28),Z2635,Z2635⟩,⟨Z3803,(R Z7512 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R Z7589 u28 28),(R u1 Z15 1)⟩,⟨Z787,(R (R Z5374 u26 26) u90 90),Z787,Z787⟩,⟨(R u65 Z1695 65),(R Z6162 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2686 20),Z6863,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4291 u26 26) u90 90),(R (R Z7768 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5511,Z1023,Z1023⟩,⟨Z1846,Z6334,Z1846,Z1846⟩,⟨(R u57 Z3034 57),Z6964,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4590 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),(R Z5753 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R Z6546 u28 28),Z2164,Z2164⟩,⟨Z3412,Z7145,Z3412,Z3412⟩⟩,⟨⟨Z631,(R (R Z5196 u26 26) u90 90),Z631,Z631⟩,⟨Z1487,Z5998,Z1487,Z1487⟩,⟨(R u47 Z2408 47),(R Z6743 u104 104),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3663,(R Z7348 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4058 u26 26) u90 90),(R Z7643 u28 28),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z5395 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z6202,Z1752,Z1752⟩,⟨(R u120 Z2857 120),Z6889,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4336 u107 107),(R (R Z7810 u104 104) u116 116),(R u7 Z309 7)⟩,⟨Z1076,Z5544,Z1076,Z1076⟩,⟨(R (R Z1920 u102 102) u117 117),Z6376,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7001,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),Z4651,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z5792 u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u47 Z2208 47),(R Z6596 u116 116),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨Z3454,Z7193,Z3454,Z3454⟩⟩,⟨⟨Z663,(R Z5243 u117 117),Z663,Z663⟩,⟨(R u63 Z1557 63),Z6038,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6779,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3725,Z7412,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4191 u26 26) u90 90),(R Z7703 u116 116),(R u65 Z64 65)⟩,⟨Z897,Z5425,Z897,Z897⟩,⟨Z1790,Z6244,Z1790,Z1790⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6912 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4394,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,Z5596,Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z6424,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7032 u116 116),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4942 u26 26) u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1374,(R Z5839 u117 117),Z1374,Z1374⟩,⟨Z2280,Z6652,Z2280,Z2280⟩,⟨Z3524,(R Z7253 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z696,(R (R Z5319 u26 26) u90 90),Z696,Z696⟩,⟨(R Z1601 u127 127),Z6078,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2596,Z6806,Z2596,Z2596⟩,⟨Z3775,(R Z7474 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4260 u26 26) u90 90),(R Z7741 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,Z5447,Z961,Z961⟩,⟨Z1824,Z6294,Z1824,Z1824⟩,⟨(R u121 Z2964 121),Z6933,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4443,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5666,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z594 76),Z4994,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1426 76),Z5964,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,(R Z6712 u116 116),Z2339,Z2339⟩,⟨Z3609,Z7298,Z3609,Z3609⟩⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1646,Z6118,Z1646,Z1646⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩,⟨Z3823,(R Z7524 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R Z7593 u28 28),(R u65 Z19 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1703 65),Z6172,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6868,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7780 u116 116),(R u38 Z267 38)⟩,⟨Z1032,Z5515,Z1032,Z1032⟩,⟨(R (R Z1865 u104 104) u116 116),Z6348,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6972 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z436,(R Z4596 u107 107),Z436,Z436⟩,⟨(R u20 Z1199 20),(R Z5759 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2177,(R Z6554 u28 28),Z2177,Z2177⟩,⟨Z3424,(R Z7156 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z638,(R (R Z5201 u26 26) u90 90),Z638,Z638⟩,⟨Z1497,Z6008,Z1497,Z1497⟩,⟨(R u47 Z2423 47),(R Z6754 u28 28),(R u47 Z2423 47),(R u47 Z2423 47)⟩,⟨Z3689,(R (R Z7357 u28 28) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4068,(R Z7655 u104 104),Z35⟩,⟨(R u65 Z840 65),(R (R Z5401 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1759 u102 102),(R Z6214 u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z6893,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4348,Z7822,(R u71 Z318 71)⟩,⟨Z1088,(R Z5553 u107 107),Z1088,Z1088⟩,⟨(R u38 Z1925 38),(R Z6384 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z3197 126),(R Z7007 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4660 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1341,(R (R Z5798 u107 107) u117 117),Z1341,Z1341⟩,⟨Z2244,Z6606,Z2244,Z2244⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5270,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1565,Z6046,Z1565,Z1565⟩,⟨(R u57 Z2518 57),(R Z6783 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3733,(R Z7429 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4219 u107 107),Z7719,(R u65 Z68 65)⟩,⟨(R Z913 u84 84),Z5431,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1803,(R Z6256 u28 28),Z1803,Z1803⟩,⟨(R u121 Z2952 121),Z6919,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4404,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,Z5615,Z1118,Z1118⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6436,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4947 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1378,Z5874,Z1378,Z1378⟩,⟨(R u76 Z2284 76),Z6660,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3534,(R Z7260 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z702,(R (R (R Z5323 u26 26) u90 90) u117 117),Z702,Z702⟩,⟨(R Z1605 u127 127),Z6086,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2610 u116 116),Z6812,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3782,(R Z7484 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4267 u26 26) u90 90),(R (R Z7746 u28 28) u116 116),(R Z163 u12 12)⟩,⟨(R Z968 u84 84),Z5466,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z6304,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6939,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4453 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1146 7),(R Z5674 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z6500,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z598 76),Z5014,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5972,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2346,Z6716,Z2346,Z2346⟩,⟨Z3615,Z7308,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5347 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1656 u128 128),Z6128,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2662 u116 116),(R Z6844 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3833,Z7542,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R Z7562 u116 116),(R u1 Z4 1)⟩,⟨Z758,(R (R Z5355 u26 26) u90 90),Z758,Z758⟩,⟨(R u1 Z1666 1),Z6142,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2669,(R Z6854 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z194,(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R Z7754 u28 28) u104 104),Z194⟩,⟨(R u20 Z976 20),(R Z5476 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1833,Z6316,Z1833,Z1833⟩,⟨(R u57 Z3021 57),(R Z6949 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4506,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1163 71),Z5685,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R Z6528 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,(R Z7123 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z620,Z5029,Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),Z5982,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6727,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3620,Z7325,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3881,Z7612,(R u65 Z24 65)⟩,⟨Z800,(R (R (R Z5385 u26 26) u90 90) u107 107),Z800,Z800⟩,⟨(R u38 Z1723 38),Z6182,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6876 u104 104) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4308 u26 26) u90 90),(R Z7790 u104 104),(R Z295 u102 102)⟩,⟨Z1051,(R Z5523 u107 107),Z1051,Z1051⟩,⟨(R u38 Z1876 38),(R Z6362 u28 28),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6983,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4624,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1224 120),Z5772,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2187,Z6576,Z2187,Z2187⟩,⟨Z3441,(R Z7166 u104 104),Z3441,Z3441⟩⟩,⟨⟨Z649,Z5210,Z649,Z649⟩,⟨(R u126 Z1536 126),(R Z6022 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2472,(R Z6762 u116 116),Z2472,Z2472⟩,⟨Z3707,(R Z7381 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4088 u107 107),(R (R Z7680 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R (R Z5410 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1764 u102 102),(R Z6228 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2933 57),(R Z6899 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4376,(R (R Z7835 u104 104) u116 116),(R u71 Z324 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5572,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6400,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u126 Z3206 126),Z7021,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4696 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),(R Z5819 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2253,Z6632,Z2253,Z2253⟩,⟨Z3498,(R Z7233 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z685,Z5298,Z685,Z685⟩,⟨Z1580,(R Z6062 u28 28),Z1580,Z1580⟩,⟨(R u121 Z2548 121),Z6794,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3752,(R (R Z7448 u28 28) u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z88,Z4236,(R Z7728 u116 116),Z88⟩,⟨(R u20 Z919 20),Z5437,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1817 u107 107),(R Z6274 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z6924,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4423,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,Z5625,Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R Z6454 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,Z7061,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z587 76),(R Z4957 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1387,Z5926,Z1387,Z1387⟩,⟨(R Z2289 u107 107),(R Z6676 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3579,(R Z7281 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6100,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2620,Z6820,Z2620,Z2620⟩,⟨Z3789,Z7501,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R Z7576 u116 116),(R u1 Z12 1)⟩,⟨Z782,(R (R (R Z5359 u26 26) u90 90) u117 117),Z782,Z782⟩,⟨(R u65 Z1689 65),(R Z6150 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R Z6858 u104 104),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4287 u26 26) u90 90),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z983 20),Z5494,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1837,Z6328,Z1837,Z1837⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6959,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),Z5691,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2159 u46 46),(R Z6538 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3386,(R (R Z7135 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z626,(R Z5052 u117 117),Z626,Z626⟩,⟨Z1476,(R Z5992 u28 28),Z1476,Z1476⟩,⟨(R u47 Z2402 47),(R Z6738 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3647,Z7337,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,Z7622,(R u65 Z28 65)⟩,⟨Z808,(R (R Z5391 u26 26) u90 90),Z808,Z808⟩,⟨Z1740,(R Z6194 u28 28),Z1740,Z1740⟩,⟨Z2837,Z6886,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z304 7),Z4318,Z7799,(R u7 Z304 7)⟩,⟨(R Z1073 u117 117),Z5527,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1888,Z6370,Z1888,Z1888⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6996 u28 28) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4636 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1248 57),(R Z5789 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2196 47),Z6586,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3447,Z7179,Z3447,Z3447⟩⟩,⟨⟨Z653,(R Z5231 u117 117),Z653,Z653⟩,⟨(R Z1547 u90 90),Z6032,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6772,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3713,Z7398,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,(R (R Z7692 u28 28) u104 104),(R u1 Z45 1)⟩,⟨Z859,(R Z5422 u107 107),Z859,Z859⟩,⟨Z1773,Z6238,Z1773,Z1773⟩,⟨(R u57 Z2941 57),Z6905,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4391,(R Z7851 u116 116),(R u71 Z328 71)⟩,⟨Z1108,Z5591,Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z6412 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7026,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4937 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1369,Z5830,Z1369,Z1369⟩,⟨(R Z2264 u12 12),(R Z6646 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3519,(R Z7248 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z692,(R (R Z5315 u26 26) u90 90),Z692,Z692⟩,⟨Z1585,Z6070,Z1585,Z1585⟩,⟨(R Z2582 u54 54),Z6799,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3757,(R Z7459 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4255 u26 26) u90 90),(R Z7737 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z5444,Z928,Z928⟩,⟨Z1821,(R Z6286 u116 116),Z1821,Z1821⟩,⟨(R u121 Z2961 121),(R Z6930 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4439,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5638,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u38 Z2041 38),Z6472,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3339,Z7069,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z591 76),Z4979,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1391,Z5958,Z1391,Z1391⟩,⟨Z2313,(R Z6694 u116 116),Z2313,Z2313⟩,⟨Z3594,Z7293,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5338 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z6112,Z1638,Z1638⟩,⟨Z2651,Z6832,Z2651,Z2651⟩,⟨Z3805,Z7513,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R Z7590 u28 28),(R u1 Z16 1)⟩,⟨Z788,(R (R Z5375 u26 26) u90 90),Z788,Z788⟩,⟨(R u65 Z1698 65),(R Z6164 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2687 u56 56),(R Z6864 u104 104),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4292 u26 26) u90 90),Z7770,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R Z5512 u107 107),Z1027,Z1027⟩,⟨Z1848,Z6336,Z1848,Z1848⟩,⟨(R u121 Z3046 121),Z6965,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4592 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,(R Z5754 u107 107),Z1182,Z1182⟩,⟨Z2167,(R Z6548 u28 28),Z2167,Z2167⟩,⟨Z3413,(R Z7150 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z632,(R (R Z5198 u26 26) u90 90),Z632,Z632⟩,⟨Z1490,Z6000,Z1490,Z1490⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6744,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,⟨Z3668,(R Z7353 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4059 u26 26) u90 90),(R Z7646 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5397 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z6206,Z1753,Z1753⟩,⟨(R u120 Z2858 120),Z6890,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4340,(R Z7813 u116 116),(R u7 Z312 7)⟩,⟨Z1077,Z5549,Z1077,Z1077⟩,⟨(R (R Z1921 u102 102) u117 117),Z6378,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7002,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,Z4654,Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5794 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z6600,Z2213,Z2213⟩,⟨Z3455,(R Z7197 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5253,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1558,Z6040,Z1558,Z1558⟩,⟨Z2507,Z6780,Z2507,Z2507⟩,⟨Z3727,(R Z7413 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4192 u26 26) u90 90),(R Z7713 u104 104),(R u65 Z65 65)⟩,⟨Z909,Z5426,Z909,Z909⟩,⟨Z1791,Z6248,Z1791,Z1791⟩,⟨(R u121 Z2949 121),(R Z6915 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4396,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5608 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z6428,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7037,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1375,(R Z5843 u117 117),Z1375,Z1375⟩,⟨(R u76 Z2281 76),(R Z6654 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3525,(R (R Z7255 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z699,(R (R Z5320 u26 26) u90 90),Z699,Z699⟩,⟨(R Z1602 u127 127),Z6080,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2605,(R Z6808 u28 28),Z2605,Z2605⟩,⟨Z3776,(R Z7477 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4262 u26 26) u90 90),(R Z7742 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),Z5452,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,Z6296,Z1825,Z1825⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6934,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4444,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5667,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z6486 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z595 76),Z4995,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1427,Z5966,Z1427,Z1427⟩,⟨(R Z2342 u111 111),Z6713,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3610,Z7299,Z3610,Z3610⟩⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5344 u26 26) u90 90),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1649,Z6120,Z1649,Z1649⟩,⟨Z2658,(R Z6841 u28 28),Z2658,Z2658⟩,⟨Z3824,(R (R Z7526 u28 28) u104 104),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R (R Z7595 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R u76 Z796 76),(R (R Z5380 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1704 65),Z6174,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6869 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7782 u104 104),Z268⟩,⟨Z1038,Z5516,Z1038,Z1038⟩,⟨(R (R Z1867 u104 104) u116 116),Z6352,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩,⟨⟨Z440,(R (R Z4607 u107 107) u117 117),Z440,Z440⟩,⟨(R Z1206 u56 56),Z5761,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2180,(R (R Z6562 u28 28) u116 116),Z2180,Z2180⟩,⟨Z3425,(R Z7158 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z641,(R (R Z5202 u26 26) u90 90),Z641,Z641⟩,⟨Z1498,(R Z6010 u104 104),Z1498,Z1498⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨Z3690,(R (R Z7360 u28 28) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4072,(R Z7668 u104 104),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),(R (R Z5403 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1760 u102 102),(R Z6216 u104 104),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6894,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4352,(R Z7823 u104 104),(R u71 Z319 71)⟩,⟨(R Z1097 u30 30),Z5559,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u38 Z1928 38),Z6386,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z3198 126),Z7008,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1355,(R Z5800 u107 107),Z1355,Z1355⟩,⟨Z2245,Z6608,Z2245,Z2245⟩,⟨Z3470,Z7218,Z3470,Z3470⟩⟩,⟨⟨Z679,(R Z5277 u107 107),Z679,Z679⟩,⟨(R u63 Z1566 63),Z6048,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2535 121),Z6786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,(R Z7434 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4220 u107 107),(R Z7721 u116 116),(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5433,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z6260,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4407 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,(R Z5617 u107 107),Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R Z6444 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7055,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1379,Z5886,Z1379,Z1379⟩,⟨Z2285,(R Z6666 u116 116),Z2285,Z2285⟩,⟨Z3550,Z7261,Z3550,Z3550⟩⟩,⟨⟨Z703,(R (R Z5325 u26 26) u90 90),Z703,Z703⟩,⟨Z1606,Z6088,Z1606,Z1606⟩,⟨Z2611,(R Z6813 u104 104),Z2611,Z2611⟩,⟨Z3783,Z7489,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4275 u26 26) u90 90),(R (R Z7749 u28 28) u104 104),(R u76 Z178 76)⟩,⟨Z969,Z5467,Z969,Z969⟩,⟨Z1829,Z6308,Z1829,Z1829⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6940,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4464,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5675 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R Z2347 u111 111),Z6719,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3616,Z7309,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u128 128),(R Z6130 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2663 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3835,(R Z7544 u116 116),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R Z7568 u28 28),(R u1 Z5 1)⟩,⟨Z774,(R (R Z5356 u26 26) u90 90),Z774,Z774⟩,⟨(R u1 Z1672 1),Z6144,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2670 20),Z6855,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4283 u26 26) u90 90),(R Z7755 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z977 20),(R Z5479 u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1834,Z6318,Z1834,Z1834⟩,⟨(R u57 Z3022 57),Z6950,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4508,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5687,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6532,Z2136,Z2136⟩,⟨Z3382,(R Z7126 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z621,Z5034,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z5984,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),(R Z6729 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,Z7326,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R Z7613 u104 104),(R u65 Z25 65)⟩,⟨(R u76 Z801 76),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u38 Z1724 38),Z6184,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 Z2816 126),(R Z6879 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4314,(R Z7792 u116 116),(R Z296 u102 102)⟩,⟨Z1054,Z5524,Z1054,Z1054⟩,⟨(R u38 Z1877 38),(R Z6364 u28 28),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6992 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),Z4627,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 Z1228 120),Z5774,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2188,Z6577,Z2188,Z2188⟩,⟨Z3443,(R Z7168 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z650,Z5214,Z650,Z650⟩,⟨(R u126 Z1541 126),(R Z6024 u116 116),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6764,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3708,(R Z7388 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4092,(R Z7683 u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1765,Z6232,Z1765,Z1765⟩,⟨(R u57 Z2935 57),Z6900,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4384,(R Z7838 u116 116),(R u71 Z325 71)⟩,⟨Z1103,Z5588,Z1103,Z1103⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6404,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u126 Z3207 126),(R Z7022 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4704,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1364 u28 28),Z5821,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2254,(R Z6634 u104 104),Z2254,Z2254⟩,⟨Z3501,(R Z7236 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z686,Z5305,Z686,Z686⟩,⟨Z1581,(R Z6064 u28 28),Z1581,Z1581⟩,⟨Z2560,(R Z6796 u28 28),Z2560,Z2560⟩,⟨Z3753,(R (R Z7451 u28 28) u116 116),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4240 u117 117),(R Z7734 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z922 20),Z5438,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1818,(R Z6276 u104 104),Z1818,Z1818⟩,⟨(R u121 Z2958 121),Z6925,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4424,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,(R Z5628 u117 117),Z1127,Z1127⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6456 u28 28),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3324,(R Z7063 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z588 76),Z4960,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,(R Z5934 u104 104),Z1388,Z1388⟩,⟨Z2295,(R (R Z6682 u104 104) u116 116),Z2295,Z2295⟩,⟨Z3589,(R Z7283 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5332 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6102,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2623,Z6821,Z2623,Z2623⟩,⟨Z3793,Z7503,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R Z783 u12 12),(R (R Z5361 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),(R Z6152 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2681 20),Z6859,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4288 u26 26) u90 90),(R (R Z7762 u28 28) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z986 20),Z5501,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1838,(R Z6330 u104 104),Z1838,Z1838⟩,⟨(R u57 Z3032 57),(R Z6961 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),Z5693,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),(R Z6542 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3388,(R Z7140 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z628,(R (R Z5193 u26 26) u90 90),Z628,Z628⟩,⟨Z1484,Z5994,Z1484,Z1484⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6740,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,⟨Z3651,(R Z7338 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3914,(R (R Z7625 u104 104) u116 116),(R u65 Z29 65)⟩,⟨Z811,(R (R Z5392 u26 26) u90 90),Z811,Z811⟩,⟨Z1741,(R Z6196 u28 28),Z1741,Z1741⟩,⟨(R u63 Z2842 63),Z6887,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4322,(R Z7801 u116 116),(R u7 Z306 7)⟩,⟨(R Z1074 u117 117),Z5530,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1897,Z6372,Z1897,Z1897⟩,⟨(R Z3120 u128 128),(R Z6997 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z481 76),Z4644,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1274 121),(R Z5790 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,⟨Z3449,(R Z7183 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z654,(R Z5238 u107 107),Z654,Z654⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6773,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3715,Z7399,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4108 u117 117),(R (R Z7695 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z864,Z5423,Z864,Z864⟩,⟨Z1787,Z6240,Z1787,Z1787⟩,⟨(R u57 Z2945 57),(R Z6907 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4392,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,Z5592,Z1110,Z1110⟩,⟨(R u7 Z1984 7),Z6416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u47 Z3228 47) 63),(R Z7027 u104 104),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4938 u26 26) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1372,(R Z5833 u117 117),Z1372,Z1372⟩,⟨(R Z2267 u12 12),(R Z6648 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3521,(R Z7251 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z693,(R (R Z5317 u26 26) u90 90),Z693,Z693⟩,⟨Z1591,Z6074,Z1591,Z1591⟩,⟨(R Z2585 u54 54),(R Z6801 u104 104),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3762,(R Z7469 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4256 u26 26) u90 90),(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5445 u107 107),Z943,Z943⟩,⟨Z1822,(R Z6288 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4440,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5663 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,(R Z6476 u104 104),Z2048,Z2048⟩,⟨Z3341,Z7070,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z592 76),Z4983,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1392,Z5960,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6696 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3595,Z7294,Z3595,Z3595⟩⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5340 u26 26) u90 90),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1640,Z6114,Z1640,Z1640⟩,⟨Z2652,(R Z6834 u104 104),Z2652,Z2652⟩,⟨Z3806,(R Z7522 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R Z7591 u28 28),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),(R (R Z5376 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),Z6168,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z6865,Z2735,Z2735⟩⟩,⟨⟨Z247,(R (R Z4295 u26 26) u90 90),(R Z7777 u104 104),Z247⟩,⟨Z1028,Z5513,Z1028,Z1028⟩,⟨Z1853,(R Z6342 u116 116),Z1853,Z1853⟩,⟨(R u121 Z3048 121),Z6967,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4594 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u20 Z1187 20),(R Z5755 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2171,(R (R Z6550 u28 28) u104 104),Z2171,Z2171⟩,⟨Z3415,(R Z7153 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z635,(R (R (R Z5199 u26 26) u90 90) u107 107),Z635,Z635⟩,⟨Z1495,Z6002,Z1495,Z1495⟩,⟨(R u63 (R u47 Z2415 47) 63),(R Z6746 u116 116),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,⟨Z3675,(R Z7354 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4060 u26 26) u90 90),(R (R Z7650 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R (R Z5398 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1754,Z6208,Z1754,Z1754⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6891 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R Z7818 u104 104),(R u7 Z316 7)⟩,⟨Z1079,(R Z5551 u107 107),Z1079,Z1079⟩,⟨(R (R Z1922 u102 102) u117 117),Z6380,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7003,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4658 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5796 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z6602,Z2242,Z2242⟩,⟨Z3456,(R Z7200 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5256,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u63 Z1560 63),Z6042,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2509 57),Z6781,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,Z7416,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R Z7716 u116 116),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5427 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1794,Z6252,Z1794,Z1794⟩,⟨(R u121 Z2950 121),Z6916,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4399,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,Z5609,Z1115,Z1115⟩,⟨(R u47 (R u7 Z1992 7) 47),(R Z6432 u104 104),(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7048 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4945 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1376,(R Z5848 u117 117),Z1376,Z1376⟩,⟨Z2282,(R Z6656 u104 104),Z2282,Z2282⟩,⟨Z3528,Z7258,Z3528,Z3528⟩⟩,⟨⟨Z700,(R (R Z5321 u26 26) u90 90),Z700,Z700⟩,⟨(R Z1603 u127 127),(R Z6082 u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2607 u116 116),Z6809,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3778,(R Z7479 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4263 u26 26) u90 90),(R (R Z7743 u28 28) u104 104),Z141⟩,⟨(R Z966 u84 84),(R Z5464 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,Z6298,Z1826,Z1826⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6937,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4448,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5670,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z6488 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,(R Z7077 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z596 76),Z4996,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),Z5968,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2344 u111 111),Z6714,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3613,Z7300,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5345 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1654 u128 128),Z6122,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2660 u116 116),(R Z6842 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3825,(R Z7527 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z797 76),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1706,Z6176,Z1706,Z1706⟩,⟨(R (R Z2743 u54 54) u61 61),Z6870,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7785 u116 116),Z287⟩,⟨Z1044,(R Z5517 u117 117),Z1044,Z1044⟩,⟨(R (R Z1869 u104 104) u116 116),Z6354,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z3079,Z6975,Z3079,Z3079⟩⟩,⟨⟨Z447,(R (R Z4608 u107 107) u117 117),Z447,Z447⟩,⟨(R u120 Z1212 120),Z5766,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2183,(R (R Z6564 u28 28) u116 116),Z2183,Z2183⟩,⟨Z3427,(R Z7161 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z644,(R (R Z5203 u26 26) u90 90),Z644,Z644⟩,⟨Z1499,(R Z6012 u104 104),Z1499,Z1499⟩,⟨(R u47 Z2459 47),Z6757,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3691,Z7364,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4076,(R Z7671 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1761 u102 102),Z6218,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6895,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4356 u117 117),(R (R Z7825 u104 104) u116 116),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5560,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u38 Z1931 38),Z6388,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3199 126),Z7016,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z519,Z4668,Z519,Z519⟩,⟨Z1358,(R Z5802 u107 107),Z1358,Z1358⟩,⟨Z2247,(R Z6610 u104 104),Z2247,Z2247⟩,⟨Z3471,(R Z7225 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z680,(R Z5278 u107 107),Z680,Z680⟩,⟨(R u63 Z1568 63),Z6052,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2541 121),(R Z6788 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,(R Z7439 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R Z7723 u104 104),(R u65 Z70 65)⟩,⟨(R Z915 u90 90),(R Z5434 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,Z6264,Z1814,Z1814⟩,⟨(R u121 Z2954 121),Z6921,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4408 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R Z5618 u107 107),Z1123,Z1123⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6446,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3320,Z7056,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4950 u26 26) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1381,Z5890,Z1381,Z1381⟩,⟨(R u76 Z2286 76),(R Z6668 u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3572,(R Z7273 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z704,(R (R Z5327 u26 26) u90 90),Z704,Z704⟩,⟨Z1614,(R Z6094 u116 116),Z1614,Z1614⟩,⟨(R Z2612 u116 116),(R Z6816 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3784,Z7490,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4276 u26 26) u90 90),(R Z7750 u28 28),(R u76 Z182 76)⟩,⟨(R u20 Z971 20),(R Z5473 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1830,(R Z6310 u28 28),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6941 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4486,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5678 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6512,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,(R Z7105 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z609,(R Z5022 u107 107),Z609,Z609⟩,⟨Z1458,Z5976,Z1458,Z1458⟩,⟨(R u126 Z2377 126),Z6722,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3617,Z7320,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5350 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1658 u128 128),Z6134,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2664 u116 116),Z6849,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3837,(R Z7547 u104 104),Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,Z7569,(R u1 Z6 1)⟩,⟨(R Z779 u12 12),(R (R Z5357 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1677 1),Z6146,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u20 Z2675 20),Z6856,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4284 u26 26) u90 90),(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z980 20),Z5481,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1835,Z6324,Z1835,Z1835⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6951,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4554 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),Z5688,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z6534 u28 28),Z2151,Z2151⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z623,Z5036,Z623,Z623⟩,⟨(R (R Z1471 u30 30) u61 61),Z5988,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),Z6732,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,Z7332,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R Z7616 u116 116),(R u65 Z26 65)⟩,⟨(R u76 Z802 76),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1726,Z6188,Z1726,Z1726⟩,⟨Z2825,Z6884,Z2825,Z2825⟩⟩,⟨⟨(R Z297 u102 102),Z4315,Z7797,(R Z297 u102 102)⟩,⟨Z1070,Z5525,Z1070,Z1070⟩,⟨(R u38 Z1879 38),Z6366,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3107,(R Z6993 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z473,Z4628,Z473,Z473⟩,⟨(R Z1229 u84 84),Z5777,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2193,Z6580,Z2193,Z2193⟩,⟨Z3445,Z7173,Z3445,Z3445⟩⟩,⟨⟨Z651,Z5222,Z651,Z651⟩,⟨(R u126 Z1542 126),Z6028,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2493,Z6767,Z2493,Z2493⟩,⟨Z3710,(R (R Z7390 u104 104) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4096,(R Z7688 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z5419,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1767,Z6234,Z1767,Z1767⟩,⟨(R u57 Z2936 57),Z6901,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4387 u107 107),(R (R Z7844 u104 104) u116 116),(R u71 Z326 71)⟩,⟨Z1104,(R Z5589 u107 107),Z1104,Z1104⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6408,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R u126 Z3208 126),Z7023,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4716 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1366 u28 28),Z5823,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2256,(R Z6636 u104 104),Z2256,Z2256⟩,⟨Z3503,(R Z7243 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z687,(R (R Z5313 u26 26) u90 90),Z687,Z687⟩,⟨Z1582,Z6066,Z1582,Z1582⟩,⟨Z2576,Z6797,Z2576,Z2576⟩,⟨Z3754,(R Z7456 u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4248,(R Z7735 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z924 20),(R Z5439 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1819,Z6278,Z1819,Z1819⟩,⟨(R u121 Z2959 121),Z6926,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4432,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,Z5630,Z1128,Z1128⟩,⟨(R u38 Z2031 38),Z6460,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3326,(R Z7066 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z589 76),Z4967,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1389,Z5954,Z1389,Z1389⟩,⟨(R u47 Z2306 47),(R (R Z6684 u104 104) u116 116),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3591,(R (R Z7285 u104 104) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5333 u26 26) u90 90),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6106,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6822,Z2632,Z2632⟩,⟨Z3801,(R Z7510 u116 116),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R Z7588 u28 28),(R u1 Z14 1)⟩,⟨(R u76 Z785 76),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),Z6154,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2682 20),(R Z6861 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4289 u26 26) u90 90),(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z989 20),Z5509,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1842,(R Z6332 u104 104),Z1842,Z1842⟩,⟨(R u57 Z3033 57),Z6962,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4584,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),Z5696,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2162 u46 46),(R Z6544 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3390,(R Z7143 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z629,(R (R Z5195 u26 26) u90 90),Z629,Z629⟩,⟨Z1485,Z5996,Z1485,Z1485⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6741,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,⟨Z3658,(R Z7341 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3947,(R Z7628 u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z6200,Z1746,Z1746⟩,⟨(R Z2848 u56 56),Z6888,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),Z4332,(R Z7808 u104 104),(R u7 Z308 7)⟩,⟨(R Z1075 u117 117),(R Z5542 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1908,Z6374,Z1908,Z1908⟩,⟨(R Z3121 u116 116),(R (R Z6999 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z484,Z4650,Z484,Z484⟩,⟨(R u121 Z1276 121),(R Z5791 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u47 Z2207 47),(R Z6594 u116 116),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3452,(R Z7186 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z657,Z5239,Z657,Z657⟩,⟨Z1554,Z6036,Z1554,Z1554⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6774 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3716,(R Z7409 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R Z7700 u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z877 20),Z5424,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1788,Z6242,Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z6911,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4393,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,(R Z5594 u117 117),Z1112,Z1112⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6422,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R u63 Z3229 63),(R (R Z7029 u104 104) u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4940 u26 26) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1373,Z5838,Z1373,Z1373⟩,⟨Z2279,Z6650,Z2279,Z2279⟩,⟨Z3522,(R (R Z7252 u28 28) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z695,(R (R (R Z5318 u26 26) u90 90) u107 107),Z695,Z695⟩,⟨Z1600,Z6076,Z1600,Z1600⟩,⟨(R Z2586 u54 54),(R Z6804 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3763,(R Z7472 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4259 u26 26) u90 90),(R Z7740 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z5446,Z958,Z958⟩,⟨Z1823,Z6292,Z1823,Z1823⟩,⟨(R u121 Z2963 121),Z6932,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4442,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5665,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),Z6478,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3351,Z7073,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z593 76),(R Z4993 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1393,Z5962,Z1393,Z1393⟩,⟨Z2330,Z6700,Z2330,Z2330⟩,⟨Z3596,Z7295,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5342 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1643,Z6116,Z1643,Z1643⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩,⟨Z3808,(R Z7523 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R (R Z7592 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R u76 Z791 76),(R (R Z5377 u26 26) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),Z6170,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,(R Z6867 u116 116),Z2738,Z2738⟩⟩,⟨⟨Z261,(R (R Z4296 u26 26) u90 90),Z7778,Z261⟩,⟨Z1030,Z5514,Z1030,Z1030⟩,⟨Z1859,(R Z6344 u116 116),Z1859,Z1859⟩,⟨(R u121 Z3059 121),(R Z6969 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4595 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u20 Z1193 20),(R Z5756 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2173,(R (R Z6552 u28 28) u104 104),Z2173,Z2173⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩,⟨⟨Z637,(R (R Z5200 u26 26) u90 90),Z637,Z637⟩,⟨Z1496,Z6004,Z1496,Z1496⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6752,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,⟨Z3677,(R Z7356 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,Z7654,(R u65 Z34 65)⟩,⟨(R u1 Z830 1),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1758,Z6212,Z1758,Z1758⟩,⟨(R u120 Z2908 120),Z6892,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4344,(R Z7821 u116 116),(R u7 Z317 7)⟩,⟨Z1082,(R Z5552 u107 107),Z1082,Z1082⟩,⟨(R Z1923 u117 117),(R Z6382 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7004 u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4659 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5797 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2243,Z6604,Z2243,Z2243⟩,⟨Z3458,Z7203,Z3458,Z3458⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5268 u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1564,Z6044,Z1564,Z1564⟩,⟨(R u57 Z2512 57),Z6782,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3732,(R Z7421 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4204,(R Z7718 u104 104),(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5429,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1797,(R Z6254 u28 28),Z1797,Z1797⟩,⟨(R u121 Z2951 121),Z6918,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4400,Z334,Z334⟩,⟨Z1116,Z5610,Z1116,Z1116⟩,⟨(R u7 Z1993 7),Z6434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R Z7051 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4946 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1377,Z5855,Z1377,Z1377⟩,⟨(R u76 Z2283 76),Z6658,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3531,Z7259,Z3531,Z3531⟩⟩,⟨⟨Z701,(R (R Z5322 u26 26) u90 90),Z701,Z701⟩,⟨(R Z1604 u127 127),(R Z6084 u104 104),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2608 u116 116),Z6811,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3780,(R (R Z7481 u104 104) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4266 u26 26) u90 90),(R Z7744 u28 28),(R u20 Z160 20)⟩,⟨(R Z967 u84 84),Z5465,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,Z6300,Z1827,Z1827⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6938,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4452,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5673 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3359,(R Z7080 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z597 76),Z5000,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1439 76),Z5970,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2345 u111 111),Z6715,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3614,(R Z7302 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5346 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1655 u128 128),Z6124,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2661 u116 116),(R (R Z6843 u28 28) u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3830,(R (R Z7529 u28 28) u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,Z7598,(R u65 Z22 65)⟩,⟨Z798,(R (R (R Z5383 u26 26) u90 90) u107 107),Z798,Z798⟩,⟨Z1712,Z6178,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6872 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z290,(R (R Z4306 u26 26) u90 90),(R Z7787 u104 104),Z290⟩,⟨Z1046,Z5519,Z1046,Z1046⟩,⟨(R (R Z1870 u104 104) u116 116),Z6356,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3092 u64 64),Z6976,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z458,(R Z4616 u107 107),Z458,Z458⟩,⟨(R u120 Z1217 120),Z5768,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2185,(R Z6568 u28 28),Z2185,Z2185⟩,⟨Z3428,(R Z7163 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z646,(R (R (R Z5204 u26 26) u90 90) u117 117),Z646,Z646⟩,⟨(R u126 Z1530 126),Z6014,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u47 Z2461 47),Z6758,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3692,(R Z7365 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R Z7676 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R (R Z5406 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,Z6220,Z1762,Z1762⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6896 u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4364,(R Z7828 u116 116),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5562 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u38 Z1937 38),(R Z6394 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3204 126),(R Z7017 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4680 u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1361,(R Z5809 u107 107),Z1361,Z1361⟩,⟨Z2248,Z6614,Z2248,Z2248⟩,⟨Z3472,(R Z7228 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z682,Z5285,Z682,Z682⟩,⟨(R u63 Z1571 63),Z6054,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 Z2542 121),(R Z6791 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,(R Z7442 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4227,(R (R Z7725 u104 104) u116 116),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5435,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z6268,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6922 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4416,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R Z5619 u107 107),Z1124,Z1124⟩,⟨(R u71 Z2016 71),Z6448,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,Z7059,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z585 76),Z4953,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1384,Z5910,Z1384,Z1384⟩,⟨(R u76 Z2287 76),Z6672,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3574,(R Z7276 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z705,(R (R Z5328 u26 26) u90 90),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6096 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,⟨Z3786,(R Z7491 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R Z7752 u28 28) u116 116),(R u76 Z185 76)⟩,⟨(R u20 Z973 20),(R Z5474 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1831,(R Z6312 u28 28),Z1831,Z1831⟩,⟨Z3018,(R Z6944 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4494,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5680,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z6516 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,(R Z7113 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z615,(R (R Z5025 u107 107) u117 117),Z615,Z615⟩,⟨Z1461,Z5978,Z1461,Z1461⟩,⟨(R u126 Z2380 126),Z6724,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3618,(R Z7322 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5353 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z6136,Z1659,Z1659⟩,⟨Z2665,Z6850,Z2665,Z2665⟩,⟨Z3840,(R Z7550 u116 116),Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35894 ok35894)
