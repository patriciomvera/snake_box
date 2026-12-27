import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s27711 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9150503880653881835548) (lf 155653) (lf 155653)) (node (lf 774711505958748292) (lf 1103492969312894996) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535388921869) (lf 7305658333195195957270) (lf 44535388921869) (lf 44535388921869)) (lf 2023635)) (node (node (lf 81000833945388945089052676) (lf 1116985074618384424) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 7231754255613330292744) (lf 26391299260428) (lf 26391299260428)) (node (lf 46734814781461) (lf 1044957169676173338) (lf 46734814781461) (lf 46734814781461)) (lf 3227943)) (node (node (lf 46731190509573) (lf 1008905279020646452) (lf 46731190509573) (lf 46731190509573)) (node (lf 434227) (lf 1044942874816839688) (lf 434227) (lf 434227)) (node (lf 1826911) (lf 1044942876830105638) (lf 1826911) (lf 1826911)) (lf 810742500255236140)) (node (node (lf 14832345229) (lf 8265123241897275113548) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 7453277316283856453644) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1044943977952362558) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 112159514869836))) (node (node (node (lf 1597587) (lf 9150666010240467468316) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 134705745002532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 7674701301061115166742) (lf 114912724033677) (lf 114912724033677)) (lf 136905708437720)) (node (node (lf 139275) (lf 7822284272944942678060) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1044917586049024008) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 7305703376888051138596) (lf 52232775720983) (lf 52232775720983)) (lf 3227975)) (node (node (lf 117108525670533) (lf 8265006138411358617658) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 1044957168468213768) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510329944) (lf 1044953871946547238) (lf 6510329944) (lf 6510329944)) (lf 1116987274916986924)) (node (node (lf 14966579355) (lf 9150593983432754987092) (lf 14966579355) (lf 14966579355)) (node (lf 565315) (lf 8191246158425383026700) (lf 565315) (lf 565315)) (node (lf 130857723248842) (lf 8191291226307494019142) (lf 130857723248842) (lf 130857723248842)) (lf 1008922874092453972))) (node (node (node (lf 13221568645) (lf 8486313014205142695976) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 1103492971191943216) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449731147) (lf 7674755344256643710998) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 783713206245867654) (lf 8855419034664868462636) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 16040583343) (lf 6494001586253917896712) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930389) (lf 7969885242734605287460) (lf 136904298930389) (lf 136904298930389)) (lf 774704907143184412)) (node (node (lf 1777801) (lf 918839882871832640) (lf 1777801) (lf 1777801)) (node (lf 34638576050203) (lf 5682272791614206427148) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 8781559999676346351658) (lf 15504007363) (lf 15504007363)) (lf 1116991671687872519)) (node (node (lf 1843393) (lf 9150593986731289870426) (lf 1843393) (lf 1843393)) (node (lf 5839052867) (lf 7453223277486374420500) (lf 5839052867) (lf 5839052867)) (lf 132507192058031) (lf 136348502523990))) (node (node (node (lf 9740061023700435124228) (lf 8855301938875533361192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745468587) (lf 1103503967784779846) (lf 11745468587) (lf 11745468587)) (node (lf 131955422757008) (lf 8191120065332397817882) (lf 131955422757008) (lf 131955422757008)) (lf 3178773)) (node (node (lf 1712273) (lf 8486367063997741006900) (lf 1712273) (lf 1712273)) (node (lf 106114751766697) (lf 7969786148149640167432) (lf 106114751766697) (lf 106114751766697)) (node (lf 999920078253867210) (lf 7969786164642314584102) (lf 999920078253867210) (lf 999920078253867210)) (lf 1116978477548142603)) (node (node (lf 6862900449933387776138) (lf 8855419045659984740416) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 532543) (lf 7010501415318493364236) (lf 532543) (lf 532543)) (node (lf 128108608643239) (lf 7674755358550294872112) (lf 128108608643239) (lf 128108608643239)) (lf 1116994971229945914)) (node (node (lf 8338730055520019054755) (lf 1103492968507588616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352517) (lf 7674755343157132083220) (lf 5973352517) (lf 5973352517)) (lf 132507057660081) (lf 1117019159478976523)))) (node (node (node (node (lf 1106053) (lf 981870486714236956) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1103490770423824406) (lf 1368103) (lf 1368103)) (node (lf 360330306353922060) (lf 1044926383081701398) (lf 360330306353922060) (lf 360330306353922060)) (lf 1728691)) (node (node (lf 112709673787525) (lf 8486511172588747358248) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 7969624018563054534664) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734747664404) (lf 7231871364596804927524) (lf 46734747664404) (lf 46734747664404)) (lf 3195179)) (node (node (lf 10182981059645083369476) (lf 8265123228703135580212) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170915) (lf 8191246156226359771144) (lf 12148170915) (lf 12148170915)) (node (lf 53332690001951) (lf 8191246172719034187814) (lf 53332690001951) (lf 53332690001951)) (lf 918828891312324652)) (node (node (lf 2080595991) (lf 9150666036628746534988) (lf 2080595991) (lf 2080595991)) (node (lf 3615931174303144902723) (lf 7305766414088694906892) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 136904835915945) (lf 8191327250706466537534) (lf 136904835915945) (lf 136904835915945)) (lf 1008918476045942860))) (node (node (node (lf 872488965) (lf 7822194198753371848744) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 1103492970520854566) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 8781505945485701529622) (lf 130305886822541) (lf 130305886822541)) (lf 2007261)) (node (node (lf 647199) (lf 8486421102795223040044) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 7453178234893030866952) (lf 7449468971) (lf 7449468971)) (node (lf 423386749323591702) (lf 8191147092427720228900) (lf 423386749323591702) (lf 423386749323591702)) (lf 3342667)) (node (node (lf 1237015) (lf 9150503897146556252218) (lf 1237015) (lf 1237015)) (node (lf 516119) (lf 6124985642184786214924) (lf 516119) (lf 516119)) (node (lf 123710025179345) (lf 7453277332776530870314) (lf 123710025179345) (lf 123710025179345)) (lf 918833285130780683)) (node (node (lf 1302685) (lf 1008926169741606998) (lf 1302685) (lf 1302685)) (node (lf 630853) (lf 8191264172823892541452) (lf 630853) (lf 630853)) (node (lf 130857051963562) (lf 1044957172628963398) (lf 130857051963562) (lf 130857051963562)) (lf 1117009263874179083))) (node (node (node (lf 11074183301) (lf 837761895439482920) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 1103512762401538096) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 8191291199919214952470) (lf 1712209) (lf 1712209)) (lf 3260681)) (node (node (lf 5435957261) (lf 8855473077860397006892) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446957) (lf 7453232278088559411208) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 1044946175230820388) (lf 136354476007636) (lf 136354476007636)) (lf 864776894657298443)) (node (node (lf 50031738724379) (lf 8043735284817523802176) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820228122) (lf 7231799293808627335180) (lf 34088820228122) (lf 34088820228122)) (node (lf 6644342821) (lf 7453340386469849055280) (lf 6644342821) (lf 6644342821)) (lf 864793387331960843)) (node (node (lf 2885984291) (lf 9150666047623862812768) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 7453250299084138692628) (lf 56630687948871) (lf 56630687948871)) (lf 62129856716849) (lf 1117012562409111563))) (node (node (node (lf 1138699) (lf 8043699242826365239336) (lf 1138699) (lf 1138699)) (node (lf 102816082649251) (lf 1103500669920936016) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 8191147086930162090010) (lf 5839167571) (lf 5839167571)) (lf 3211543)) (node (node (lf 1812111379) (lf 918833285802065972) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 7231979435594699227144) (lf 132504104607917) (lf 132504104607917)) (node (lf 999919527894007962) (lf 7305766428382346068006) (lf 999919527894007962) (lf 999919527894007962)) (lf 837761893560287243)) (node (node (lf 1286173) (lf 9150593972437638709312) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 7231871351402665394188) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805324288199) (lf 8781623053369664536624) (lf 135805324288199) (lf 135805324288199)) (lf 954868679756480523)) (node (node (lf 3557105701) (lf 134705744773128) (lf 3557105701) (lf 3557105701)) (node (lf 48383880888328) (lf 1044953870738587668) (lf 48383880888328) (lf 48383880888328)) (lf 1085498367919390896) (lf 1117024658312331376)))) (node (node (node (node (lf 1597573) (lf 1116978477548617756) (lf 1597573) (lf 1597573)) (node (lf 96218610196643) (lf 1103475377529241626) (lf 96218610196643) (lf 96218610196643)) (node (lf 114912724082885) (lf 7305703369191469744150) (lf 114912724082885) (lf 114912724082885)) (lf 2007221)) (node (node (lf 112710479093893) (lf 9150620980841263448104) (lf 112710479093893) (lf 112710479093893)) (node (lf 792728653582860428) (lf 7674512142180183867400) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330671253) (lf 7969741127546529169444) (lf 121510330671253) (lf 121510330671253)) (lf 3178801)) (node (node (lf 117108525670547) (lf 8486511179185817124916) (lf 117108525670547) (lf 117108525670547)) (node (lf 837768498751226002) (lf 7969903241739952013320) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6376054815) (lf 7969903258232626429990) (lf 6376054815) (lf 6376054815)) (lf 981879286095626284)) (node (node (lf 6375596055) (lf 1080980466318360660) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8191210129628363997196) (lf 15235326147) (lf 15235326147)) (node (lf 131957033582760) (lf 7969885260326791331908) (lf 131957033582760) (lf 131957033582760)) (lf 1117004865827602443))) (node (node (node (lf 1409392645) (lf 8486276985408123666472) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 1103512761730449446) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 7969876227838769135638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 901214)) (node (node (lf 1187975) (lf 8265096202707324796972) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 7231862342004387381256) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 7674701308757696561188) (lf 66526426882133) (lf 66526426882133)) (lf 3285391)) (node (node (lf 10134659209) (lf 1008908577555529786) (lf 10134659209) (lf 10134659209)) (node (lf 434217) (lf 7231790286609372577804) (lf 434217) (lf 434217)) (node (lf 15101305049) (lf 1044939578563608618) (lf 15101305049) (lf 15101305049)) (lf 98961818288139)) (node (node (lf 15101075615) (lf 1035951066443415638) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289221) (lf 1044957168736649228) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177933) (lf 1044957173300052048) (lf 16175177933) (lf 16175177933)) (lf 119856096297046))) (node (node (node (lf 188423) (lf 8855274917277769089064) (lf 188423) (lf 188423)) (node (lf 1044928033423917192) (lf 1103490773510832196) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 7453223280784909303834) (lf 62128917192781) (lf 62128917192781)) (lf 3244301)) (node (node (lf 9731940489) (lf 8043618184630142189620) (lf 9731940489) (lf 9731940489)) (node (lf 91882494582086001678942224) (lf 1044926382142177288) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51683154083914) (lf 1044953871812329508) (lf 51683154083914) (lf 51683154083914)) (lf 954848892238331932)) (node (node (lf 85232590957989897410068490) (lf 9150539929242110165056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454634) (lf 6125012663782550487052) (lf 104466155454634) (lf 104466155454634)) (node (lf 557092) (lf 7453367408067613327408) (lf 557092) (lf 557092)) (lf 102260353220619)) (node (node (lf 11476967587) (lf 1103464381204840456) (lf 11476967587) (lf 11476967587)) (node (lf 15436669062) (lf 7674701299961603538964) (lf 15436669062) (lf 15436669062)) (lf 7583957040) (lf 1035951068926492768))) (node (node (node (lf 614411) (lf 8265096200508301541416) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1103503968992739416) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 8191210137324945391642) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 10403111059) (lf 9150503893848021368884) (lf 10403111059) (lf 10403111059)) (node (lf 132503030800529) (lf 7969849198544423469064) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832853149) (lf 8191210143922015158310) (lf 14832853149) (lf 14832853149)) (lf 1008898684568207400)) (node (node (lf 15944663597068) (lf 8265096220299510841420) (lf 15944663597068) (lf 15944663597068)) (node (lf 864796144299262110) (lf 7010528436916257636364) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 127008828350631) (lf 7674728344649111994430) (lf 127008828350631) (lf 127008828350631)) (lf 1008911876090232843)) (node (node (lf 99517145063587) (lf 1103473177566429196) (lf 99517145063587) (lf 99517145063587)) (node (lf 12175256455500754599946) (lf 7010456384819777716246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 811059) (lf 8486258964412544385052)))) (node (node (node (node (lf 1204363) (lf 8486511165991677591580) (lf 1204363) (lf 1204363)) (node (lf 783718705347707014) (lf 1103489671851704356) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130305886871749) (lf 8781442895090918227990) (lf 130305886871749) (lf 130305886871749)) (lf 991320)) (node (node (lf 7526974222789667537028) (lf 810742496698466348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693858444) (lf 7453160220494521352200) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002017000365523092) (lf 7305676355290286866468) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211577)) (node (node (lf 12147925125) (lf 9150620987438333214772) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 8191291192222633558024) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034212510) (lf 7969930279830390702118) (lf 15034212510) (lf 15034212510)) (lf 1035922481624170540)) (node (node (lf 1564831) (lf 8855419056655101018196) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 7674728317161321299980) (lf 14161633475) (lf 14161633475)) (node (lf 15906463915) (lf 1044949475913236548) (lf 15906463915) (lf 15906463915)) (lf 116557561380948))) (node (node (node (lf 4630683653) (lf 7822230227550390878248) (lf 4630683653) (lf 4630683653)) (node (lf 97318121824421) (lf 1103496269324222506) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465223) (lf 7674737329858134196246) (lf 5436465223) (lf 5436465223)) (lf 3162371)) (node (node (lf 1433739) (lf 1035922479141011500) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 7969732104954111623176) (lf 12819226795) (lf 12819226795)) (node (lf 6510288981) (lf 7453367401470543560740) (lf 6510288981) (lf 6510288981)) (lf 3219847)) (node (node (lf 14563860617) (lf 9150593969139103825978) (lf 14563860617) (lf 14563860617)) (node (lf 991273) (lf 7969660049559096819724) (lf 991273) (lf 991273)) (node (lf 1859683) (lf 7674755355251759988778) (lf 1859683) (lf 1859683)) (lf 1008905281906409524)) (node (node (lf 12953297041) (lf 1117019159478976598) (lf 12953297041) (lf 12953297041)) (node (lf 116561454579844) (lf 6493929535256949604372) (lf 116561454579844) (lf 116561454579844)) (lf 7584211047) (lf 126452897726550))) (node (node (node (lf 1237127) (lf 864783493203755048) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 134705745264708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123709085556881) (lf 1044926383350136858) (lf 123709085556881) (lf 123709085556881)) (lf 3211535)) (node (node (lf 1187977) (lf 7822284277342989189172) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 7231916385199915925512) (lf 106114751783085) (lf 106114751783085)) (node (lf 423388398255423514) (lf 7231916401692590342182) (lf 423388398255423514) (lf 423388398255423514)) (lf 981870490002604060)) (node (node (lf 120407060603027) (lf 1080969471202082880) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 7453178237092054122508) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 60480052543526) (lf 7674737344151785357360) (lf 60480052543526) (lf 60480052543526)) (lf 1008908580441292858)) (node (node (lf 12013854883) (lf 1103478674856214536) (lf 12013854883) (lf 12013854883)) (node (lf 4765294601) (lf 7674728321559367811092) (lf 4765294601) (lf 4765294601)) (lf 132507192074417) (lf 1117015860944044043))) (node (node (node (lf 1663115) (lf 981877083784003624) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 5460866824533992112136) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 7969903251635556663322) (lf 14295916691) (lf 14295916691)) (lf 3195173)) (node (node (lf 14161240211) (lf 8486457135990288580660) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 7453367386077380771848) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832804045) (lf 7453367402570055188518) (lf 14832804045) (lf 14832804045)) (lf 1080956278874701864)) (node (node (lf 14832345243) (lf 981896874993303628) (lf 14832345243) (lf 14832345243)) (node (lf 4362592305) (lf 8191120057635816423436) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266394310) (lf 7453376422963449479230) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1116998268757737483)) (node (node (lf 99517145063557) (lf 1103500665357533196) (lf 99517145063557) (lf 99517145063557)) (node (lf 14698504387) (lf 7305649325995941199894) (lf 14698504387) (lf 14698504387)) (lf 2007267) (lf 9150395794262824747036))))) (node (node (node (node (node (lf 286725) (lf 954848888681562140) (lf 286725) (lf 286725)) (node (lf 810740302977712260) (lf 1103496267847827476) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 7453232285785140805654) (lf 42336231399437) (lf 42336231399437)) (lf 2023603)) (node (node (lf 81000834017446539126980612) (lf 8265123222106065813544) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 7305541231908302716936) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 8781650062872800903194) (lf 48933972254741) (lf 48933972254741)) (lf 3309863)) (node (node (lf 46732801187861) (lf 1035926877187522612) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 7453376393276635529224) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 7453376409769309945894) (lf 53332690034775) (lf 53332690034775)) (lf 837764092583575563)) (node (node (lf 121506572181645) (lf 9150566957436944203852) (lf 121506572181645) (lf 121506572181645)) (node (lf 4765294659) (lf 7674638245168773726220) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 7674755366246876266558) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981896874993221643))) (node (node (node (lf 1597603) (lf 6641602578033813061672) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1103478676869480486) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 7969849206241004863510) (lf 121510062301325) (lf 121510062301325)) (lf 1121531563521933528)) (node (node (lf 253969) (lf 864785692227010604) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8781325793804024987656) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 7453277329477995986980) (lf 48934106488855) (lf 48934106488855)) (lf 3162443)) (node (node (lf 117110136348821) (lf 8486367067296275890234) (lf 117110136348821) (lf 117110136348821)) (node (lf 417831) (lf 5534689831825006821388) (lf 417831) (lf 417831)) (node (lf 6510329936) (lf 1044957170481479718) (lf 6510329936) (lf 6510329936)) (lf 837768490630152203)) (node (node (lf 12819095703) (lf 8855473099850629562452) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 8781541968785162420236) (lf 46734412128323) (lf 46734412128323)) (node (lf 130857723248810) (lf 1044949476047454278) (lf 130857723248810) (lf 130857723248810)) (lf 1035944471588290644))) (node (node (node (lf 10000375941) (lf 8855247895680004816936) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 1103496269726875696) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 7969903249436533407766) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 1187857) (lf 9150566939844758159404) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 7010510420318724866056) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 8191246171619522560036) (lf 15101272277) (lf 15101272277)) (lf 810733698323546123)) (node (node (lf 118757323341960) (lf 8486421113790339317824) (lf 118757323341960) (lf 118757323341960)) (node (lf 32439015923739) (lf 6124994649384040972300) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 7969930282029413957674) (lf 15504007331) (lf 15504007331)) (lf 1116991672695062580)) (node (node (lf 1008911880251736208) (lf 9150621008329054142554) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 6912860231) (lf 7010510426915794632724) (lf 6912860231) (lf 6912860231)) (lf 16040911023) (lf 1008926169741606923))) (node (node (node (lf 11342520453) (lf 9150449844055423057960) (lf 11342520453) (lf 11342520453)) (node (lf 102815948431523) (lf 134705745281094) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080987069898653840) (lf 8781415875692177211418) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3195157)) (node (node (lf 14027202705) (lf 8855301945472603127860) (lf 14027202705) (lf 14027202705)) (node (lf 97318390276241) (lf 8191147077034557440008) (lf 97318390276241) (lf 97318390276241)) (node (lf 999920078253867162) (lf 8191147093527231856678) (lf 999920078253867162) (lf 999920078253867162)) (lf 1116978478823964700)) (node (node (lf 8043492070650799079562) (lf 9150566950839874437184) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592287) (lf 7305649320498383061004) (lf 4362592287) (lf 4362592287)) (node (lf 135805726957799) (lf 8781560002974881234992) (lf 135805726957799) (lf 135805726957799)) (lf 1116994970222805003)) (node (node (lf 1351717) (lf 1103496267042521096) (lf 1351717) (lf 1351717)) (node (lf 5436383241) (lf 7969903248337021779988) (lf 5436383241) (lf 5436383241)) (lf 132506789224625) (lf 1117019160754192486)))) (node (node (node (node (lf 1138821) (lf 1008892084881113116) (lf 1138821) (lf 1138821)) (node (lf 6912548903) (lf 1103492969447112726) (lf 6912548903) (lf 6912548903)) (node (lf 43985633099788) (lf 8781397859094644441110) (lf 43985633099788) (lf 43985633099788)) (lf 1108019663920054450)) (node (node (lf 95118293082253) (lf 8855446054063609479208) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577765) (lf 6124985639985762959368) (lf 130304007577765) (lf 130304007577765)) (node (lf 48384216432660) (lf 7305658340891777351716) (lf 48384216432660) (lf 48384216432660)) (lf 3244331)) (node (node (lf 12147925139) (lf 8486484157588052852788) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 1044943974328483848) (lf 12148170899) (lf 12148170899)) (node (lf 52232909938767) (lf 1044943976341749798) (lf 52232909938767) (lf 52232909938767)) (lf 954857688331354156)) (node (node (lf 4228112411) (lf 981901273039814740) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 7453340366678639755276) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803241) (lf 1044953873557159998) (lf 136905372803241) (lf 136905372803241)) (lf 1035940071326973963))) (node (node (node (lf 1409359877) (lf 774711500656181288) (lf 1409359877) (lf 1409359877)) (node (lf 3288670247) (lf 1103496269055787046) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 7305793441184017317910) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941725)) (node (node (lf 647215) (lf 9150503889449974857772) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 7674539163777948139528) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 1044931881579446308) (lf 1777753) (lf 1777753)) (lf 3342673)) (node (node (lf 10256777031044682629126) (lf 954865381355978810) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 319511) (lf 6272559594774731063308) (lf 319511) (lf 319511)) (node (lf 15101321433) (lf 7969786166841337839658) (lf 15101321433) (lf 15101321433)) (lf 918833289358835764)) (node (node (lf 12953313437) (lf 1035947767908483158) (lf 12953313437) (lf 12953313437)) (node (lf 696389) (lf 1044946173620207628) (lf 696389) (lf 696389)) (node (lf 1974509) (lf 8191327260602071187536) (lf 1974509) (lf 1974509)) (lf 1117009265149542484))) (node (node (node (lf 13221666949) (lf 8043618178033072422952) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 1103490773108179006) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434573) (lf 1044949472826228758) (lf 62127843434573) (lf 62127843434573)) (lf 3293449)) (node (node (lf 3288473609) (lf 9150620983040286703660) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446953) (lf 7674593206973476683784) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794139) (lf 8781559996377811468324) (lf 1794139) (lf 1794139)) (lf 918820090991050763)) (node (node (lf 32437673615379) (lf 8265096213702441074752) (lf 32437673615379) (lf 32437673615379)) (node (lf 32438948806682) (lf 7305586270103599759372) (lf 32438948806682) (lf 32438948806682)) (node (lf 802884) (lf 7969849220534656024624) (lf 802884) (lf 802884)) (lf 918836583665713163)) (node (node (lf 2886000675) (lf 9150666050922397696102) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 7453277320681902964756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7584202832) (lf 1117012563684425818))) (node (node (node (lf 106507) (lf 9150503887250951602216) (lf 106507) (lf 106507)) (node (lf 12550791339) (lf 1103503968455868496) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 7231979445490303877146) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 1812127763) (lf 8265060178308352278580) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 7305766411889671651336) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305051) (lf 7453340380972290916390) (lf 15101305051) (lf 15101305051)) (lf 837761898996252712)) (node (node (lf 15944730714125) (lf 9150620994035402981440) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 7453232280287582666764) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805324288167) (lf 1044957171152568368) (lf 135805324288167) (lf 135805324288167)) (lf 105562176667712)) (node (node (lf 3557138469) (lf 1103512759717183496) (lf 3557138469) (lf 3557138469)) (node (lf 1663051) (lf 1044957169273520148) (lf 1663051) (lf 1663051)) (lf 1085498367650955440) (lf 756690505076899868)))) (node (node (node (node (lf 1204359) (lf 8265123215508996046876) (lf 1204359) (lf 1204359)) (node (lf 127004935774371) (lf 1103492969715548186) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301387) (lf 7453277321781414592534) (lf 121510062301387) (lf 121510062301387)) (lf 16712130791)) (node (node (lf 112711552835717) (lf 9150666016837537234984) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907620) (lf 7010438362724686807048) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406084) (lf 8191102056431446442020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211569)) (node (node (lf 117110136283283) (lf 8855446060660679245876) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8191264170624869285896) (lf 1482805) (lf 1482805)) (node (lf 15034212570) (lf 8191264187117543702566) (lf 15034212570) (lf 15034212570)) (lf 1008900883859898412)) (node (node (lf 6375858207) (lf 1117009263874195540) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1044939576550342668) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093864) (lf 1044943978355015748) (lf 136355080093864) (lf 136355080093864)) (lf 1117004867103031372))) (node (node (node (lf 2483134469) (lf 9150359772062875484200) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 1103489672254357546) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 8191237156723686408214) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 901182)) (node (node (lf 1302673) (lf 8855392013067104190508) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 7305649318299359805448) (lf 12819243183) (lf 12819243183)) (node (lf 6510288983) (lf 7969849213937586257956) (lf 6510288983) (lf 6510288983)) (lf 3342703)) (node (node (lf 14563860629) (lf 1116994970223034426) (lf 14563860629) (lf 14563860629)) (node (lf 991285) (lf 7305577262904345001996) (lf 991285) (lf 991285)) (node (lf 15101305041) (lf 7453367404769078444074) (lf 15101305041) (lf 15101305041)) (lf 98965375336500)) (node (node (lf 1286289) (lf 1080987063388209238) (lf 1286289) (lf 1286289)) (node (lf 116561924366530) (lf 8781650055176219508748) (lf 116561924366530) (lf 116561924366530)) (node (lf 16175177901) (lf 8781650092559614853200) (lf 16175177901) (lf 16175177901)) (lf 123154362794070))) (node (node (node (lf 319495) (lf 9150422822457658785832) (lf 319495) (lf 319495)) (node (lf 1044931881915957384) (lf 1103496271069052996) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7584096337) (lf 7010510430214329516058) (lf 7584096337) (lf 7584096337)) (lf 3293453)) (node (node (lf 1187981) (lf 8264979113515059462196) (lf 1187981) (lf 1187981)) (node (lf 91882494649641645491191824) (lf 7453250292487068925960) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 51683154083866) (lf 1044957170347261988) (lf 51683154083866) (lf 51683154083866)) (lf 85770967367708)) (node (node (lf 87421711769747) (lf 981890277923536960) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454618) (lf 6272586616372495335436) (lf 104466155454618) (lf 104466155454618)) (node (lf 1892455) (lf 7674728336952530599984) (lf 1892455) (lf 1892455)) (lf 102263910219834)) (node (node (lf 12013838499) (lf 1103472077786349576) (lf 12013838499) (lf 12013838499)) (node (lf 126457193447558) (lf 8191210134026410508308) (lf 126457193447558) (lf 126457193447558)) (lf 132507192107241) (lf 1080987064931844192))) (node (node (node (lf 1155211) (lf 8486457129393218813992) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 134705745428568) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 7453367395972985421850) (lf 6107586627) (lf 6107586627)) (lf 3277083)) (node (node (lf 12013723795) (lf 954862082821095476) (lf 12013723795) (lf 12013723795)) (node (lf 7084346957107568115856) (lf 1044939576281907208) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101305045) (lf 1044939578295173158) (lf 15101305045) (lf 15101305045)) (lf 1035920282332479528)) (node (node (lf 1946320908) (lf 8486457149184428113996) (lf 1946320908) (lf 1946320908)) (node (lf 105565935485086) (lf 7305676342096147333132) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805726941383) (lf 7969876249829001691198) (lf 135805726941383) (lf 135805726941383)) (lf 1035933476472012864)) (node (node (lf 99517413499043) (lf 1103489670241091596) (lf 99517413499043) (lf 99517413499043)) (node (lf 120410282221763) (lf 7453178242589612261398) (lf 120410282221763) (lf 120410282221763)) (lf 679987) (lf 9150341751067296202780)))) (node (node (node (node (lf 1335435) (lf 8855446047466539712540) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1103490771363348516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 7231979443291280621590) (lf 112713566560397) (lf 112713566560397)) (lf 136905775456473)) (node (node (lf 7527046280383705464964) (lf 8264952087519248678956) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 7674521149379438624776) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 7453250307880231714852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3277113)) (node (node (lf 14295408773) (lf 9150666023434607001652) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751396) (lf 1044949471886704648) (lf 134152566751396) (lf 134152566751396)) (node (lf 14967062686) (lf 8191291208715307974694) (lf 14967062686) (lf 14967062686)) (lf 1080958476085461003)) (node (node (lf 1826975) (lf 9150566961834990714964) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 7969876222341210996748) (lf 15235375299) (lf 15235375299)) (node (lf 16040878283) (lf 8191327254005001420868) (lf 16040878283) (lf 16040878283)) (lf 981901273039798283))) (node (node (node (lf 9463472261) (lf 810740297675210792) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 1103500667370799146) (lf 92919941079177) (lf 92919941079177)) (node (lf 6376005711) (lf 7969885235038023893014) (lf 6376005711) (lf 6376005711)) (lf 3195139)) (node (node (lf 1302663) (lf 1080958476085805100) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 8191093033839028895752) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 7674728330355460833316) (lf 66526963769429) (lf 66526963769429)) (lf 102263909990407)) (node (node (lf 1220745) (lf 9150620990736868098106) (lf 1220745) (lf 1220745)) (node (lf 8120705077) (lf 8191020978444014092300) (lf 8120705077) (lf 8120705077)) (node (lf 843875) (lf 7969903260431649685546) (lf 843875) (lf 843875)) (lf 1035926879402246196)) (node (node (lf 15101075613) (lf 1117024657037197398) (lf 15101075613) (lf 15101075613)) (node (lf 954875284410613892) (lf 7010438369321756573716) (lf 954875284410613892) (lf 954875284410613892)) (lf 13503521126143398363182) (lf 126450683002891))) (node (node (node (lf 1368199) (lf 8043645199630836695080) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833034) (lf 1103512763743715396) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 132505178579089) (lf 7010528444612839030810) (lf 132505178579089) (lf 132505178579089)) (lf 3244303)) (node (node (lf 11879456905) (lf 864790090273521716) (lf 11879456905) (lf 11879456905)) (node (lf 132503030849709) (lf 7305703361494888349704) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510733373595) (lf 7305703377987562766374) (lf 121510733373595) (lf 121510733373595)) (lf 1008892084880637963)) (node (node (lf 120409073885339) (lf 1116998268757917760) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 7674539165976971395084) (lf 1564735) (lf 1564735)) (node (lf 56631426072614) (lf 7969885249331675054128) (lf 56631426072614) (lf 56631426072614)) (lf 1035930178205564986)) (node (node (lf 15235080355) (lf 1103486371437723656) (lf 15235080355) (lf 15235080355)) (node (lf 5973352519) (lf 7969876226739257507860) (lf 5973352519) (lf 5973352519)) (lf 132507191877809) (lf 1117015862219309152))) (node (node (node (lf 1155085) (lf 1008898681950879784) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 5534653800828964536328) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569923) (lf 1044946174559731738) (lf 14698569923) (lf 14698569923)) (lf 3227941)) (node (node (lf 7748434236364146507923) (lf 8855392017465150701620) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497287824) (lf 7674728314962298044424) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832803997) (lf 7674728331454972461094) (lf 14832803997) (lf 14832803997)) (lf 1116985075625295912)) (node (node (lf 121506572230805) (lf 1035940071327055948) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362584112) (lf 8781415867995595816972) (lf 4362584112) (lf 4362584112)) (node (lf 9076870068535266394278) (lf 7674737351848366751806) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954875280248963148)) (node (node (lf 99517413499013) (lf 134705744805900) (lf 99517413499013) (lf 99517413499013)) (node (lf 981896882577490058) (lf 7453223278585886048278) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007251) (lf 8265006121918684200988))))) (node (node (node (node (node (lf 286739) (lf 8265096193911231774748) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 1103500665894404116) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388872717) (lf 7969741119849947774998) (lf 44535388872717) (lf 44535388872717)) (lf 1859795)) (node (node (lf 81000834017453136196747268) (lf 8855419032465845207080) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 7453115184498247565320) (lf 97318390292621) (lf 97318390292621)) (node (lf 48384216547396) (lf 6494001601647080685604) (lf 48384216547396) (lf 48384216547396)) (lf 3326247)) (node (node (lf 10182836931262867980292) (lf 1080962874132316212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 483379) (lf 7674737322161552801800) (lf 483379) (lf 483379)) (node (lf 6510338139) (lf 7674737338654227218470) (lf 6510338139) (lf 6510338139)) (lf 837764098019508268)) (node (node (lf 990878240020267148) (lf 9150593979034708475980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033730115) (lf 7969786150348663422988) (lf 5033730115) (lf 5033730115)) (node (lf 136905372803303) (lf 7969930293024530235454) (lf 136905372803303) (lf 136905372803303)) (lf 981896878281670732))) (node (node (node (lf 7158066364012550996100) (lf 7084324435803647606824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 1103489671985922086) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 8191210135125922136086) (lf 130306155323533) (lf 130306155323533)) (lf 136905574121688)) (node (node (lf 385041) (lf 8043645201829859950636) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 6125012661583527231496) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 7674638258362913259556) (lf 52232641372183) (lf 52232641372183)) (lf 3195211)) (node (node (lf 117110136283269) (lf 9150449853951027707962) (lf 117110136283269) (lf 117110136283269)) (node (lf 417815) (lf 5682263784414951669772) (lf 417815) (lf 417815)) (node (lf 6510280784) (lf 7010555475006696325162) (lf 6510280784) (lf 6510280784)) (lf 837768496066019380)) (node (node (lf 14966579351) (lf 9150621005030519259220) (lf 14966579351) (lf 14966579351)) (node (lf 5704818755) (lf 7674755338759085572108) (lf 5704818755) (lf 5704818755)) (node (lf 130857723052202) (lf 8191327255104513048646) (lf 130857723052202) (lf 130857723052202)) (lf 1035944469373550603))) (node (node (node (lf 11074117765) (lf 9150395800859894513704) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 1103500667773452336) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 1044946174291296278) (lf 7449731143) (lf 7449731143)) (lf 3211529)) (node (node (lf 1140957193) (lf 8486511174787770613804) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 7231871349203642138632) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885013) (lf 7674755351953225105444) (lf 16711885013) (lf 16711885013)) (lf 810733704162213916)) (node (node (lf 1269787) (lf 9150503900445091135552) (lf 1269787) (lf 1269787)) (node (lf 34088820293674) (lf 6272568601973985820684) (lf 34088820293674) (lf 34088820293674)) (node (lf 1859779) (lf 1044953872214982698) (lf 1859779) (lf 1859779)) (lf 1116991671687872523)) (node (node (lf 1335331) (lf 9150666044325327929434) (lf 1335331) (lf 1335331)) (node (lf 6912925767) (lf 7453232284685629177876) (lf 6912925767) (lf 6912925767)) (lf 131957436235950) (lf 1008926172627337306))) (node (node (node (lf 11342585993) (lf 7822338313941447966760) (lf 11342585993) (lf 11342585993)) (node (lf 11611234467) (lf 1103512763877933126) (lf 11611234467) (lf 11611234467)) (node (lf 131956429430928) (lf 7453277323980437848090) (lf 131956429430928) (lf 131956429430928)) (lf 3227925)) (node (node (lf 1204243) (lf 9150449850652492824628) (lf 1204243) (lf 1204243)) (node (lf 132503030833321) (lf 1044931879700398088) (lf 132503030833321) (lf 132503030833321)) (node (lf 999920078253801626) (lf 1044931881713664038) (lf 999920078253801626) (lf 999920078253801626)) (lf 774711504212951080)) (node (node (lf 8043618171440365453450) (lf 8486511185782886891584) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 7969732107153134878732) (lf 516155) (lf 516155)) (node (lf 131407277777095) (lf 7969930285327948841008) (lf 131407277777095) (lf 131407277777095)) (lf 1116994971498381370)) (node (node (lf 3020202019) (lf 1103500665089097736) (lf 3020202019) (lf 3020202019)) (node (lf 5973254153) (lf 7969930269934786052116) (lf 5973254153) (lf 5973254153)) (lf 1085498367919587536) (lf 1117024658043895920)))) (node (node (node (node (lf 1204357) (lf 1035913683047989276) (lf 1204357) (lf 1204357)) (node (lf 6912532515) (lf 1103496267982045206) (lf 6912532515) (lf 6912532515)) (node (lf 42336164282380) (lf 7453250300183650320406) (lf 42336164282380) (lf 42336164282380)) (lf 2040053)) (node (node (lf 112711552868493) (lf 9150593959243499175976) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 7305577260705321746440) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237843) (lf 7453232293481722200100) (lf 121510599237843) (lf 121510599237843)) (lf 3260715)) (node (node (lf 14295408787) (lf 8855419039062914973748) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 8781541966586139164680) (lf 12550824099) (lf 12550824099)) (node (lf 6376087639) (lf 8781541983078813581350) (lf 6376087639) (lf 6376087639)) (lf 94567328825388)) (node (node (lf 6375596059) (lf 1008922871206690900) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 7674701295563557027852) (lf 13624713411) (lf 13624713411)) (node (lf 136355549880550) (lf 8781650082664010203198) (lf 136355549880550) (lf 136355549880550)) (lf 1080976068271767563))) (node (node (node (lf 2483101701) (lf 8043555127638289121320) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 1103500667102363686) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 7453367393773962166294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16376496348)) (node (node (lf 81605370723245044590002182) (lf 954857684774584364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 6125057697579801018376) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348821) (lf 7231979450987862016036) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 86871553228934) (lf 8043735281518988918842) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228177943) (lf 6493920523659648335884) (lf 4228177943) (lf 4228177943)) (node (lf 15101321425) (lf 7453340383171314171946) (lf 15101321425) (lf 15101321425)) (lf 954862082686615563)) (node (node (lf 1581215) (lf 1080983764853276758) (lf 1581215) (lf 1581215)) (node (lf 5704884293) (lf 8781559983183671934988) (lf 5704884293) (lf 5704884293)) (node (lf 1941709) (lf 1044953874765119568) (lf 1941709) (lf 1941709)) (lf 119855827861590))) (node (node (node (lf 13221798021) (lf 8264979106917989695528) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 1103492972131467326) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6510223437) (lf 8191327228716233981974) (lf 6510223437) (lf 6510223437)) (lf 3178765)) (node (node (lf 5435957257) (lf 9150666019036560490540) (lf 5435957257) (lf 5435957257)) (node (lf 91880723694654925561987088) (lf 7969741112153366380552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 7969930278730879074340) (lf 52232909840411) (lf 52232909840411)) (lf 918820095219302428)) (node (node (lf 85231410240267290920763402) (lf 8486457142587358347328) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 7453160222693544607756) (lf 105015911276699) (lf 105015911276699)) (node (lf 802852) (lf 1044939578966261808) (lf 802852) (lf 802852)) (lf 918836587893719098)) (node (node (lf 6644129827) (lf 1103458883646619656) (lf 6644129827) (lf 6644129827)) (node (lf 13356253318) (lf 7231979442191768993812) (lf 13356253318) (lf 13356253318)) (lf 7584202800) (lf 1035951068658057312))) (node (node (node (lf 221195) (lf 954855485751328808) (lf 221195) (lf 221195)) (node (lf 12550758563) (lf 134705745363024) (lf 12550758563) (lf 12550758563)) (node (lf 5704933443) (lf 7453340374375221149722) (lf 5704933443) (lf 5704933443)) (lf 3162395)) (node (node (lf 10134659219) (lf 8486421107193269551156) (lf 10134659219) (lf 10134659219)) (node (lf 106114751733905) (lf 7453340364479616499720) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853205) (lf 7674701309857208188966) (lf 14832853205) (lf 14832853205)) (lf 954855489039663144)) (node (node (lf 1946370068) (lf 9150666030031676768320) (lf 1946370068) (lf 1946370068)) (node (lf 105565935583406) (lf 8191102043237306908684) (lf 105565935583406) (lf 105565935583406)) (node (lf 128108608413863) (lf 7305793463174249873470) (lf 128108608413863) (lf 128108608413863)) (lf 105558888153099)) (node (node (lf 88253503491431971867082756) (lf 1103463281961631756) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 6051225692985136201750) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1085497268139327664) (lf 8043537106642709839900)))) (node (node (node (node (lf 1335431) (lf 8486484144393913319452) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 1103473179177041956) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323595) (lf 8191147084731138834454) (lf 130306155323595) (lf 130306155323595)) (lf 16645021926)) (node (node (lf 112711552966797) (lf 7084360466799689891884) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907596) (lf 7231799291609604079624) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002018649834406036) (lf 1044926384021225508) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244337)) (node (node (lf 12147990677) (lf 9150593965840568942644) (lf 12147990677) (lf 12147990677)) (node (lf 3557072917) (lf 8781559980984648679432) (lf 3557072917) (lf 3557072917)) (node (lf 123160269373598) (lf 1044946175365038118) (lf 123160269373598) (lf 123160269373598)) (lf 1035922481355735084)) (node (node (lf 1302683) (lf 8265123246295321624660) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 7305793435686459179020) (lf 14161600707) (lf 14161600707)) (node (lf 136355549880488) (lf 7969930296323065118788) (lf 136355549880488) (lf 136355549880488)) (lf 116557292945492))) (node (node (node (lf 4630618117) (lf 7084360464600666636328) (lf 4630618117) (lf 4630618117)) (node (lf 2751766537) (lf 1103490771766001706) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898083468) (lf 1044942875756363798) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 770110)) (node (node (lf 1433745) (lf 9150539918246993887276) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 7453223270889304653832) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 1044939578160955428) (lf 66526963769431) (lf 66526963769431)) (lf 3252619)) (node (node (lf 1237129) (lf 8486511182484352008250) (lf 1237129) (lf 1237129)) (node (lf 532521) (lf 7453151215494289850380) (lf 532521) (lf 532521)) (node (lf 15101272273) (lf 7674728333653995716650) (lf 15101272273) (lf 15101272273)) (lf 981883680853491723)) (node (node (lf 1581213) (lf 1117015860944044118) (lf 1581213) (lf 1581213)) (node (lf 954875284410613892) (lf 6124994653782087483412) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906480301) (lf 1071984269159415896) (lf 15906480301) (lf 15906480301)) (lf 123151745466379))) (node (node (node (lf 581639) (lf 7527136365566029725736) (lf 581639) (lf 581639)) (node (lf 1044931881915941000) (lf 1103500669115629636) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 101553901350691461298487312) (lf 7453232287984164061210) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3326221)) (node (node (lf 11879456909) (lf 9150422829054728552500) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491159056) (lf 7674611221371986198536) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 51683154018330) (lf 7453250308979743342630) (lf 51683154018330) (lf 51683154018330)) (lf 85767678558219)) (node (node (lf 102815008792731) (lf 1008911876090413120) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155389082) (lf 7010456379322219577356) (lf 104466155389082) (lf 104466155389082)) (node (lf 61029808136231) (lf 7969876242132420296752) (lf 61029808136231) (lf 61029808136231)) (lf 981886979388424203)) (node (node (lf 15235063971) (lf 1103473177297993736) (lf 15235063971) (lf 15235063971)) (node (lf 5436399685) (lf 7305793440084505690132) (lf 5436399685) (lf 5436399685)) (lf 132507192107185) (lf 1080987065200279648))) (node (node (node (lf 1269899) (lf 8855392010868080934952) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1103512765085892696) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 7453376403172240179226) (lf 14698586323) (lf 14698586323)) (lf 3293467)) (node (node (lf 14161207443) (lf 8043735278220454035508) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320616) (lf 8781505937789120135176) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101305037) (lf 8781505954281794551846) (lf 15101305037) (lf 15101305037)) (lf 1035920282600914984)) (node (node (lf 10537361557) (lf 8855392030659290234956) (lf 10537361557) (lf 10537361557)) (node (lf 105015844126878) (lf 7453250294686092181516) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407143297191) (lf 1044942878440718398) (lf 131407143297191) (lf 131407143297191)) (lf 1080969471201902603)) (node (node (lf 99517413531813) (lf 1103490769752735756) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980291) (lf 8191048005539336503318) (lf 13758980291) (lf 13758980291)) (lf 6577340466) (lf 9150359765465805717532)))) (node (node (node (node (lf 1597579) (lf 9150593952646429409308) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 1103496268921569316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301381) (lf 7305766419586253045782) (lf 121510062301381) (lf 121510062301381)) (lf 1121531563521933528)) (node (node (lf 7527046286980976582794) (lf 8486313016404165951532) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719403) (lf 7969669054559328321544) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 7969759141945038684196) (lf 48934106587159) (lf 48934106587159)) (lf 3309881)) (node (node (lf 14295670933) (lf 7822284280641524072506) (lf 14295670933) (lf 14295670933)) (node (lf 134152566751380) (lf 8191327221019652587528) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 1044949473899970598) (lf 1843297) (lf 1843297)) (lf 1080958477897957420)) (node (node (lf 10671579287) (lf 8486511196778003169364) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 7453376395475658784780) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040681643) (lf 1044953873959813188) (lf 16040681643) (lf 16040681643)) (lf 981901276328181844))) (node (node (node (lf 10000343173) (lf 8043591156435308150824) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 1103489672657010736) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449747535) (lf 8191246163922941165590) (lf 7449747535) (lf 7449747535)) (lf 3227907)) (node (node (lf 1433735) (lf 1116987273641639980) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 1044925282630533128) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 7969876235535350530084) (lf 8120901717) (lf 8120901717)) (lf 126452897726475)) (node (node (lf 1777813) (lf 9150666026733141884986) (lf 1777813) (lf 1777813)) (node (lf 1405189058732654632) (lf 1044916486805815308) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 6913024067) (lf 8191264189316566958122) (lf 6913024067) (lf 6913024067)) (lf 1035926877187244043)) (node (node (lf 1581201) (lf 8486511200076538052698) (lf 1581201) (lf 1581201)) (node (lf 116561924366468) (lf 7453160227091591118868) (lf 116561924366468) (lf 116561924366468)) (lf 16175194343) (lf 131950455947350))) (node (node (node (lf 1630343) (lf 8265006128515753967656) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 1103496271203270726) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131956429430988) (lf 7453250302382673575962) (lf 131956429430988) (lf 131956429430988)) (lf 3293455)) (node (node (lf 14026940553) (lf 8043645206227906461748) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783081) (lf 7453277314084833198088) (lf 106114751783081) (lf 106114751783081)) (node (lf 122610245001371) (lf 7453277330577507614758) (lf 122610245001371) (lf 122610245001371)) (lf 1008892087766876188)) (node (node (lf 120409073901723) (lf 8265123235300205346880) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592315) (lf 8191048000041778364428) (lf 4362592315) (lf 4362592315)) (node (lf 495452590436827174) (lf 8191246178216592326704) (lf 495452590436827174) (lf 495452590436827174)) (lf 1080966172666970123)) (node (node (lf 12013887651) (lf 1103489669972656136) (lf 12013887651) (lf 12013887651)) (node (lf 5436399625) (lf 7453376399873705295892) (lf 5436399625) (lf 5436399625)) (lf 132507057856721) (lf 1080990363466727526))) (node (node (node (lf 42334217805837) (lf 1035920280117755944) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309580) (lf 6124949611188743929864) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698569875) (lf 8191291202118238208026) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 8855301943827363070096) (lf 7969876220142187741192) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832738461) (lf 7969876236634862157862) (lf 14832738461) (lf 14832738461)) (lf 1116985074618007563)) (node (node (lf 121506572230797) (lf 1080976068271849548) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575601) (lf 7010555458514021908492) (lf 12953575601) (lf 12953575601)) (node (lf 8781695141208057757862) (lf 7969885257028256448574) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 954875280517398604)) (node (node (lf 6641602578041397330052) (lf 1103489670777962516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1679437) (lf 1044925283570057238) (lf 1679437) (lf 1679437)) (lf 2007219) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150539909450900865052) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502202318980) (lf 1103489670912180246) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 43985633099844) (lf 8191102048734865047574) (lf 43985633099844) (lf 43985633099844)) (lf 1859763)) (node (node (lf 95117487743109) (lf 9150566937645734903848) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 7674476113383164837896) (lf 95119232770189) (lf 95119232770189)) (node (lf 48384216547348) (lf 7010510435711887654948) (lf 48384216547348) (lf 48384216547348)) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 1116991671688151092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550840499) (lf 7969885227341442498568) (lf 12550840499) (lf 12550840499)) (node (lf 6510338135) (lf 7969885243834116915238) (lf 6510338135) (lf 6510338135)) (lf 918828887084204043)) (node (node (lf 1302559) (lf 9150621000632472748108) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 7231979437793722482700) (lf 5033746499) (lf 5033746499)) (node (lf 132506789404841) (lf 1044949475510583358) (lf 132506789404841) (lf 132506789404841)) (lf 1008918473160097803))) (node (node (node (lf 1089541) (lf 7527046293573482151976) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1103490771497566246) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1044939577221431318) (lf 121509793800333) (lf 121509793800333)) (lf 2007277)) (node (node (lf 647185) (lf 9150449846254446313516) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 7305604282303086018568) (lf 4228243499) (lf 4228243499)) (node (lf 423386749323591750) (lf 7969786163542802956324) (lf 423386749323591750) (lf 423386749323591750)) (lf 3244363)) (node (node (lf 7822230220957683957892) (lf 7822338323837052616762) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516135) (lf 6051198665889813790732) (lf 516135) (lf 516135)) (node (lf 15101321437) (lf 7305703380186586021930) (lf 15101321437) (lf 15101321437)) (lf 864790093561856052)) (node (node (lf 14966841503) (lf 9150666041026793046100) (lf 14966841503) (lf 14966841503)) (node (lf 5704884293) (lf 7969903243938975268876) (lf 5704884293) (lf 5704884293)) (node (lf 129757540335786) (lf 1044953874094030918) (lf 129757540335786) (lf 129757540335786)) (lf 1117009264881107028))) (node (node (node (lf 13221601413) (lf 7084387486198430908456) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 134705745100848) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 7969930271034297679894) (lf 7449862223) (lf 7449862223)) (lf 3227913)) (node (node (lf 3288473613) (lf 9150593961442522431532) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 7305658325498614562824) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711950553) (lf 7969903257133114802212) (lf 16711950553) (lf 16711950553)) (lf 837755301926486044)) (node (node (lf 32437673631771) (lf 954868679890862144) (lf 32437673631771) (lf 32437673631771)) (node (lf 34088820293658) (lf 7010438364923710062604) (lf 34088820293658) (lf 34088820293658)) (node (lf 1859747) (lf 7231979457584931782704) (lf 1859747) (lf 1859747)) (lf 1116991672963498036)) (node (node (lf 2617548835) (lf 9150621011627589025888) (lf 2617548835) (lf 2617548835)) (node (lf 56630151012419) (lf 1044926382947483668) (lf 56630151012419) (lf 56630151012419)) (lf 1974385) (lf 1035947767908483083))) (node (node (node (lf 756683911430455428) (lf 918826688732299304) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550774955) (lf 1103496271471706186) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 7674638252865355120666) (lf 1728595) (lf 1728595)) (lf 3162391)) (node (node (lf 1543675923) (lf 7822338320538517733428) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 8781442887394336833544) (lf 106114751766673) (lf 106114751766673)) (node (lf 990912328639266970) (lf 7231979452087373643814) (lf 990912328639266970) (lf 990912328639266970)) (lf 810740301231980584)) (node (node (lf 8043618172539877081226) (lf 8855446067257749012544) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 7010510422517748121612) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407277777063) (lf 1044953872617635888) (lf 131407277777063) (lf 131407277777063)) (lf 918839882200645643)) (node (node (lf 3020234789) (lf 1103503963624030216) (lf 3020234789) (lf 3020234789)) (node (lf 5973352457) (lf 8191327227616722354196) (lf 5973352457) (lf 5973352457)) (lf 1085498367919587504) (lf 1117024657037197323)))) (node (node (node (node (lf 1335429) (lf 1080949679992782876) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1103500666028621846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43985633050636) (lf 7010555464011580047382) (lf 43985633050636) (lf 43985633050636)) (lf 2007253)) (node (node (lf 95118293049477) (lf 8855473075661373751336) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 7453151213295266594824) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 7674593222366639472676) (lf 121510599237829) (lf 121510599237829)) (lf 3309867)) (node (node (lf 99516339626131) (lf 9150566944242804670516) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 7674755336560062316552) (lf 12550824083) (lf 12550824083)) (node (lf 6376054863) (lf 7674755353052736733222) (lf 6376054863) (lf 6376054863)) (lf 981879282806915083)) (node (node (lf 4228112407) (lf 1035944469373567060) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 7969849200743446724620) (lf 14161584323) (lf 14161584323)) (node (lf 1117024664621465768) (lf 7674737355146901635140) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 1117004866834595916))) (node (node (node (lf 4630585349) (lf 8264916056523206393896) (lf 4630585349) (lf 4630585349)) (node (lf 2751782921) (lf 134705745018918) (lf 2751782921) (lf 2751782921)) (node (lf 8707800064226900869260) (lf 7674728322658879438870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449862207)) (node (node (lf 1187979) (lf 8043735273822407524396) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 6493992579054663139336) (lf 11879702699) (lf 11879702699)) (node (lf 5973401685) (lf 7453340379872779288612) (lf 5973401685) (lf 5973401685)) (lf 3162479)) (node (node (lf 1237141) (lf 9150539925943575281722) (lf 1237141) (lf 1237141)) (node (lf 532533) (lf 7010429357724455305228) (lf 532533) (lf 532533)) (node (lf 123709890961617) (lf 7969849217236121141290) (lf 123709890961617) (lf 123709890961617)) (lf 98965106901044)) (node (node (lf 1843359) (lf 1117012562409111638) (lf 1843359) (lf 1843359)) (node (lf 117111747289283) (lf 8191291194421656813580) (lf 117111747289283) (lf 117111747289283)) (node (lf 1941677) (lf 8781623070961850581072) (lf 1941677) (lf 1941677)) (lf 119852807929867))) (node (node (node (lf 73735) (lf 8486340035802906968104) (lf 73735) (lf 73735)) (node (lf 1044931881915957412) (lf 1103500668712976446) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7583965261) (lf 1044953870872805398) (lf 7583965261) (lf 7583965261)) (lf 3195149)) (node (node (lf 5436219409) (lf 837768492509249588) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191848) (lf 8191102041038283653128) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 50033349713947) (lf 8191327236412815376420) (lf 50033349713947) (lf 50033349713947)) (lf 954848888546885643)) (node (node (lf 85232590831888008332066826) (lf 8855392024062220468288) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 8781325796003048243212) (lf 105015911211163) (lf 105015911211163)) (node (lf 6577225764) (lf 7305793455477668479024) (lf 6577225764) (lf 6577225764)) (lf 954865384912748602)) (node (node (lf 11208532131) (lf 1103463281693196296) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 7453340371076686266388) (lf 126457193447558) (lf 126457193447558)) (lf 62129789599792) (lf 1035951066443415563))) (node (node (node (lf 352267) (lf 8043735271623384268840) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 1103512764549021776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933395) (lf 7674701303260138422298) (lf 5704933395) (lf 5704933395)) (lf 3195163)) (node (node (lf 10403094675) (lf 8855355988668131672116) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607913) (lf 7674701293364533772296) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853197) (lf 7969849215037097885734) (lf 14832853197) (lf 14832853197)) (lf 92368037134376)) (node (node (lf 1946370060) (lf 954875276960628812) (lf 1946370060) (lf 1946370060)) (node (lf 105565935583390) (lf 1044926382410612748) (lf 105565935583390) (lf 105565935583390)) (node (lf 131407143526599) (lf 7453367415764194721854) (lf 131407143526599) (lf 131407143526599)) (lf 981890277923356683)) (node (node (lf 95119098552483) (lf 1103466580496564236) (lf 95119098552483) (lf 95119098552483)) (node (lf 12175202411205714526218) (lf 6125012669280108625942) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811091) (lf 8264898035527627112476)))) (node (node (node (node (lf 1597575) (lf 9150566931048665137180) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 1103478676735262756) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 1044931880639922198) (lf 114912724082829) (lf 114912724082829)) (lf 2039929)) (node (node (lf 6346382602072256233604) (lf 7822230229749414133804) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 7305586267904576503816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 7010528450110397169700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3309873)) (node (node (lf 14295474325) (lf 8855473082258443518004) (lf 14295474325) (lf 14295474325)) (node (lf 29140413874196) (lf 7969930263337716285448) (lf 29140413874196) (lf 29140413874196)) (node (lf 123160269373598) (lf 8781559997477323096102) (lf 123160269373598) (lf 123160269373598)) (lf 1035922479140667403)) (node (node (lf 1302679) (lf 8486484175180238897236) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 7453367388276404027404) (lf 15235342531) (lf 15235342531)) (node (lf 16040960203) (lf 8191291225207982391364) (lf 16040960203) (lf 16040960203)) (lf 116554004594699))) (node (node (node (lf 2483200005) (lf 7527082322370501181480) (lf 2483200005) (lf 2483200005)) (node (lf 3288670217) (lf 1103492970789290026) (lf 3288670217) (lf 3288670217)) (node (lf 5436465227) (lf 7453376400973216923670) (lf 5436465227) (lf 5436465227)) (lf 7382745150)) (node (node (lf 1302667) (lf 1008900880974135340) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 7674584199774221926408) (lf 11745452199) (lf 11745452199)) (node (lf 8120901719) (lf 7305793448880598712356) (lf 8120901719) (lf 8120901719)) (lf 3187075)) (node (node (lf 1777815) (lf 8855446063959214129210) (lf 1777815) (lf 1777815)) (node (lf 991297) (lf 7674512144379207122956) (lf 991297) (lf 991297)) (node (lf 1013431976714764496) (lf 7453376411968333201450) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1008905281637974068)) (node (node (lf 1843357) (lf 1080990361923141718) (lf 1843357) (lf 1843357)) (node (lf 112163408068740) (lf 6272568606372032331796) (lf 112163408068740) (lf 112163408068740)) (lf 1957999) (lf 123154631229526))) (node (node (node (lf 1122439) (lf 7822284270745919422504) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 1103503967650562116) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 8191102050933888303130) (lf 132506252353741) (lf 132506252353741)) (lf 3162383)) (node (node (lf 14026940557) (lf 7527136372163099492404) (lf 14026940557) (lf 14026940557)) (node (lf 97318524526761) (lf 7010555456314998652936) (lf 97318524526761) (lf 97318524526761)) (node (lf 50033282596890) (lf 7010555472807673069606) (lf 50033282596890) (lf 50033282596890)) (lf 85771235803164)) (node (node (lf 102814874558611) (lf 1035933474257289280) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 7305604284502109274124) (lf 102816283967642) (lf 102816283967642)) (node (lf 60480052543558) (lf 7453376415266868084784) (lf 60480052543558) (lf 60480052543558)) (lf 981886982677020730)) (node (node (lf 11476983971) (lf 1103475376321282056) (lf 11476983971) (lf 11476983971)) (node (lf 5973270597) (lf 7453367392674450538516) (lf 5973270597) (lf 5973270597)) (lf 132507192074449) (lf 1117015861950873696))) (node (node (node (lf 1400971) (lf 9150539916047970631720) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 134706148212846) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 7674755346455666966554) (lf 14295916739) (lf 14295916739)) (lf 3326235)) (node (node (lf 12013756563) (lf 8265096207105371308084) (lf 12013756563) (lf 12013756563)) (node (lf 8855234388183685070992) (lf 7305793433487435923464) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101304989) (lf 7305793449980110340134) (lf 15101304989) (lf 15101304989)) (lf 1080956278606266408)) (node (node (lf 10537361549) (lf 9150539935839179931724) (lf 10537361549) (lf 10537361549)) (node (lf 1581121) (lf 7969759128750899150860) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 8781532989073698357310) (lf 135805189808295) (lf 135805189808295)) (lf 1116998269764829248)) (node (node (lf 95119098552453) (lf 1103496267310956556) (lf 95119098552453) (lf 95119098552453)) (node (lf 14698520779) (lf 7231862349700968775702) (lf 14698520779) (lf 14698520779)) (lf 2023669) (lf 8264952078723155656732)))) (node (node (node (node (lf 1335443) (lf 9150620974244193681436) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 1103500666968145956) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323589) (lf 7453340372176197894166) (lf 130306155323589) (lf 130306155323589)) (lf 136905708437736)) (node (node (lf 7527046286980775231620) (lf 9150395803058917769260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719399) (lf 8191029983444245594120) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 7010555471708161441828) (lf 52232775721031) (lf 52232775721031)) (lf 3350935)) (node (node (lf 99516339626117) (lf 864793388808405050) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 1044953869933281288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332622901328) (lf 8191327237512327004198) (lf 53332622901328) (lf 53332622901328)) (lf 1116987273641295883)) (node (node (lf 12819095707) (lf 8855446078252865290324) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7969885229540465754124) (lf 1613893) (lf 1613893)) (node (lf 15235375275) (lf 7969930297422576746566) (lf 15235375275) (lf 15235375275)) (lf 1008922873824018516))) (node (node (node (lf 11074084997) (lf 8264952085320225423400) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 1103490772168654896) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302214727) (lf 1044943975268007958) (lf 5302214727) (lf 5302214727)) (lf 3293443)) (node (node (lf 1433759) (lf 8486484153190006341676) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 8781388844198808289288) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 7453376408669798318116) (lf 8120967257) (lf 8120967257)) (lf 756690501989793803)) (node (node (lf 14563844233) (lf 7822338327135587500096) (lf 14563844233) (lf 14563844233)) (node (lf 1531963) (lf 8781316788803793485836) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 1044946175633473578) (lf 1892579) (lf 1892579)) (lf 1080962874132037643)) (node (node (lf 1843345) (lf 8855446081551400173658) (lf 1843345) (lf 1843345)) (node (lf 1630279) (lf 7453178241490100633620) (lf 1630279) (lf 1630279)) (lf 16175194287) (lf 131948912230411))) (node (node (node (lf 1122313) (lf 8486367057400671240232) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 1103500669249847366) (lf 102816082665643) (lf 102816082665643)) (node (lf 123159329734800) (lf 7674611231267590848538) (lf 123159329734800) (lf 123159329734800)) (lf 3326223)) (node (node (lf 1450129) (lf 8265006135112823734324) (lf 1450129) (lf 1450129)) (node (lf 132503030849705) (lf 7674638242969750470664) (lf 132503030849705) (lf 132503030849705)) (node (lf 120410684874907) (lf 7674638259462424887334) (lf 120410684874907) (lf 120410684874907)) (lf 1116978478555529244)) (node (node (lf 120409073868947) (lf 8486484164185122619456) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362592315) (lf 8781343810401557757964) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643271) (lf 8781541988576371720240) (lf 128108608643271) (lf 128108608643271)) (lf 1080966174479351866)) (node (node (lf 15235113123) (lf 1103490769484300296) (lf 15235113123) (lf 15235113123)) (node (lf 5973270537) (lf 7674737328758622568468) (lf 5973270537) (lf 5973270537)) (lf 132507057856689) (lf 1117019160485757030))) (node (node (node (lf 80999653353768227677749252) (lf 1080956277062549544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 6493884492663606050824) (lf 24741830492172) (lf 24741830492172)) (node (lf 1744981) (lf 1044953871141240858) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 46731190509587) (lf 981883680853770292) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 8191237149027105013768) (lf 1466419) (lf 1466419)) (node (lf 8265136760400524181660) (lf 8191237165519779430438) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1116985075893731368)) (node (node (lf 10537312397) (lf 1117004865827684428) (lf 10537312397) (lf 10537312397)) (node (lf 12953567408) (lf 7305703363693911605260) (lf 12953567408) (lf 12953567408)) (node (lf 9076843046387410583718) (lf 8191246185913173721150) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 112159246434380)) (node (node (lf 810742502202319010) (lf 1103490770289606676) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921925) (lf 7010510428015306260502) (lf 44535388921925) (lf 44535388921925)) (lf 2023651) (lf 8486421093999130017820))))))
set_option maxRecDepth 524288 in
private def p27711 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc19f868706d61ad4160865b0d2a345c05682d1087a171c2328d0e9bab1a2c35a8687006e19ae6468deb1a29198e0cc803b01a201cc5148e61013237540e14067828234440cc803b01a2015c03980eb0312014466e829d00de19b4166866303921a540b48c8d0d6a03040338e61049219ac160828f0256345c2508e4d1a26343c2f38df28d2f0b04060468781d6199433ec32f0209198e0cc80eb031201441668e3d0d2a1a5c35a86ad018219ac33a82c10256053c68b850b099639346898ddf1a1d112e1e9844b0cc633aa336ce0b04b1198e69681cb18da01b46a4829f025e2f3c3318b8b018e09d4018816b1d25198e636812f179e03a469681cb00da352414f805300e6034c09a8aed019608b40158e470c86191435b86b90c7219f43438663000e396c12c853d064609c41398caf008a025c32bc1690c9f041c323c46d0be9112e1e98edb0cda3b747728c5d16ea04bc5e4816b19aa2b4c11680cb00a6062c036802b0542391c32186450c8e1adc35c86b50cae193c34a80ad0102112c76682d488970ff42e3844b1da634e2772c12f054201bc7728bbf18aa2aa45ac81cb04ea0964775c68b0d6a191c7704ee5825e0a840c58341064e3b92774ca8f02d62a12772c06f16d62f1413a80e902d6096c339814c8cdb3b743368ee49dcf15140124ee5864e3352771c5ad0c5919b6193866c9dc3032c7234edf884a3792336c0d300de0a8476d83d31592315402780cb03160d040978bc5046e00ac07480610c861adc3368687029a05a47374edd864e337276dc13507a53b462da82929cbb16b421546ab80de062c1a086ab02990f4e7648ed0879b014c1e683d30c86154c35b8e5c9db3008c10243cd80c200bc1e68d6e9cdf01bc039825d04b607241388e6f19193b5e29a84649dab01741e946ab84ba19ce35586729da703842304ecb84563b2a768cceb1d9f0cac60f4ecd86f234a2765c22f15b93b26193832918051aa634f86a89d8f1adc3364ec5857e0302761c021001a0ee2760c0db1d7f015c0334ebd81de00926f6c03f1bd93aee0cb80c09d73073c1004eb781b608fc02d8eb71d0d1a26344825c9d6f003c0334eb581c60302732ce6501053ace11180669d63178c2c84eaf80ea3ab607080c09d1b016c7464eab870e0fc2352c6b90d493aa603b82af01810bae17580c09c9f02b4727812a9d4f00a40414e89809e00b40e48e8904b9197e32f80ac9d4b195c0564207840e083a751c5e305f53a860278229005a018274fce730d290f361c583cc9d3b0d943a4468f8d5a1a3a74dc2031d33074414a4e659cca02b232cc659015939e673c81049d2f03541794e959ce6194271ac05b1c691aae358868c8cab1aac34f86549d27096403f8e918d1e1ab43294e8f81aa0a241794e8d8ada0f42745c07301aa0a247374e898d1e001c356863e9d0f0ac410c4e35856238d232ec65d0159382e3438e0b05993a1622b85e89d07141c31a4e81833e0dd273fc305068d39f616083749cf70c141b283469c73034c71c4e798cc61ae43224e77862a07b2721c0d11cc11a260568e430d1139d635b86868d031ad43404e738d6a191a723c053045a391a738c6b90c9d1a4634882d09cdf011404b4e6d80de014c0e58e5b04b219fc735c6b90d1139a60298e5a9ccf0ea42a84e658cae1adc3264e63818e09e41684e6180e600ec04b4e5f8cb602b2350c6b50d41397633e8e5b8396083a71dc029018a38ea72cc03f1bd53936067843d1c99395e03f82cd1cab193c35c86929ca701e40604e518d6a19aa727c66b0d6a196a726c0ad0b92197416986418c821a5a71cc07302fe38e2333c6b70ccd38ee03080ad1c76190a725c6b10ce539261ad86329c83390433e4e4780560182722c6b70cf919be35c866e9c871ae432c4e418d6e190a71fc6b90cc51a0e3208682840f1a0c05686410cb907fe0ff800f040d059e03a80f102cd38f61668691815a1a4471dc6b70cad38e602180969c6f016c15e8e35839e0862719c0411bc138c606d82f686df01d40b3436d86de02fc1b64e2f83b2076c3054e2d898a1882715c60f0c5938a60de80c09c4f12fc30c4e2581c2070a711c3c5094d1876306861c9c43380c0124e1f822a387630683070639386e3078307023a0c7270cc1a70a31385e277862c8c4318343104e158c1a1614309861e8c3b161430e4e1381be0bca708c2b904dd383e2578d5588d212125cdcb9b04f235520e9c1d303a20d5a706c39307f50c6e308831a9c171adc3484e0987b62c2a1e7c3cf1c0f157c2b4860a9c0b0c1c18d4e0383a607543054e0180ba0f326ffc2b5018137f627a84309bf7066c28a4df98c26188a6fbc5050a4537d62da862c8c4b18343124df38a5a11926f8c0bf038537be2ca85910c2618826f6c05701b609140334deb80ae09240334de9821607cc0124de7856a17121fdc07907f53796299862c9bb701e41c68dda9bc701741c583ce9bc3015c06e80669bbf066c29685169bbb015c1e74ddb88220fea6ecc4fd0c59375e0eb826e9bab16d46e9c4f50c59374630485fb023e0c726e7c5751b8537366e6899f096226ca6e6c4b5097626426e5c47708f200926e4c2c90ba1371e1828dc586ba0d126e1c1d7056e08826e0c5031b7f11c42684dbd896e12fc4aa4dbb866e0ce442c84b510b936e64ad84b312d136de22784531309) (q (ReplayFast.packedGroup 6 0x331c1678bc104e203a4770802b0c86191431c8e451c7e39a4191853d0cae011c1f28cb88caf034c32b80968d1b032c7708061005e2f5a323c53d0c8d10961f38be2859f032c0e5829d1a2209647758bc0806b019c01a80c7059e2a141e4c1351a250e0e0978b34859f00d406780c300ce0f244f08b0f070601141678271012e026c0c080ac859f112c03383c9070601140678b0f13c2066405180c303960a7412c868d1cd6392c349832b153204bc54780e9084a0b3c1bb8ddf02d23a1a212c0cf161e066405180c30b8e375c0b481b7036a053419f836b0582118c21285a49baf01144f0809701320a3c73043839bae0e0c5474dd79cca2ad21e4c13b0076033c0618067079204d45818dd703023a4c1478ddd884a026a6ebc135160600ec04c8c4588460cac7664b03865631021e4c13506562fec7328bbc807316bc149403580ce00e40e58053053a01bc6228a8504ea1ac412c85530d161a3c72886531bae04bc54c818901d604ac32e83c916063b541c0838b000e00d457c4dd7950a3ba43368a8e988b04ec09a8d1304ea3112689c32b169931160e5829d04b21a3c329832b177a2d34018816b00fd19b6018807e8073019c01c842982760e0e097832b153100e6033844b01a60e0c4f08a8f01d2399455a8045007209c404b809b03023b8a01cce65156a278406981cb053a01bc12c866d0d160ddc332832f188a05a40c08105007210a457c4c45808a278406981990386025c04c84f51a2530de16083728707034c033829d00763a9413882731c86026c0b481811d6a03a409a814106562fec62183831bae31121c1c1cb00a601bc2108c2d0072120c08386611c8a18e473483810706154c6ee8c369baf375c72e4ecd941602b46204eb5826a3ace1958bbc9d570b041b54ea581a6112c03381cb053a01bc12c866d0d161994752832b065e3a9c0748e65020a00e4755813517f6375c6164eab826a3112753c13517793a960e5806f0cda0ddc01d80d3033205a472181c3013204d427a85b51d270cac505862c9d23034475f42d1853a01bc166866d0d2a000c1684e8987160eda736c0d70842026a704c38b077134460e4802d0cd119f62d78294893b00cc0e4807f1d2209620e6c06f04e60724336406780ce2dac13a80c7039a39b409d8bc502d603a4018807f0ca20c963328331020907365b580c704ea0a740e68bc502d600c47048b6b178a00c4063816b00fe194433280e90cf907365b580c704ea0a7409d8ac9005204bc09e806118063444321818901d6199c73a83250256096424e81cd0be939b611b8ac89bbf026476f81c2885310a4316438f87220e3c3054429808a0a3c214809a9a270a3c3164d0381a60ddc0da82cd04e2025a285c52d0a31019e0338ac9046e019c56480cb01a6112c3378c8d008a142c5e2817f0132340c09e80611a2200bc1f38cf90842343a285cc8d008a032c0698a2901d200ac03086430c8a39d471f8d0302d206040da81070a16300c09b8d11090633e46898271013610a43164d13853a39b412d4d038c96190402280d3033228a414e8097013209c414782cd06ee374c0e1450b8056032c03086451c7e03a408386431d8e199c027829d00de062409586ad029e11a428584d08cdf032c14e802d04e60724334c2590d160b46739806080cf04ec5e28067046204d468a8c8d1806198c16880cf1a1d019e225813b178a03a40338169030204d4601818905a2033c68781411a2206d4334812b0942128c6898d031bbe380423d84e68cd319a43378e87829a39b619f836c9ccb0a7413980370cf5019e514813b178a00ec0698e43013209c409a85b51806019c0678d0f1cc3108c316467b83920c5412c81ed0cf61a2a72dc16b1c79395e070845e9c9b09c40fe4e4788ca3b7c2304e3d81d21aaa708c3dd1a3519b614e866c9c17004476c4e0980d6395a702c06b1cc9081e0298206879f01741e74de980de3a226dcc1191bd11aae15386aa8d7301c475546b79b7a36e235ac05d1d691ace0358ea68d630a9473646af87ce3822030c04f00c10536036814c810701ac041408580d6021212cc06f04b1053e036814e82a301b40a8407f80d601fa1f7c07107dd0f2e02a83ca841f014c107412b80a204aa1f6c07107d90206035808084bb01bc12e43f180e20fc212dc06f04b518f635a863c8cf71ad433d46658d6a1992356c6b71d4918e635b86388d471adc357469f8d6e1a8a34ec69f0d651a6e356869c8cf31ac434d463b8d7218ea31fc6b90cf1001e31f80068c7b18f4003463b8c76001a31cc639000d37e602d8e869be701dc7084deb8c1a37e26ebc04d1bd537560708df2813f01cc04f409b80e6026a18fc611063d373e02d8dce8433016c10c422180b6088210ec05b0439086e02d821a843f016c10f426f80ee09ba6e1c0771bad12563078494825b0164096409980e6026204bc073012d0276039809c8937183c24d44978c1e125a249c60f092512663078498863b184418e43218c220c8230fc60d0c3d188e306862282c701d40b1416180ea05820b2c07502c90f4602e83d08c3b184c30e46878c223812335c3931c01198e06e8e588cb7016c6e142d18076034402b8eb30896315401d80d119ba335403382730cd502b6212862c80cf066401d80d10312014466e829d00de019c1bb866302d206dc6ea825904b6) (ReplayFast.packedGroup 6 0x2c3e721803b05ae3afa053cd83014e2c3a601c2d918060c9c5c54c039c862f161938aec959301bc5c58bad14530d040c5843d0d1119d61c582a98aca3b52153c0e30bc61182002c03515ba001212dc5e10c5904167638674800b096c5648cd519d60a9c1548b6b018a300c24e8c8d00523154002800104461934040807f04e204145148bc4820b001433080e91cb6041408381c506260e9c0fe804d19f1300e1548c5516d605ac5e28a2919d52f2e29681c2945304bc76443258bc61192154cbcb0552088c01a80d504b62b2466a8c55145230340bf8181178a00ac6018ceb05660df419282f2980703a400286ab0cc207140e48105191a0c4c6014bcb855200d412d8ac902d22f2a606c25b15920aa401a8bcb9d1608d46464b81834e0daa0a6c05903460302001c4f90c590006002864300c2000400186aa800b0d041538ec71cea0534002825c855300d412d8cd518aa2f2c1548b808c970df415980d51d160114144864a85532b24154817f178a03a401586ab029a07140e48671191a19940228289020a0c4c0fe82471a29300e022828903f905361a0818b02992f2e01a825b19aa31540b482a9170333ac56ec2b306fa1a760cc837285532b247458c8d005a035451482a7068239bc3458e7300c2033468782a9178a38e40218183064b0a3431642a9805a03a433d8de904e20e8404b804719f1096e01a82a90d3a31545b5822319aa04ec5e280e9006205ac12d8ceb05660df40cc81351806062419286710ceb0c8c0a6432581d20c9212dc16b006203a415383410316396c0a681c5039219c433a8c8d0cca1a3c01f810504b60c4c7264a418b660a5a34ec2a9044600d406d803b1d7d0da61b480c08d2f0a2c2d3860703aa0c7410146858b8a16ee29f85a6889704c476442a9806a335462a844b06fa16ec5b581350276300c5e282a9014a1a1421dc03108750aa60b580eb0566036c34b82a91a2e1a74646824505f6176468a469d806209dc7324697893a1a166f68c8c8b770acc06d85ba8c97026c17c81810b6218b22ddc0570332142e03980c0889733ac053c1351d9100d601a8c6519ba112c2858add1d96029a076c0ed0259029e694832b18260a9432580c3014e03340628d61170201cc3378d630d2e355c2aa8e690d0a1a742e885ba8d2f01cc3378d631a520a9452083d10aa639a4342869d0b76171c6eb464b839601b415280530c962e0401480610c86191473a8e711c7e096413b812f19462f2c074816b0c72041c040838108fe0ff41d18d510d0701341da464b8346016403980d30c96154c34b83d11ac615546ab464b854a1ac473482710d0638e43258bcb0d4700ac030466f8346016434b46478aa60f42320c03f1d7d142e01a8cdd065604d4609443b84ee19ea054c037062a0412033c38f077100d603380350152032c106c2cf15a502a60338035045631743378ad3065630340548b75005201843228e3f026e04bc69d8bc901d205ac08384831a662b4c5f183df1a6d02a601a806718ba08ac3378ad30656303402c844b033201cc0698027087602a40c68d3d0d2e35040978bc900563b8432186450d4608321d2c0210259083662e80e900da0a7c10685bb0b92142c69c420d80a6154c10685550c7634dc1c08ed4804f01b402980270086011402380611792326c699864501d2071c18a8e3f0c760e94084443b81a601cc14f822b0656303402c819900da014c0978bc901d23b84321864b1d8e1ab4320843b1a06030469c82c11a82111c69e852d0c8e37ea732c3151cc301fc08286650ca139761958c0c98a314fc2bf4bbf8b56169a337c067006a0b3e1958135181900d603381cb053e19bc13a82590d1639cc03d803504560cac5f9812f059e04d4554466f80ce00d472e803516b2019c1158e51155219bc628804501a6072c14f8bbf1dc2190c73a8259065609c45f980970136398463b813707ce31e2730c181142602b272ec12f06562fca728c32b026a2fca725c6431cea097419f8374893b09dc24e4e4786060d126efc4f90929019e62a806719a9375e0698e46998f177431646478c8e070a21dc43b0872017469b418381ae060c21180989887195c3214be3871638025eec38b07692f0601183b68d1b1834316443b88761a340d38d3c8d1b10f406082c11a8119ce16085c48cd3069c34b403580ce08ac01a4657839639d412e8323867e0daa167c0cb1dc201840148b34806b0b3c01a80cb00ce072c14e8323025e344c13a80290cd10c8e16780350196019c0e58053053a01bc195865704ea2cd4074802b1dc2190c3228e731c8a39d431c8e3f1cd2097429e83230d1a154c1c083c70ce51a3672f864f828e193a32bc1cb053a1ac412c85530d1639cc32b46739daa2e72323c4cb02d2053a212c1a302590b460a6867304b90b3e01a80670896034c0cc80cb059e01142128e3902fe04bc09e827105a20ddc1958a0b1886377c1f38b02884b0b3c02280d303960a74323867f0d0639ac32582591dc21a34138809b065610845de8be1026e1092323c2cf008a034c0e58053053a01bc734855306560c8c32b86430c8a39d471f825904e2025c04d816903022f04074802b0c72191c0834bc194022ef409b8be307ce02b45f046579dc2195c09b8bbc8caf3b843468be307be378c5ee42cf8cde072c029829d00de0cac5fd8137025e))) (q (q (ReplayFast.packedGroup 6 0x28c0138a3700a62b4c06680c51a722dd40548c5d146e02940508c9a814b2f2451b814d05660df40cc8d3f0bc60be414680a51bca05a40e140a581d2029c082866080a7001416780278002001401a8027019a03140298c77014a2d62054c0430305029603984470566066435a8c7507b20f7c63d8c7318f2178c210853508b90286745804503020832029c001004e031406680c3000a00d40298ba5064e2e2c159837d0142088c1228baa81430c9c5c58d1306fa0acc09b8ba717560f941ef85e3172e2e7417c8de304e2154c35840538002009c06680c3000a014c021817f025e02646228b0280a700d456e8027000a08bc0008027019a028405280c3000a00d412e82d101d200ac1938a4d00a602a40228caf0cf609c405683890bc206d417e40a9949a0294061810907123a2c04b8147195d014e01581cb00a60c8c0228047195e35bc33d8271015a05a41a180a8815b293404e842301590c8e01581cb00a60c8c1238caf0cf609c404b809b02d210840548d6f068719841d0863886470424526805f04a20e2474542d1864e2f3a12ec3271b05009e00280270cd902160cc80c0804f00040028035004e10a40424183830608363168109851a3772042c2b30396028c0528109010a2a3c77480e905a20cfc0a5c37d03320dc2042c13506fa0acc0e580a1014a030c029814b04460bcc13882590d161a3c33286531d6603a468980c902d600c419181070c7a021462083a31c6630b20a5c0a51a262c4c1918bbd087637b45fd4109814a030c0a58a8f13c20acc1be81990c962ad432b832b0cc22a6408480a68297030c052814b02d20c8c1be81990566195c33081350686029c5de414b83320df401d81350386390c04c84f5051a3a4a03fc24b1d7d009e0028027178a112c5144027800a072c01a8001014a009c5648aed1c7a2a3a013c02702d22c5403f814b026a2a120a5ce8b026a089c55a407f80fe3a2c767832d161d01fe5c5832d1699009e0b48bc5162a009c74583c8804f2f140b48b15004e04d424e807f1a2600dc721814784e219ea03fcaed065a2a62013c6ab151d00060008035000a052c0a38027179204bc72e4027845e3174161802b00c219147388e3f004e029c1068b7504f601fa106cc5d045e00ac03086451c7e009c0538c9b146e192a013c22f00560184322863f02d205ac5ba80d5004e3a2c04b8c9b04e2071c73b414d864e34b20a5c001041a00120a3c0011a5a0c9c00240a781d202a2000c005006a029c000814702962d64117814c848b038c751414d80520d6c15281cb00c2190c73a8e7f04b9052e0a380d500e60acc195814d17e5051e117814b028e0624159807301aa09140a68343893a282c3254245830e0acc15281cb1c963a820a3c22f028e052e15982a506fa066432b864300c200a401583831a25051e15982a506fa0664621819906fa035403982b31d42051c030802b0182016424e864b1d1605fc500414781aa0a940e5806f00a6088c74782f305f6332413885e30bb20964662850b1995000600084470009020674a80808003029c002822f014e001415281cb00de014c01a8aa90002062c1228b8b0052018432186451cea39c471f825d04b2051c0a58277025e020431c8caf179e0ff41c0810708fe0e8c3418d6e848b062c15281cb00de014c1228e39179e03a401580610c8619147228e750c7238fc734825d0a7a0d0c3274389830218b2000c035000a029c55482a5039601bc0298001078609741a08b8b0052018432186451c8a1ab47388e3f1cd20e240978bce87133b1c1c443c3854a01bc029868b1cd639cc340865900c239a401780290786154c5cb8de31739000601a8005014e2aa41528001048a0f1a1e6c5ad0b4d0f1e02c82a5039601bc0298e39179e03a401580610c86391435686391cd20e041e383cd1af1000615281cb00de014c1a0800104ba05a43458e6b1d1639cc34086591d420184734802f0786154c65c8de3197d0e26074816b0c72053c04081070a7a0f1c23983a307112aa615281cb0656307c1a0800104ba05a43458e731d4201845fd80291d162d32122c2710512344465740a7800a00d405382450cdb3944554464d85660dca122c0df0489142e735843d0cb1091612282b306fa0cac54c81a306e504261be81a305660a940b4812f026e2a3c7748b1101d23a2c55a8227006e0c5432b867b0cc209c408480970906011c57c4245848a142a24ec32b17f5091609a819906fa0acc15286570c9a2c4c24e832317f6091409d82f3177a09c43364b1382d604ec7594b0f844e2fea285c1350a150c8e0cc837d05660a940e5818901d60c8c168450b83320acc68980570a15029e01a80df000a029c223c32718d9029e00280a70396111c5768e5b065a2c4a223c447161d300e15a85d905ed111e0e58e5b088d2c5603d816b0d562bb4774832d025e2a62355c44702762f3a223c32d026a04ec5de40a7814e00140e5844715da1aac19680e916272a640978a8e95932b24587c1351d9d2b260e586ab065a03a47534a2982623b3a053c0a7000a111c5768a8500e60cb454c868980b23aea223c005026a3b2476740a782d2001401a82b5017e0a940e5806f00a6300c0e180a70a5a28a45768b1516260d040c584470d1128a601a8135161e3b245c540a7806a0ad403780a715922c3c5768a291629) (ReplayFast.packedGroup 6 0x10cc2ee84648e3312ac38c871d1c461f4238ec0af00f201cc00e800b0b0a11941dc842c8e33340c3c446c58d9a18842558ca309de1b143d087390f111c2e05c801d0016006c38587090e3a162c2c283bb04321b9438c8ed5075a082c1e28cf68e7311a468146c58c561b3431084ab00f201dc36287390c0a169a362c4ef19461df43628a368e7301d403c84e90a021884255872b889a147a366c0b700f201d4300851909d11b1627786cd0206332439546c188d212b451b848501fa0c743608103074e1b32360c3a70e55133e2638620869713d4657434783d60c5a000c6c11c4e31140da80010d8a328c1a381c10f890d1e1828073001601d40a4834b099e0d1c13b835b064e0ca41bf8bef18822fb2362c1c10db900063608e27036a000436281c106661ce430887d51dc61e223eac7a100fa0eb4688840f0b56113c3ea44cf860a133a688c07900ee16942db8cbf86ca18ca3c2c07900e6007400587848d8b01e4039801d00161b4436286cd0f0b16b465f46c5875a0ccc36286d98aa2152c0f185ef064203f424440018d82389c62281b51a2213d4275862b060a000403c80770da2344c36c4001860a0002267cb4106520d1a000c0b900f201cc03b801b00ea169c29c853f044200043c2807d0bea3454267879d1a2f0eb42a547858efa17d423587849a2b2d041958b509a2318ac182807900ee1e8468884ef0f8a344e23585a70a7217d2688c7a10f120ccc39c862b00f201dc2d38607075a0c6c687c1e30aa1340e1d6848499d713f421847118b4e16a42d585c48e0316f42f346c18d821c2c199870103821c4c25d8ceb0e121c4467cc3ab090933ae66580fd0642078c1d68cdd8d16153a665c3ad0915332603c807501fa0c7429086090a0213a2388c07900ea119c235825d0e211b06664807300ea332c3608cd5822e0612665cca3198a1c42664cca30e2213ec3608cc5829239ea657c5b1195d32fe1dc8432997301cc03b82e91919327e07e818496fb09dc1398b7c96c32d8413a8c9e995f01e403984570861328e03c807509da11d42734c9b80520182646c5b3052931ee0f38a2898f31a142d24c778b6e18ca63ac1f5052d31ce0628e7900c13196232843098bb006400586110c1e049a62ac50509a5311600c80b70259310e15b81d70435310611c8eb8985b011c04d4c1f875221920efc5ef094d07760ee81df0c15304e0e7823d043530362958518980b04641904bfb81be02125f9c4f5083218b25e7c2af05062f2e0e8826e95cb2f2c572822f19c92f2e115823715a12f261d58550978b01340334bbd88020ffc5984bab81c2034c59b4ba787ce0f8c6184ba58aea08825cbc077057203025c1c5ad0b4503ae07380eb16492c5607b836e962701447274b0f85ce16d4046829484b30a740e4827304b103c60ce80f102590bf60cf834f0bc10bd617e80b505e92c0e263862495f3141c7114ad38652301251bc469095a121a514c53b0a99282e08a831c8a1713ec2854a018c061f8608e831c8f9f180c18e47c789e618b23ddc4f309251e96077816088e711cc50087e109561f1c3e784c50f761e923e3ca01098e1f823ddc7bb0a0e11a4707851f09560f54253478b85720dca39ec47509251c5e26086aa8d7b16ac316456f87263b52239c06d00e211cc3e7856f146e1e9427684d50f8d10261d4840888e711cc2b7c6bd0ade1e941d58a288adf15bc24946bd8f161cf43d28a0b09221af438b85b514021a343f046bd94161e2c35e87a50e7b0e7c39e84af0f751cf650580fd09151af602586bd00d20ebc564873d02260094184806b00de09fc0f1831a959301ac0378ab583d609fa204c44f08111e2e3c5839f00e201ac20643bd80960eda1d9c3b300220ef2554c41708b92a661648a8f88a61742542c0d70135106e20d838d0769282e50587a5146e28043f0860d0c5a282c3d2807100d616b43c58a4d874e103251bca3708e61f3a51bc06d00e201ac1a187c709de1e2c22683a7081128a670787ba941701b403886ab0f8e282c27984d50f9d282e24a8601140218843f04a018c3212dc3dd46b18a0a1482355c4ed08ea1252347c30706ad1a2e2f7848489b3143426c468388ea12621a4c35f069119ee183831e8cdb0c1c18e466182b6061232bc2ef0bcd194e308862c8c9f099c1ab464b8bfa18b231ec4ef07ee138231cc4f102b6138a26ac50509a915be036807108ce11d42b745e185720dc2175c2db05d515ce2fd862c8adf135c3e3453d82460c7a285c117092909f6164827c893b16b47154171820605c2239c06d00e213ac27987c706861e92225c2670b45111e13383508877099c214c30706a10f2617485e8878f0c0c1a543c380e201ac1cb43a382460c821d0c2e106fd0e5e228840a870701b4035816e868711ac26b432385720d3c74042d180e2110435642cf80e6034c060428d801a07f212ec4ef09cd083602380988317062c0c4820c8317062c5f8819118e1062e0c7818b03262fd2122c0e1179508360c6818b1849060e06680c501962e0a0a6c19b1d59051e29f85a0821300ec04c4105833a03c40b040ad8b6a10ca054c0f7060e058203fc0db008201fa053c0ef032a05d40b040a583fe0804184831c8147151c77340a18ade15cc305405389f238aa01ac4fb0c59009e27e809a800b0e5c1ca860a800300d400280010186)) (q (ReplayFast.packedGroup 6 0x39a231fc63f0d25332658583d7160132be2d9862c994b1a04107477d844a1df23bdc3ab07521dea624c3dd1891328e6d183e71b4d177e3088dd88b03177c2ca457d8b0217fc2be4c8987ee168262bc5b5012a10d25dcc0bb002637640b14b0983d61542192cbb9098a0c945848c57064a017402d8c8787ba0f8c6198cf698af017402c801700120cac1dc83dd07c630aa584cb090176015c00b80090a320ee457f4c4189de194a584c3250176017402b83d50a322c2261ec7bd0b1616143cc4c33802e00241dc4bb998660c9402e805717722c741ee8da498670c945dc83db16d12fde645823319b52fd625c84af0f652fbe112822915c11e66377820b0f711bb63e6820b0de10c9602d805900ae2ee41928a9f06562b3a192c6ed0c421bb45dc80b10c2618941928bef0b1611943cc4bef8dde1bcc1e28b68864b02c402d822f046e346c1928ce2977302ec28c4bb78162117c70b8bb5816211942d8845e8ddb2edc5da80bb00ba016c02b85191772162c3768d1b159e34242f18ce3046e29ea376cbb5176e02ec28c8bb90b16154c2558bef0e16178c26286ec97df017402b8b191b4208bc53d4bb98aa602f4058805d00b611942e28d1b1b4215546d94bb7976a02ec26285190162016c02c801700121e6423285850f460ee41d58cff065630ca3ccc05b00b21e625dac0bb0a322da4255861f0c262ed41e2851f0f992ed628f87b296d3017402d8059187a0cac68442f385060bca5a5c4f10c592d2617482009687017402d8b41878a342a53dc3c50ddd1fa61e287c5875633da3dbc05b0f6e08dc11a8c848f6f016c02b8ac104622ab23d8cac5046e3362376c01700120ee402b86ed0f461bcc1d5822b045e2b62376c0570dda15541e286ef045608bc57346ed8f621bbc37684691c451ec602e8057045608bc56d47a180ba016c02b80170012341456583d9077233ea3cccd1b06563122385c0b10e151e2626d83fa8efb0a7c103475f838e0ab4107475b89f6124a3acc38d07f5053e074816b029d1d5e717821882a313340a8465d80a2064432e439b8736182a3a9c0b1015e0e3402580248e9f03d4096474d8c2237d2392c2570e430fac2d4471d8752152a382c199172d12062f784810a9d1be61fb84328dd714ec2a546cd80fa103a363c50509a11b162da8095052916ee03c80770b751b0600086c119720eec2c8861e8d83000465c86c1000201e403980770b5e0a542d282c30b6e1732360c7e906721be2003c07300ee0b840fa829080030004003876506661c9435d874f097a186235dc11d0fc20c8430481e30c321544255839f092d0406296845e81ff04ec1904007817202dc1ba800103821b1400380ff0c3e1aec3ad81010e0a002c00d858b04021bac0f3820b0652321a080c00103821b1400380ff0c3e1aec3ad80b90ebe17142dc81008d771d6438280b9015e002c00d85890b0a1bac3af82f708ca080416381e708a63292080c0010382001c3ac8753016e141c28c83291b1903fe62280b9016e1b34289875306ea1df41948708800f1c840008753036a131400081c10d8e1b1430b8705188a00743a78e01027a01cc03b8141000e2ed45918bb7064e09d45dd837d1771001e3ac86bb06ee02dc03c807300d201dc03a8101020603fc392831d0c12001c03e816b0e9a09743ab85150a061e22003cb45168629ec5a58b4d039608bc1c380070d360cf2000c6c10e3a00023c0c32b19e91c861dd86208e3b133c1ddc0b900f201dc2ff86130e21000636081bb00021c8437183bb09ea16b471587848777311405c80b700e601d43c9807d07761e043e543bb8f2602e405b8073003a002c65187ab07760dd41d68365170d1b0600086c10e3a127465187cb0e4201cc03a87990dc613ec66a47998f26311405c80b700e601d403e878182922d04194837516a9127627c849c8e3b0004360871d0fb61eac25c8cf900f201d4233846b04ba1f2a38ec0010d821c8462287930f561f6c05c80af00e60074005807700360ed422f844d074e1c7469a8b99043209d413b8d53047232ea38ec44d074e33ec1958c2e8e1b2fdc1958c888daf079c2a846c1836a1e8436086c5188a1c34651871d0dad1c3636086d70f421b043628c450e1a1c7605b80750f6214543e2470d8d8a3114039801d00161b3438687990c3e1c743c0807d074e0ed43db471d89de1c723dbcb4906562da23d0c6c1015e01e4039801d001601d428087a1194613943ce870d0f6e1b5c3cc84ef076a117c3c0807d074e11345cc47a18d821e843d84bed875a15423eac44f0b951f4629d85f48f4314143db479d80f201d427884e48d8306d436046c58172006c11086c50da3184c30f46c1988a02e405b801b0d821454368861304420dd43be83650e1330941958cf08da31884262861f0d8a02dc3608515188a01d438486d10f421e7428187c582921e265fa832b18ad1c26360861f0d8a188425580b70a2a1c243bec5070a1a1f12389c4530b951c2e2eb84648e1302e405b870906560ca41ba8cf08e1311a425446c58172006c10c858904411b0603c807519461b3430f862109561b1427284e70a02119c304871d0d821c4c384870b0e33114428f46c18c3e188438e80af00e60074005845f076a1b0436887a10efa01f422683a917311b0638e86c10e311c76057807900e6007400583b9085a) (ReplayFast.packedGroup 6 0x3f3c18d4ef588d63bd27f3c8cd03d6246a7f0cfe10e853f9619788f299f311a467c4fe387521b5a7f0c32f0eed3f7e235847113253f7622c80c09dbf13ec24a44df8a82137a2a1c35b1dbe134a109c543042615fa7edc4b712013f661d784989faf01341db8fd5804608027e9c4b5097622b27e8c32f114d3f3e0f881f900493f3619b885a9f970cdc42b4fc987d613427e0cfc112893f1e2d884349eaf3d5c48a4fc5866e0ccc46e4fc3914e0cbc44f4fc1865e23c27a9cf53121d3efe2d88dd89f7b140431a4fbb89fa3d727dcc4510ba13ede259851e9f6b11442924fb3859617327d8c39f0a9d3ebe282850713593eb608b84c509293dbe2828f6e9f57114c28f4fa9841615627d3c4ab0a413e96227840690bb0cbc42e4fa3857e1d5a7d0c30714153e7e16482c710b53e7616385cc9f370e9c25c8d3c9e53141c7944f99866221ba7cbc2cb10593e5602381849f270d4c7c8c1990f170d5c3c583529f1f0ad41bf4f8d81fa3e2e0c280d3013531562358c549e2b0cdc78a4f89861a0d427c3c33110ed3e1625f894a9f073e0c48a84b911f93e0e25f84bd11ed3e06197833110c531960398079015e31927bfcf81097212fc7bf42699ee60d420f0c01503c209a40604f819f0612f47c04f83931a12dc4d04f81895e26d27bfc4b313253df602b805b04a53dee27d8117098a3d8c24a4c2d89f6045c0d98c2d03093de6283850511fd3c3678688e49eef0d4c1aa80771ee53dd603a807706a93dce186830f00493dc603a807303093dbe28389529edb0ccc7ab4f6b9c0215fa7b4c50d0c613c0e2388f02993f01ec64f4f678b1237aa5fbc025061a2fda7b2c3c51a213d8e3008e2c9ec316e479c4f5f82ea058a7aec5b10d193d6e16f824c9e9307ac7a44f5983d607a441740358c1e00d27abc32f12d13d56286850513693d4e19789629ea313ec08b84988007183c2d880029e9f181c1a84f49862e3d242a74f4d80fa05ba7a5c38d07793d261cf80fd09313d1e02680490931093e2c582ef049d0f262d983c89e8b11ac7a1c469135d3ca63188f290a3d3d0625c8cf89e7f0e347514f3d8bee17e42bc4f2d89ea3cb279dc37306a93ce628386309e6f082c64a4f3588921492799c2ef06fd3cc619484a89e5f0bbc2f44359828a0d6c1ac4f2d88ae14da178c2f105be0302795c4ab0c313ca622485b70bc93c9e022809e9ccb13c4732439b87320e6a792c58b0c3d2fb60f58bec9e4707ac790c301062d3c7e03e827e9e3b01f42064f1b808a026278ccef11e3223f2778c3331de13c6619789509e2f035c04c4f15867220d2789c25502120a62788c469090d3c3e30483529e1b0cd44224f0b8962202a784c5050c693c1e1a8819f02c52d565aa8b5f0c5e2d72782c6130b053c0e28684d09e03143431a4ebd80f2124c24a838d1d793bfe262849296fb2df419783330eed3bf615c819f06e13bee00882029df3007c1b74ef785c20a62240c48b090a0c542404ef588d2254a779c33711c13bc619b88d89ddf0cdc46f4eed83520302775c5051b853ba628689009dcf03842324ee586b63b7e0a283529dbb11ac2444edb88a6149276cc5b90c613b3e09e86209d9b038c17d4ecb84a60a0c1284ec98c2615e2763c4b91d77141c2904eb5865e3ace19888609d5b1414283898a9d4f0d847414ea58a1a26c2751c04d07711b1e23586c69d2709242f64e918756383a747ce010b053a2e02684349043208408189a69d0f16e43194e818206122a73cc2e906fd39de4718337123539d60ca81c29ac706540b04b7d8e4e0cdc3a141a5834a04b25b0cb7d16c1328e2248ca29a2716bc6b1410781d2041a67ac0331a25338e6718cf482a306340a846f989de1be25fdc2b317f530360cd8c0c89b311c426c46b9887e1ae2734c4f11cd1385e0268e169b6706846d94c5789fa315a3c2c4f50f092e9615f8ba49b870d8431a424583360912359c0c50d651c6e01d8e9088170adc6e144098b56102c204806b00de16bc55a871a9cdf01141024e6982b61392732c15b09c618241ab4e5d80da01bc1e34e5b8576030239fc35b0c69102e204873f00e201ac205844f0e7f2b242d785ad0e0d102620485ad0e5110262d5873f00e201ac2044e518a761c72727c5890da13936158821e9c97007c00682029c7f073c10e4e3d8c0e15fa71ac30706a538ce11c8e349c5f1d1c371879302060eb44fe4e2b89e61252651c3dd1a6d1abe06d82fa840f081c58d86af163d081e1038ca2821303440844e17848e0a0c6f4c1d10401377623a84e29baf06843d24bf78c160e3c26fc543004903e607c84df06dd19c65fb822d0ce136ce26e85169b1b16b42a283f50b41360e01580cb00c135e60e782209ac7099c1494d61808e025a6abcd570f3e12d43ca4d57897612c43d94d51860217d2013c0b10012009c04b4d1b80b2346c1ec83dd185d350627c84989a7f05dc04c4d3d88d612123bec1c70ef9106600b800908320eda69dc60f099134e6252812a9a6f364c1f18da29a6b005c00484ef091e0ed2699c4ef086119c61148ca0820f00c40b581068ccb19943384d2980ba015c5858b0107aa2c6a68dc05900ae2a5468ac3d51535344e13c80829a2316e42ab4d098b7233fe1b0863299eb364c1f28da699c70f641ef8d9c99b729741f18a50840f0f7c1ee8dac8397072c1034cd5854a)))) (q (q (q (ReplayFast.packedGroup 6 0x16e429d854b1a220f542e5424f9c9e2064177858b049e179c10485b70aba0f144054bff87f213825fac04d17092da64b5832f12312d0e0ca8eae8dcb01dc03982910dc91f5e2b68de28fa7073c10c47c580ee0adc060472f85ca081220cc4ed1bb90cee20c8f2b06751b4e29f844a8833106409e833a88331f143e0872f067610642628795065e1dac0da861f0da6040c3e983310ddd1f4e3ca85630162005c004858b0f7a11941dc845307562f623e2c33b0956158c3bd87d30a411dee3bd85628677016402b833b02851c9e0ad8f0e867702ec28c85630fae0cec28383251fee1f1219dc01300121f5c093856308321cbc5a1833b0e4d2d0e19287c106770cec0da876a8faf02ec28c87d71686158c25987c580b601643e24b43864a1f04199872e8faf158c20c85070e5e38b419987c08e4f18843e9441988321c9c3eb83251fc11f5e20c8727153e1f5c197872e953f158c3bb83250a0e1daa393c419066e0ccc39347e987d616823ebc5070ac510663eb833308311f5e2b1872f083212d430c477b8a0e0c9239bc32919d110662b184190e6e1f4c05d85190f823fdc02d80590ef61f1668f8c4d065a18d23bdc41909921cde19287370c361eb42fb805d0ef618b45da8c331a5234dc65183d91b311dee2fb805d1a6a13bc5db8d290ef6328c6cc47ad8ac6141c28287ac8e6f016402b801300121cda3d9c05d00b601646148bff0aaa307220cc6010ac602ec28c87b30c562ed43e287d30a0e14143d684e108323bfa3e9c5070f811f1605d85190ac6016c02b83250f821f4c3e2832b1c222b3a3e2c05900ae312454f47b3817614642b187c50f82141c3d986348fa7141c5b447cd89da18b23e2c563064a141c28287ad09da1a323d9c05b00b21e7e1948327180d158e2b187b28e6f050c0da81268de304f418e46ed896e18622b1c6ed0956158c30c87d68ddb158c3eb805900ae050c07e86ed0fa61e7a376c05900ae050c2b187d7023a0ccc39b45638ac61bc43d945638ac6017402d805918021bb460446f18ac60c9402e805b094a128468384c50f3e017402d801700120ee43e2456386562d0c2b186f10fd2016c02b8253017a02ec0588059064e1f3423282ef06e6309a3e6c7e900ba015c00b8009040e1f3468d4b438fd2017402c8c3e8fd3158c37880b100ba016402b80170012162c376846518722a5c1f183e7185630ec3e6c4c507711bb62b186f10b121f341e287b28ac70ce43eb822300ba016c19887370f66158c30186130fc21f34376879f078a2d0c5fa861b1a0d158e19c87d70f66158c111805d00b6005c004861f1c5a16143cf83b90f9a1bb43f447d39aae3c42385c5b305d2179a2b1cd0d0ac61b4460545638fa634342b1805d00b6016402b801700120ce43eb83251c5a1c2c1dc87b30f3e0eac54a832b094a33da686c7d3017a1712551c2c306fd1f4e3e98aa318170ce43eb4aa380ba016c5518f050c26181c31087b306621cdc262831d0f3e03f4586c46907561222551c32500ba016c02c87cd0b722a8c60590511a192a8e192805d00b2015c1178aa3161a414625287b2a09f112c1338f4e889716bc2254ff79aae1e9c25687d69a5716ac69540ad812a02b27d6c4f11fed3c5627d8fac99eb031c67a46f98b5a1be239ec4f11e291a5e276873c885f0a0c34b442d885e18ac216504d807e3882825c2e705b20302824c1f50635411e08e9042876b012c1da5045825a0c2c18e5043898638aa820c2c906f540fe0fa8686a07b168c2058582a07701cc03c8432a073338c58f50378c02180c07d42df85be16fc2f540d181a2026a817d02f12a13bbe7b68eee82233dcc088411789f6045c7b841119b9604440124ead9eaa3ab44e050358162117a819c02502ae3dda818c44d1f23141c28f4e359f2238d2817c4af12b5408e2df90290bd130be25e8c2e9df312fc41f4d2b8b7a168a692c40b2059327603a807706ad325e77c826e96c32d846928b7104f2325a5c2c07920452dde0d3835296cb2d946958b8504ee329a5b2cb6504e609e45bb4b6596ca09d464e502d8cd615f278ac1591e2940ae28c84e4a0530abc15a85a2a04f0abc13750258166117a146c01f0519408e1c68024a0430ba414c501f8c120c72804c3271a3d356656f8d5307b235627a1cfdf1e86266a088d0090222055c09b80faa03b21dc25c888ca0372234226886aa0230d848085019a026282a80bcd4b196609cc69750158b4e16fc137410f821e0092809c30906160092736c0471cd931fe46384b91169211e1b08365108d0d066a28d8b068231fa808c36512493ab628389ae931b3ab44c6500f86be18d2806c45f0bd1402e25c84b311e5402627d8dcb004a044424a436f830a06a41b74ceb812a33aa803c11506413e167c1832f132b26544a884b912d1265625e8f84931b26342868994a00b16bc5a5492d86ca2472495c92b0a1a24b2801c4f70d193bb60cd8518836706cc776500190ee12bc44040ad89fa02b27ffc4f109c13ff62268ffc9e2b11f42714f0d9e2a3c327fec3a7097236527c0c5af0c593c367c08f0c9e2b0ccc78a436986ce0da27fdc08b05ce0a52617c4b7128d105620a862c952b30bc54a83dd18553fe619888869fef056c2734ff589ee18b27f9c0b501660dca7f8c8cb03d624627f7c1eb03d220ca7f6c5950af13fae30186209fd3) (ReplayFast.packedGroup 6 0x8c76a8b33094a128c59d8c0d167144461ee8b32a21f2cf41208b2ca21b0ca459143638c5e2cfa114cb3d06c603641148b290486440c0088ebea1f30c9c597436386c62cca114c32b21f1083e594832d165d07260e482a50452083a885d0ed044144261ee8b369cd7129473551078ace2cf285dc1a70b3a42ec28d510586562ca2881c56d1da9440602b80db018143fe1ee83df166e14a459c50fd87c62cc287dc13707be2ce2735c12d16451a4e2b68b3c8cb3090c59e4363826a2c8c1958b290486050459c80d921ca0f5c59842d387ba0f6c53c81411671096614e806f04b209cc73586930cb20d8c16941cb80de072a87cc135164543de1958b22a1eb18bc59d4afda1ea2bf41ee8d94a1eb0f541ec8b16a16316cc17290b092470d8449150f3843e35e412a4be192a21ff408188e4977b2ef45ec4403a1e62f842018b36a1e710141ff8b34a1e3164c2f250ef8a6a34ea876c0231da9426684c8a68a1d73a84720875ea1d3010c093441b808e183c20d50e78096049a872c0411d7d438e17282e92125438609389cea0df011c83750df871a0ee264acc95046a2b423cfc79f0e1143761ab819f06a1436e2998e56a1b30d9431a45178a2e431c06050d781ee058286ac3dd07aa2c02869cd870652312a868c4c70a25433e007802307711dfe3bf844d07523662866c12309f63dc2520c1151ee11cbe520872f1919432e03c8077177d31d6039807718e9327603b8c9d0c0e34ac3884a4180e601dc520472f8016006c3978202a19301cc03b867ca18f02dc03c8075205543162d785baa18716d46ec40078d1e001c00050c18c06181c2bc4c8d80e601dc6464f3b817202dc03b80751e7542fe23884d29c7b180c71e50bd8c4a04fc3e7c7cf0c3d42ee28c84eb09cd42e609f831c8e2302e403c80770e211a3e03b80750d1d0c46011802106213ec623385ef1f62415285bc1f5200d355e2d9868c84bb008423d825d1aae138285ac28505660d5c0cf80c09eef00940af8f76a167099c689829701aa0262858c1f5052541a6343866d009241a2852c5f90bee18342ca858d0482160a74ac9e9214a29b2359ce950d6541de30690b10c2241dc483509da13a23f2858d0790c3142be2fe862700ee01cc64e8295000142b62c1858ca15732e400050a988a62412853c1c10991422e1ee83e32116298a852c3dd14c541de83b90a3865e256a69dc60d1a7541de0da9076a1430cdc46d509f87b2295284ec3ad11e1426e2ec8594a1330f7452f4f878c1a183c30890991f0e23f284cc3330c1e184419c8838a12f03340658a42a12b12fc43850938c1a1844786489b907e079c44d50918c2200fc10181d103fe189c38d8ded0529423e2f18594a11b16dc225508b94b20134837508994360f7450e50878c1a183c842c1c11efd420e1f283e714a52926156829f1491071e0e3829f041d42061ef8a50a0ff1084106507d820623c283dc221049941de306861120ed41e683981c10c1a183c3089079205e0cbc4835079897a183c3088ef0a0ef241c306860f1326040c4085075903a040c4d050738c1a183c7bf50718c2218343078f8303d631fa837c60f1c1141b62d7906b8a7e168a834c26704da0802833c4f90de141961718298a0c719ac782505fa0be160a830c21903b20c6a82fc2bd0ead375e12e8dd709c12f060078bc0a0bb0c2418d4e69846a15425bbc3f71cd118fe0d08b7683db032c14e81c9005a09cc11982cd0c7e07b277fceaf04663bfa3e6c60f0f99416e261849aa0b313ac27b8162a0af18ac14a40d1807603421a2c04b09250c161b28305068934ae29f8d2aa0ab13ec24c50538b7a051a491c3651245339615e8218995732ac113823119c932ae655822b192941462828630a007162c3124ff781c214da628cc510b893f8642281eb10653abe0168eae9f1f00741db4f5b83ba09ba787c4cb02c53bfe74f82cc9d5f08cc0304e298c5a107c12d8e1181c611826eec0b308c134de0068d369aaf06840b04b5380de01b45a941cd965a2c9c0e68b2a9a6f00841db4d298aa6071c107473786561cda688c5af2005237e19a833111bd075e0eb82b7043134362d9829299d30fdc12e4c49857e087a46bc3370666235a615c2bf1af1302e02682049037404c012810b06391fee278868c8de316b434642098de220643fd82090b56206c36ec5b90db91fde08e83208de31fbc727881d0c32393c605881c8dbb173455186328ab3187c31286030de108263fd82090ab21fdc0f18c490fde078c36e8c2b03ea07c45e488050a7e168c70d8df306fd1b7661581e30dba158c1238239145220642be853f028e168c1c98bcf1f9e042c3364c4994522062615c5b70c660d6c7c781ad0dba158c1bf82ed018130a67248f328ab3156410445578a76155a2acc5591851301e29f81470cd6160a2acc7ef1c9e2064127c1e3145108263fd87ef180e30ac40d820905860b8416e824f103a0ccc3fb831b0d0e0c2413785cd0b6e168a104c7fb0fde08243fd86dd0ac606b471442099856206c6248209042a206429d85b90ab13126126824f103a0ccc07f87f698570bbc61587f706421a1c1bf819906ea0af409d8f5a9857093c614c3331039301e3fd87ef049e2074303831b180d2a8e1ad8aa2981712dc4054c0786661fda127ce4f103214ec603824f1035301e72788190abb)) (q (ReplayFast.packedGroup 6 0x2eae1d983b9008e37f25d2ce77065e0ccc4b6404f80d6013c71d428180fa0a0259fc5a70b420aec2e24b3d8b72172a59dc4f909252ce629a8e56966f0c0c18b4b35849a2cce15e822096633fac18d4b2f8b5a3762240c4b907561202596c53918ee168a595c3ab09152ca60ff82030b663a62593c0a3177d2c961d583a912e917562ea862c96470b942f34b1389662af6281851e8883159c624416182c205940d084e081f7110407d4a79800a3802033c04b00cd27b61d58c1e813b034c04e421b847e086a4dfc0d90e0906160248045030926ae05780b703851f5e6d68d9d07c62c7a3e2c5af0d191c862d987cc8d7303bc0b146ad80863c5a354c0d30d43010c04c4693800a3b5233bceef1ead197e85489008bbb32541178227157915de2d68c888ac3008c13782bb1b19157e00f800d0401110e2d78267052d0fbe27c8f5c879f16c46e942d1823e0b421e5c5b305d217b21c3c5bf01810e161d88d408647012401f814285a716d414c42d183f619ea15bc8cd118e114445542ad80f2016c76242a59356141c4de42599f5e26fa114cafd07c62c1a0e5c2a50395083e1cf8d0e839b16bc13385a683930fdc1e64191832a325c33680ef1ebd063e2da8cea810b0b04042412b856a176c17c40fb870a0fba075c4170139030e2d681468027030c00940e58aea0f42061cbab045229e41f18b3105a62f8c5994013802603ac0968d39045229e40618b372222030c59b822914f22cf43eb90fc81872cf40618e8d1665030e07282bd165e0adc061812b058603ec111823d06f2073207dc0e5056e2cac15f8b3f01f6111415e8b2f018604ac1148a79009e38fc59382590b8e0f3a07dc0e5057e0adc1148a790ac21c8459a84431a560fc2072c05b01d6394c59a80fb01ca2cca07dc05b01d6030400e91031679039607d8b3700b603ac1f5818f16761f14072822914f243fc23240e581ca2cf42ee85a4831f03ec59b80c3045229e41ef8b3d01ca2ce459f819105460e1c21f8071025608a453c804f002603ac72f86a1031e39ac1e5418f854604ac1148a79009e0b44321855318263abc59340fb967a083c2b6910a81872cb459e832301862ca4158856d01f5030e1148a79045e2cb4191805d01d6030c59a8079055a0302061c1c9164e030c596818f0aee0c8c02e8b3d01d60fac1938b2f0566030437a855f0cb315942d440c381862cdc5968b3d045229e470b90fc8393030c59b8b2d064601740c7822914f203ac0e4457781862cdc596832300ba063c59e822914f203ac1238241164e2ca40e4c5770c8639140e48ea9165515de1148a79174a3a82061cb2d167a08a453c89ed0bc602ac232853516720f940614323967a2ccc19185e3079d15c623080ab1be9110e1ec8b3087e3104423043cf845229e41ef84650a6a2ce2191c20f166d0bce15782f2831f08a453c818f1652191c5998555167e03948844191832204dc591418f8aa62cf4120818f1d622cda0c7c553031e083e1698b32831f0ac407d41899d7e05360088e0081f72cf412090ed222903d62b2858c81cb2cf407285d701ea2ca41958b23002603ac09640f5816a03ea072c0e501e903ee2b385c481eb2ce41148a7907ca0f7c5988675166503962eb8ed6818738a459840ab88c213d4232405181c637fa009c0eb0032004c01080f516460fc459980c3164a01442228443087e10e459f8b3b166a2cdc26e83fb1b663f7415f82c1041d014607a8b23220a053415b8b2b00de02ac1588b2d025603d45918051057a2cbc0c7865f0d5203ec59d80c3164a0fc459980e509462ce42958db31bf62cd426586b881cb05341588b2d025603d459182bd165e063c15b8b2b00de03920a6c14d14f2007c32c8218829b0fc459983dd01f62cec0098019029a2cda07dc01f0ae22ca41e782bd043203ec095910e81f7030c59283cf06462cac03780f5164606441f88b33094a039605580e51625030e07a8b23220a030c15e83ce8187030c00f82208187007c1e782bd043215dc5968145079e0af406180f51646062403683f1166601440559107167e03ec32c8445047a29e43568b270c863aba2bbc01f222e37e21e7c3cf165d03ee81b90c10af2181407d457181ea43da1f8c0f51646441434980211da90f3e07a910c855b0acc87c40f581ea03cc010822914f20ab487d8b32855b27b41e78b3c8557132c28d40c38026006407580c3018105462b885770c1502ae14d8151167e007c0559107044105461518b2d01560a6c00f9117043102ae59482a516560aac5979113069e0ab459f80eb01562cec85d847d0a3502ae59482a516560ab459f859d166a0aac5979113069e2c9419f80ab01ca008426681510cee1aa41f883871c022cca889cb29053e2cb4075801905360aac597801301820a94595801f1be60b9c2f050f58bfe168269cd10516452e96066911a81d703ac5d28b2281d703ac59481a321f12e96075910486c7176c23240eb81d60d8c5974667816611921b1c197221904ae065911a81d70d8c33381870346067c69c8b2301d62ccc87a812b167e444c5d2511b845229e269cc1870346067c0d38b2301d634e459d43638c86446c53c865906c5446e1b18b3d048208f45968b272233032c757511784822cf288ac56d04350d8e0cc8b2f03362cec1b180bf220e087a87ac199165e066c87a5113a20e) (ReplayFast.packedGroup 6 0x1daa3b9c4eb0d791c2605e80bb00ba016c02c87770ed61c2430983730ee60f143f0c737183a0c9c60047098eee133c54f46c18aee181431e46bb84662b32325cd7f1845142630480e9093309b41ab43d380963e52107c5af0c96193a0c6c10703820cea083c60f08fe1f84190820f0d8207e475986090c060c2c0f184ab098613140c68fcf15da380405880bb036a158c04b80a90c321f0429285210aa20f541f185090a062a9c54681071505063635d87e10c1232b475981b5041e130c26283d3102222f44bf818d13690f4e651820f098a0c843f08609195a130c0f18e6719d6261216cc62b1eb506361d48fd882cb0ea4366414b85b21f84304811d0642052c0c584988297052c16c820f095604743f086092086180c716830b1dd20c8470d860f09f613b40b282011d1e00440228e011f4638fc28986191d5a32045d88b211a462fac0b5822f0fe5052e16c87e10c120474190818b029612620c5c04d0149052e70d811d03161f840a586092086180c716862b09f206f40d683750582117c2f485948317083c08e87e10c12410c651830b1dd20c8470d837f1bf237b40c68bf5093241542768165026e0d94276851309da1c24582818b0a1a14140a4880a831b3ba43f086031c5a0dfc6fc8607031a16542c985d90b050636107811d0fc218248218ca306163ba41908e1b1c0206340da84ed06fe05942898df91bda04dc1e98365160a1c24266818a960b314c1958bf085b31b043f0830b1dd2047419081fb004a0b640c683930c56181c0de81ad16090b663f0811d0642181c70d82d918a22f3c14585a298a31f8416c81bd06fe181c2d787050b450b6616c811d06423acc30787e10c12180c3038e2d0d823fdc70d8fd30c1e3e8c71f86031cf2314216cc2d905820dfa7d1c6070c0618242bf8fa321813fde2ca85931cf206f4042905e8d831f843018e2d0c0e182470d860f003a02e400380011c021d5c3608cb90b2a15fa107c11d0fc2182410784969fd708f48564fd3835a0dd27adc5a10b4e0aec7ad4ca38fc2182408e8fd3092e12ac6a086031c5a0c840f18e1b0c32399c4944b0b9fd6328c86a8b0a9fd72c6c6cc83d91b453f762de85929fb311343664fd3823a083e10783209dd30c243f04b5989f6126a45bc0d90282439424d44b19fa622dc25888b091373d6444d49099ef23ba4484423b807e073c11d8ea888ab36746d383d51b59020e04184548d4b30bc817437180d601c45ac40fb8d4a03ea05bc0b70d1e0dc27e2c3371125195616282cb1199020e32a80829abb128c2508d5c9aff35fc25284a11af935fe6bf84a31b113f067e0895b067221627e0c337066a220223ec471129103a623e847b004900c601880e89f5312c425d887a9f1f224c41982c910c53d7e06f837d05f1066e0cd85369ebb0ea47d24dcd9b9a27244dd84ad134d3d5e32d824c9ea716bc2a382650b453c5e32d85a29ddf14a422e4ec584ce19f2759c1f50641396e03b8e5a869b067c1a690d69d630eac4b94eaf86fe06f40424ea99d7e02d410c4c278656309a74cc66d06d93a3e01f80a49cff0cac6904e778c56169a735c36d1ee61e2a730c031018e09d4074c0e902d63982731c0e308c9397e037806b16e5395624f84a11839394e2188d61085538ee1fb80c29c5f12cc23885031c451c062c387009c5333d472a8e629c4303643204e1780163e3a6ffc25720d937f60108011024d37ee2e1814683ef013470441ef83de07dc0124c9b818a326a6c7c35d1cfd35be25c85249a7f3acc471460b8b3e182a46bc8d71f8105860b084e681ef03dc0b2411b88e2046a253c4530d99046e28684a6821b043408d802499db03840424b238b162c8a12ec3f304b9325e2798c968d2717e4349436381c60d8a4dfc057137d31062da8c4084370ac410d412b81c604aa656c4f91fb131ae1748d0c82970acc0a54bd18b664082354c17f0d512d4e2d59052833b01ac5a94167833a059a5e6c0d720fd2bb602b904c83c30c340f049818c2238ba4bcc5ab2029123e3098e8e891b16ac81143ff99da30820c6c38b072a12620c5c4f909f6123c0c58ae9031a2bac1ea8aef15e64094070845d0386178c1bf418d9c1a2bb459c8aef07fe12320c5c48f09f2062c5e683e316722f420c5c4f909f6123c6c7847f1a7e062c24784f9031a0f8c1ee8b871ada38346b78401091b25e42838980831b11fc27c84fb091e12343078dff031a37ec6b88c6b195a4094070845d02c639d473c8f33051937ee1ec8dfd032a058c01080f7167230846bd8ed502a233b61958cec83171404336831d0616358c0c58dfb07c637f40838dff96722e326fecb3918dd37ee6358107170d34fe0f183211a7d363e0698f1b0642363c69f8bcd07c6117c5e84d8f995a0f8c22f8cb09a7f0c547bc8908831b06340834b058b42396c2d3466583fe080c0e89056829f3f147a94107829e19940834afd81a634fa57dc0491c412bde0248204845308a457e83df07b60f5c57d422984522bdc1f283e116092bde6c783e715ed08a61148d909beb13cc26085368d2717fc30386929ba70af410f4db38b6600d269cc3c50a76082c2ad4ceb8a0e4362594c5b305d22ca48104c9789821252644c4f3098231de3a780ed092931260a484d2983f14ec7d44c138c261882114c2291b3d2efe7fb84610a6d2cce599865b06a1))) (q (q (ReplayFast.packedGroup 6 0x3025bec0e909d12dde275862c8e6f008c008820081df11d4276816101de139a384c0b30a310ec61a28024875f189c2f64125868a1cda089c1250225043627c83b1092a124c1d7810c876313e423b8709021a0ec424d4b498a320684273481b8526206c14a4345868a1252089c11300492d0e238850d18911c36386831a8df70fe40e642d1860e0b4432781570df52c9e1b28f088caf0bbc32b85eb0b62395a57dc5bd0cad0a060f3828095db16ac5964aa58b660b941494a9f83ae40b24cac33713292a4e29f8b8295170cdc6174a7d89ea1d3253dc5c30181206e0228202829701343844107823a041c0a5431f89e60474715849b0c120e7c687831e8fcb18ac14c42d785ae0b8c06047df816a37c2004c0091cb503a600480e88fbb0024757414b8012052a3e0c00915f507be00481ee821b002408647bd801239aa3dcc00919d90bc600482f08f6f002459344df8012137a1c3c009070d1ece0048bf480a300240284085801202123d8c00921691eb60048f768a2f002428b4269801209a23d3c00920951e860048b428f33002480c47958012206a3c7c009206506ce00481b282230024088478180122e121b4c00906d11dfe00490128ef700247e7474380123dca39dc00917ed1cde0048ebc8e0b0024382472780122e5a38ac00917f50bae00482ea859f00241674669801219a2386c0091b71030600480c0804b002401247098012372a37dc0a308951bde11b8ac48de716d434646f18c220f3a377c53f20790d3e27e86f0852f04f4759415f8b6a025414b4089801233a40af863d07ee16ac1a78b270b4a19a422d80891a651b7e1338f4f039918e63938fac8ac740a4284c0d505f10cee19d834f19d10cee2d683f70392169429f8672849f13c4004815b049e18e408f8508864b00240748bff0049093e33d830702b62ddc0c2864f1f15028e00480a2821f042c05dc0091fd102c62778ee280b716ac2f440598012399431c826301d1015e1d78b3a804f002408f810e80131bcc013833b0012005e5988015827a0c82004c6f30676009c37983250ac6183412784c50dbe005c02c80b100121eb45db805d09de34d43bf40098f2a009c05d805b00ae002400a8c330b16080437783ab05d21ec2058c5c7004e02ec61e879905de3df202cc56301621ef423284530f420cac61980588ae30f6467d4017804e093c36f84c50f2a1bcc2b1860d0162016c00b8009002a393c3688201077216142b8805907561ef4195845319f51b7e379877b004d093e01386f3064a158c28380271826093c3dc458187561c32013c0bb0382009c2c08bb500a640d22c0c563004e112436f8e270ac506362d684f50ca501762d58652804f1bcc013405980ba016402b8d1b152a1bdc61c4027804e1c2402b80591e56050a013c7090b02009c05d818d0df51c262c0811d0675160602e80570b0204f402b80590de613240a14581986608a2013c05d00ae0ce437985630b02009c3848715089a1e3c27c8c33099208a2384c3390b021bcc2b18449206a13e436fcd6f0f4d009e1118737004e178c38440278b021bcc2b1833900ba016c39d844d0f1e13e4013822f190d009e37985630672160439d844d0f1e13e43d384b909fa1b7c31584ef0c522ee405d873705d2009c02d80570e862b345528a7d02d604f454547438de6158c19c85810e7611343c784f90f4e12e402b82270e86132455c474381761cdc174822300120054100473b81761cdc174822300b6015c00480150e762b2c1138201156d1cee111805b0012005411a822f0402323a39bc6f30ac60ce411180b100b611943f284530e6e08bc2ca8d1c8e6f0ce43f286f30ac6114c11180b108ca015c2ca8b1a8e2b1c5402d805719be08bc56f45818446016c02b858115ca1cdc39d85948b03088c02d8057001200543a186530b021e042ee474386720cc43a1453d824614f430484948e77002400a873b154e08023d1c235045e324a3c0c28b04011dde5658ab7044a2b7a3b0c5af0b451cee004801504051cde5f5822f0f6d1c5602d8057046e3002384c0bb00b6015c004801515ca2d242ee46f787c62a5a379c1c101751a0e27686828b97132c1fd43ff9afe30921b5c123203e415205ec4c30f7502ee38483370e12172c37b84ab0de602f405d83350df61c541b5876106ba1cec54983dd0eee0ffc1e287c087ff016c02c87df0b0e2bb41ff47158cda386c07e8b2b0f4d1bde379805900ae050c08e8709066e03f42e587c1161a1e9a379cb7d0b971c2405e80bb153e0dcc2e585850b160d8439d833514f61bca2e5c0bd01760dcc38483610e762a7c38a83351526162430983dd0dee1cdc2db85ca8e77017402d805918111cde02e805b0a7e160a38ac0bd01760dcc3848361153e017402d85c50e2a1f743d98737078a1ef238ac5910e120d84549832f00b6016402b87810e761e8c12681f50e2a0b24607832b19ad1e8e2c880bd0162017400b8009048e0be475987f701fa0ee43d183ab1ada0f7c245478180b616e43c087b2983330646af84a31ad1302639b8c1c9527016c02c805715860cac5494a9f817a02ec1b98a9f0eed30061158aca97d7015c3db8227155f08ac5574bb18b2a2c16609859095db02c476b4aa78b66194a54fc05b00b22a361948327181126d627985368eef016c02c876b984e33ca384c7090dda) (ReplayFast.packedGroup 6 0x1c05d8a7b1b1a0ecc11441ed800207040c1858d1892117433385ad0b7606f405d8a7b1b19060e0008c4915aa393c00380bb0a8a060c67d83b321be16b459f418380023124123823d000e02ec2a281f5037a025c0d6837f1c9e2b5430b81c103e204f418e8e1d0c120d341e88df303060ecc86f83cc830700041bf81f103ea37cc01084250a8a001c111837706260e741fc83f50a2a0214060829b033a00a40c1833d080a2a0434d832b1556031c32e8a9680030e8c00040179b6e26244d38ffd1391000600b8b1f0002005c541810b023216ac0de81ad079607b41c3801b04012b9e590822f1a45005e30880010d7a16ac00b831b06421a1c3038309023242ac3ca81bd038206b41c385a11b1a2b3e1fc84fe802f005c30886bd037a07040d690a7064601240858acf0b2616ac2de8ae716a52b3e2d582e90bb207b200bc0170382184435e85ab037a06b45f4813d0c4217fc1dd83870b4616848348ace95cf2b9c2f44be98c221af42d5831d1c3a42ac30383870b42168c567cae7179e17a20f6cde9085d0006000831306360c841848acf03da1654567c001002d02a61138ace8003000405447a78b8a168a000c0010b2a16443098ecf0cd9156615d826e80030004054c559015110be2d185a500f2028a000c5950c2237bc21785910a7e0dfc0de813d063a000438285af03f62e5c86485a707ea1dfa217cbcf0b2a037c0d6842f027a2c12217c31d1c66181c2178c030b52418c2c8442f83f610bc03c87a68d771aec5f78ab9045a329a35dcce10d7632425d3c04b0771195e6f68e21027607041bf866d035a001c32b8e7d0bd5195e3dc8656963f0c6c1848a830c06187c18981ec95070c74301861f15050f2e65c83ca95cf104c22f4acb95a20cac5504a7f94fe2b2c1958ba7188d2b7e618832b19f92b2e1958a9c9507070426481ad064529fe5668cfd07c63462202cad915be2b6c5738a7f080a1554758485190a22b2c1ed8ac690a30f7c1f38d048d2b1a54115822f15c11a56566823719c10a2e1458acc85ab0b54195832718450b565698cee80c30b5474f80608747388407f4341849203fa052ca8319da42f2014c02901490c8e822814286332c1431242f79faa0ee2166c61106322ac2158ce331c6e0dfa145ccfd07b2341a0f6c377038204f40978f7f189e2c7c668828b1ace07b41958d4503ae3482145c37d1bf2362c1968d20815307042648f7f163e06b414580a90abe04b41918c4f1d7239fa054cd67019608dc0e081ad06ee09c40f980a91a420a7c16686951ce61a8c5f4832b025e313a054ce3703ae0e8c10c80a9057e0d047738cd710a10a2e0e084c91efe06f41be8d8b05160bdc1588d0a8517132430881fb0516338c31683b9076610741c582069a170c9c6904ce39efe13246ce8b1f07c6398c6d64c859c722d9255bc00705ba0bb40d680c0956315a453c4a879a160f7468e4a839c42338a2b8c237046a08bc642448f95662adc1ea8ab0814b2b2c56283d5158d000671b80a500020044042848e805300a41f183dd19ed00a62b88d04802700ac014801295032a0454383d515052cd656c83d515b52b560e08ee68cf30f8c1ec8c388c932cd41bf41838306192433c833c95572b7c5558ad51cc22a4267dc3d1045119761ea8439152a197457f4ced8492338e0a08b308307060c66fcc9b0d46004a664cce31991335e6da8d670b9236b212ccfaf04b132b6226898884b326cc2868258994714ec1d5854a992711741e8841307392ffe1e8839c8d170eac345854a874f0e9c707474f892e050c0cb874e92e311446e4496f86ca3a1a3c7c54b0bde1222054c0a917fd1bb619b86ec82af1e3c0ab8024870b433408e8c5d070a282a25ac971096a25ba647c71b00fe0a62617c29d04e6201223cc4f3116e11e2376c6ed185e186223ecef508f91bb6376877b191d1bb619986ed11b511e62618e2b028611e40d7812c8d730d5c86e86b8991f36f430c4c878efe0c6a62bc44d11dd055e0ab81990f790e8e71b81d70851063e62b8781031d062e1d1812303160daa640c2b1044103ce079831c93033b541ca84928f3b18344c043858c120e12087c307021d0b4634782d080b31e7402c424f8f3a093a330c4f10cc114f627d853c98ff0acc7af4b238b662c8a12ec4ef04b90dc6036837098bb11dc65647b180e61ec20f0c01b03c1260662e89808f5b3dd43d64c0f8b5e42ca5b4c4ef1bad20160658efe9007303c5b444b1896231fa134cf7504d112ee40284bb096a200a629c5b5011a4192628c39d0c0215fa5fac58717e9249e1d583a9124d2a2e5458618816f02e405b477b823a407c821411382261dec19043858612044c1c2877e88fb11f44a340bb8efe1e5400f80ba821f043c3364c4983f230125bec15d16f930f60ae8c3309ca182431f4c3382ba139a613c63f0f151c36183870d0cd930768798252854b0a942828ea4981f0ccc7794c0185de09541298d79057a0dfa5ffc7a50639009e5ff81f903e2009a5ffc31b0642047c3bf457d8bd638cc2be40278efe009c18e4bfb80421e525cbcb97052503be07786aa80a716d40294bf789d6194a5facf3306da07040d683750b82195a5f5c2b504a52ee605a8462976f3ea484a48059e1620120cfc19f1d552ed68128e24972f3c6c14a470b9c42050a1e5c70b07961ee473c4b8588b6)) (q (ReplayFast.packedGroup 6 0xf4405d839d07d615442a68b250a763d74758425180ce1dec1d9814900020db42c6831f03c609442588d750a9a1c441d5853b12990c7e00081490b1a019c3bd83b303f20db4190831b061203dc21680650262249c2308d7507c2434a0fcc0670ef6131c0a481f90b1a312430385450d260c7405d813f015e118433c42d986c224b20a4c067090e0c7c7b3853f189218441d986a503e205243ac831d05b202ec0578e0108c21f2e09d82288eb31824301830b155505260f1825117920522388c551066e2ef2352c001090e3d9c033831f0a7e3124190831b01fa042c3048603155610b40a484bd07563d142444149800212c400086350d4a24ac19b8d8f1336052440344b1a02212f419b892c885b0ecc1b68619202210b2243c53f03f3019c26384c3095607e412dc1e304a318645de855083f3019c26384c309563124190831b01fa042c3048603155618645de8a8081ef0954640825080cf096c07b8487022607c40fc8067014a3c942ff897882270c8418d81190c12180c3038112890f096c2438f6707a212c412d900308ba03dc1d982290492188c301813b063912c612d8b31090f12c412d80f707660004243871103e207e43ca83bb1c023c943ac471187661c42243c25b096203dc1d980010c221f2c2438e4f07a21d6622e836d059a04e4124823b16423022243c4b10022096c30880f70f96151401084ab06420c6c07e86090c062aac72784870a962c9474387591a2e3ac2388c3210636042c08c813f0c06181c18480251e4a1c44700845d0b122c2a3e5c545004625e456786bc8ecb078c0008e4f158912c612d800101ee393c49342d98a8a008400e83f901d212c430a82d88963008429f83f901d205843158b0084bb2a0c12e80190f2910b65de8d7284b710b44d58b8d03f207c412d80a512f218143038545063a1e545b487db0eca2c9c3e5425b885a000480880f713562e340f1836d04b62654258425b971a03dc1d989ab156e0004216901103f207c41b6825b0c0e151418e87951daa04fc057845f0599096e216800101ee2e341d989ab156e40440fc81f106da18444bc90cb0ade02ec1fc84ff04b6050416644b19e4e0ecc55b81f903e218444bc90cb0ade02ec1fc84ff04b60b346f682490bd6167422a8b930961096e22f825b198e02d40328c1c935700042169011171a03dc1b68067076611744d58017177a35c24cac5390a9910b600080f71329019e0fc81f10c2202942d685590c0e17fc2a2831d00ce10b43ca45598b5a0f342ac85a0971b26ac18d83090c0e180c304832101ee2e345db800120220464085836d12f2044c3c08bbd1efe35ca5dec3a9075625da5c6c9ab0636181c30186090642046407b8bb7000240441b681130766117404f8017196236145c68d71096209e42e88b24976f00044cac9950c312aae30882d900f20fe405d42d985b205824d5c0f70991044e30880a50b5a3d6a07bc00106da04743fb831d03e21824301830b176e38b480889ab022631745558f2701ee3ab42898c7117a62e440b588111e02205a5dbc0010dd9121e2f7853b090e1d625c9cd311a9a09d45c94b21a1a62c7e1ea8d7496371bb48084927924614ec2a58e510756249c1ae893e9603169c6fd826e958b28a44914ab78b0e34ac5a985bd1a4925e62d589790b412aae01084ed07f2058254fc0bf01660be20b1c1630f152a5657883d91af926266e689a719962622541c25d09de431c0124191860e0d441a9826b03212a062458993100e266c5a1892e8f730fd41e6477f8a8a16a23acc99d1e12265a103cde3040d10b60398c6500f202bc055842c8e1b2edc80e469b84aa15b4126467987662c2a333c68f0e1905ee1a9817b00b9197602682f68cb3081c5ee814a8caf332481c42cd8cae0b341ec83e31af5195e6b88ae907ba35b216ec2dd154116ee3ac8b3e8a7b0f8c1ee8d4e8807100c5de8bd682971f5c0a583e507c22c6a0a5cb0107ce3662091c5150766385c5e081230a7a052c24a451589f613f41d944058f720dfa000c1b500010d362de8b53153e34aa191c003076d0b7662583e318690b3657583d515dd0006083800081ff0cac00aca950cf2345454b4001802a000407f4007849608fc71e4001802a00040fa8e43000d029603c83f50175001e0e080a51efe13241248657000e0b3422e83b31b5a36741ea83d11b4d0b361248657014a37b40e08f7f099201940fa81f1007e119416e83b900421514166837f057209bc09d866c85bb36b46ce842d07aa19ac6d340079bda092403281f503e208ec003832305ba40b2191c53f06fe0da46f980850b510b760d68a7a83db2b1c1eb8ac4830716bc77b40158002060c18d8687061200541778bf50c9100560008183000e0c6c184801504aa09340f681bd035a163410a80c083db393c3244015800231240c1800706361dfc184830b0c0e1a1c19082e105ba409c166801504a2088409e81c103da08a433585750b5100560008c4903060c6c303830b06121a1c1709027059a001c3bf83230b1a00540e081ed045219ac32c432383062cc400ac18300290b361d987810799060e0008183035a06f40e085ab1892001c05d83871e5e363472b41838002060c1668253000e06f40d6837f057a0302166cab7000107b622e83631b19060e0008c490382060c2c684c903da06f40d68323059a) (ReplayFast.packedGroup 6 0x16942a283fa83e3303c021844282c7002c0b14191870e168a0b1c01d077240ea0a8c6171efd052611d8142824713cc3dd83451d11043e0ad8c27049d03d61d686ea81d30d4486e837280cf13148014027832e31da00bc027002e2a52013cd6d15d20f7c6b9401787ca0f5c5754007800e06dc0038fa1000e005c0138077001600640338a410c5610ba00bc01700ce001c85b80110042008c6c685ab085e09bc81380a5816a403200bc01700ce363200bc01707a2029200bc0a50716001c1b5800106da11743768e4f1efe132480880171b0902ee30085ff073902960088021003a008c03380070a8a02942d0877f0c5616bc13780b5017e026c08785190649029605d80670a8a02940748007071a0dac22e800106da249c6c08b1f1b0d02ee1a0838d014a1174033854501d2001c1b5800106da02ec16640e98b123b22052c38d00ce001c052836b08ba16342648112814b0e342a2836b01d202942bc40e986d602947f59006814b180c18d84c90149019e003806701d203d40138a4100ee02e4315868516a63b5207ac06701ea393c1e840f5800e019c1c5836b072a03a4000836d0dda404407a81f081d301e41c9802680cf001c07484fd00cd043e08a836e81eb13c45a48ffe81d303a407a80071892282c08a86090c0e3c541d9839d0f3201dc73b8f7081ef02d42e240e980020db4003900701ee1bb4808810f024603a40a4410f8002001c07b86ed20220db400086ed200e184408781491c2e14542ea814104a60afc0d9414986d60522087c5d301d2145431640f7800e401c07b80a588ba048c05240f782a212ac00390071416043c70b814101ee38f410a81b282a312ac00390070b1a043c70b85c30365043e1b5825a81ff0ad417c40f78b8a0afc5f540f5800e03d408a87cf01ea001c85b8a0b0c063c940009007022a01e4013838d07320044010859b06da162412485c5016a0fe404d836f0eca03da07ac007200e01e4013838d01ea395c05240f5800e01e4013838d06d61322074c5d704920b32052c2290492044a050c36506c2247a003c007031a0282033c6111dc5001e05280a1000e1a3c0878023207e0c1c624800101d218fc5be806681d30084183816309de11ec28c84e0814b028462480a48143001c347810f060e18440748393000a0644050862501ea2d4c30a40f5800e386c07481910142189418386110d1e043c00283950cda312430a8151027619647088252814303d40748191000e0c1c308868f021e00141ca83930cda386c81f8001098e04fc09980ff014205441298b5309560ecc0108a9f0f16058c82c84e11dde1dfc17e8619177a0b74680832d1ae9064600383070c221a3c08780050ad20f4207fc4c70c2903a607480ff01e9051e2d585e681ff001c347810f00420c1c0008611035e1e2c82c86bc81d3001c70d83b301ea19b462480e90d1e043c0108023060e000407f865700ca1184089c45503ea36641ed8d9281ff04fc585852f1bba14a4192816281d3001c70d83b301ea1a1c12480e9098e3b4c11440e9800e1a1c11e82491c360ecc624868f021e19b418380010c2216342a080e91da6051a074c3b30042008c09980e9073a03fc6ee83f902c503a607481631bba03fa07ac0070d1e043c70d86110226064479286010bfe184c1d980f50d79064600381130d1e043c18386110322097412880071c360ecc3368297027e0b647bf845485b3019422f429784a2001c70d83b30992195a128c0070d1e043c18381130322386c00086870c220924128825d8c2a0012128c3b309922ed411441918d0e1a3c08780010b0e16f40c8839316a506465da857c8227001c347810f004619b470d830702262ccc0c883d108ba19e409f813108ba0ecc22a81f51a020cac61a41f587c20f5c6d141918d0e09241e8845d1c360ecc1148e1b0cda04cc22e80ff876600a607f80288227001c70d866d0d1e043c1838611022616243098f6707661174002813f1615044e003868f021e000433680fd0d0e386c1838611076611742648f7f022611ec0a387d71bda08ec0c880a119ae1bb44c441918a820fe4628414784922ac41144113800e1a3c000810f004240fc183816300cf06640c8400780ce07d40038b31052e019a07bcc93059903d627f83f917fd02ee16c8ca31245001e03380f514fa019c824830903ea001c17285b321623c4c14c82610b0e042483d40078002019c0fa87f71d6603f408983b301ea4124184836d189216bc63a80bb01ee09742d780fd02260ecc1b682e304a2051c1c9800708c20b3207bc58d027603da12ec29902121ab434d82cc84a30b8c0d78a7a81eb019c82480f500023124184825d03ea1fdc75980fd06da044c37681f189923dfc2898ead1b11044e16c84b1165503d603381f50b5e03d417290b11e260a642c381091ead03d662480670b5e31d405d81f50fee412430385af0002194c27f83f90b4e1684759860907660e7407a8dcf1d9604fc7bf836d1b161864808406780ce044c0f881f9898e400a0f8c11300ce18441e7800100ce07c4624809f0ef6249c1d9836d15162ef43758b87130e232c03e881e83e3019c3bd81130b0e0ecc00086ed2022019c3bd836d02932ef46ba411380ce05243bd8c49014a1e1408980bb03e215142ac4149829207e462480670ef60ecc1288b310c42078c30085ff0776))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c31c8bda855317b42c58587177a0ecc3b58395055200440df809905321f6a3b5cd531976042409d829917321dac5ec477f9e5a26d429b84f70c5617b42c58bbd07660f6c3718d4f045232dc084813b05322e545ea876b84f20c5444f46e38a6e18ac20a85ec8807002c00c86e30f261d1c3d581270206100a37cc3310672241a377c881066620ea359c6b32146241a330ca8d0ed5195e1f383df1af5132e26585128c731fd444f41b983720302302c1ff144212ee7f081e71fde227a1fdc4a906523a0a1b7c4c7099e189430985908677400c2c5814118010b7e2c583ca858b16ac13382e918d63b1440d8e4b096e011418681d30f6e1dfc3c4429791820b14442426f866223c212ec4bb04b9094e14b8976830b0cbc41d414790c60d7c42940a58cc637b42f4409181a63c6a02ec6a51d59016e02d82b900ee06ca02dc091036e16ac02e805b014a0aec2ce85bd179600d42c98639028d02960c28091036e16ac0e88af900920114330826f179e02920c2caf9009a016c04885ab00ba061457c859303fe0124308836b063a374430186ee830b2be400881d1000e2bdc04881b70b56016c1fd85a10c0a41540a3cf33000e0b7a048c5ab09fa2be4026804501221be40228049001a06141b7826b0f4101760db814704d6094c02e800700b6074457c8c0b15ee39bc008803f0cc20cec27d83fb16a613242efced50cad0cee0e8805d000e2bdc135833a85bf235c78c814f1f3619da129c07709fa094c5c28155030a2be2129c5b101222be202ecae3028d016e02d81ff0b1601740a3c1d104de2f3c2df814680bb017402d81ff15f20114024803f002218341358fbf0cc20fec5a98d790b56162c0da82531e4a04ac87a405d80b607fc2c5807705be06ca02dcaf900ba2bec024800700020744179866d04de16fc02d405d95f6177c27b805c8bbf16ac2ef845e95f702d41b58bca95f3074410280071bd11d961b4835284f73e743b2827a8daf17c436b8b2c95c70dac0ff44158aca0f42209c41308292b6e6ae8c15093e3042567c0bf159d0ffe72a83fe959f02cc17d4ac595d60f6c5774ac1800e075c07482bd08512aee07482b308512ade06f82fa92b702d422f45838d6a160a39cd0010e7124b64a88969125a256a39cc86b10ee1ce44404ab589de1bca558ce7906b63a0a557c4b320612a061e88da494fb12cc4c4448f84ee349a128c251046208dc24747a3950208d41188ae2815329f43d180a8955b2e147e34aab8f0210c2127c545049d1bee1158d6a849f1bec1274aa3934a040c40f47f5916a040c3fa478f875a1e3a1f4c4b907d12a3e7418aa3151d2a7e2dc8c1e87d30eac2298e6907d12a564808e9111ed2a2e1d5885695070eac66e4a81995208dc55d4a7d8f462aea2b8ca7d0ae22abc5564a7d8462089c11a8ac082e716bc59b81e3053201ec0b94a4189f604841e990548ddf14fc7ad8e0d0ddd26ae1d588e68f1f154418a878e92570eac495498988a63e424bcc1eb145122de22e83b3116d24b625c8d549257152c2f78f40924f19ac5f18432923f12e42348af8916f2ef444c84c91efe365244ec58d1b6122666db8cad139118f631e8577039233a438481a100111fa62628f668f9f1f6c3e787db14521fa41d488aa8fef0e7c3edc7db0dd6232a3f4c1eb0a921c7447844638b5a118a3edcb090dd624623ebc45316791f3e1d48986832316ac0c84325810a10ba132c26506491f1e11a852e8e7b121c0a1415987560ea449f409189fa024474540a38c0a028c0ac8ce88cab0fd401245738b5a13f42b98654864b13c439e83248ef70744126465587ee3eb230cd09f14bd12de0118efa88ab3fec1b440ef87ee03ba064c4b7000e03243bd84550c3112de30c80c9096e1aca134c26704d2170c338830f03dd09a61338d13088619c403980930e86195413447b984ce03a23d8c4671bbd1e6627790c701111e1679790f081130fdc0e686df0c0a02223bfc267088e2c3c1b447658b6e095c5c145c384ce1b4c2e180e88eb319b41b583070d7112261d684888e2316dc83647018996383236bc2571b891ace19990a08d4b032437646939ca2235a2acc5ab0e01032606481c100021562342c83b113231ec48145598ab21862064c3330c32070400380c8897b16ac2c38afa896b12f425a4281858e0a0233cc53b1ec919c62a287b880af11dc02b433b9ee206ca192c5a506490226044833a8cb304ec45b465581aa1ec227fc257156907c61338c0f09fe07c400680110d0617543038f070c9d17561fd81cc8ba7183c2d787c687371bac36b889c86230c441cd45a580ea01e4272417b860e05ea2bec7d51f4a15a62db87e8844b19c41128ab28ab30ccc19c8ef88a7b0ccc064c4bf1fb5020e06480828a5f1acc64d44ff981e011c22144b18286065c096448781b24392231c3f7167d115625e839c885b25dc03e88b4873b0ce47e543998166118a184c3091f1d0e5632b85d704510e4e5dc8ecc844b19c4563822515b50c2632a896d0caa0c221b5c00720d10d06085811900490c7e0a28f8c8317001c0c54309858e229a17ec5b3016a0b6c15c8b97052a108c2f442e3800e087471f905c852f0a5c4c242dd917a01f44bf42d9866e209214bc4ad12fd097640e8807095a204212dc453162509466ac853d1669093e13386b8842b113c20741f58b46) (q (ReplayFast.packedGroup 6 0x1a1a28dc1030e2d10b628d83f30cce24e21f9c3f30c1a169421686130c4a1a546f7451b800e146a34ac9350b1624dc33c89308ccf0ccc46943f387e6234c333851b8a3621321f9c3f30ccf001c4698667066624e2333c58b085a18922d2c42d0c41146e0008335124110b649884c507610fce198884c87633a4438b43579c5a131439e8601092d0b7616e881085ef27a4179ca6307b22962077c6970a35028e27c80571daa36942898475040218f41a280a301dd0b660eb8e37052509be216807d20f9098e198890e84bf09bc435424f80ae0ec2100c3f70b6213bc31685b109de17ec61984e10402093c69942018bf613bc2708c330402093e22b8518840317ec7d6820109de16c40698e52840316c42778201187a3104316872f21c6093c14c8293011a097c0048b850bd1093e10085b109de18b4620872f187a093c131825f050e1daa131c5fd0a021cfc1a84201849e16c427784dd04c618b42fe90e30c7e0d4c1ab8727011a116c1004263849e0fcc26e807909de16c400f800d061e1eb431f83570e4e0bac12f808d05322ab400687aa849f13bc2d28088840316c414a82991f8e098c3d941d594f61b4a0bacdf919ca0dfa01dc03b043204bc16a403b84323fcc1b6803b0d0e055c0ba86410d2905d601d836d0cda04bc1b6803b060e282c3368175049e199a0bac03b06da386c18381750cda03a45058ff30d0e190416c82c10d72012410c820105ee07542bb846114fd0b661b6803b060e282c0ba80e91c36086484987df079e27b41d98ade82eb3fcc382415785e60ffa093c841065e217a01dc1271fe626fc0cc837305663afc01d803f05222d943e7833506622252093c2190d3a0ae41598695024e05d40ab81fd801a12c20f0c08f0529055e093869d05660ae405f8f0d06da055c10182911da2188457e86030f15055e1b6869d05720acc10c8695024e02e41608ff303fa1f3c5b28097013636340ab417582ea07840fe8c850f9d078610182911da21aa20bac04900860a443fb4127803e003c10c869d05661a5405f8f0d06da3fcc1ad909305b212c40ba86210fbe049c2ff861309e6078442f81ff195e3a1c69f42d9865e007c00782190d3a0acc34a80bf1e1a0db47f9835b212612c431085ff0c26078442081750fbe049c27981ff1d0e32bc42141758046006c00781750f79086610c82bd0d39086610c82d916620b6410c87e30fb6075c37290170f9e1884312861308823d4c10e46e58fb6211c3fa86e48fef2d943e747f583ae3e223e7c823065e2092372c2191826087216cc7cf0433075c10c87d31c7e0afc83687db03ae3c343db8429108e08647198d4b1a5e0b6413a8b8f008a3ae210ccf0d200e1f6c0eb87b70852211c40f90170dca086405a82d905223b44350832085b30b6441946e58dca003c3fb47db8fb63c343fa88719c66207e82e8df88fef008c64347f583ae1f6c78687b708521fd43fb8231103e075c3ed8f0d0f6e10a411d8b1b15e1207e58d8cb28fef075c78687b708522c6c6a547f583ae1f6c78687b7085208dc6a5833920211f6e3f187db046e08d43e78ca68fc7304c72647db8fb6304c10e821f001e02d475f47db95c208c455c87cf982638fa3dbc36d1c6e1a1a3d5c3231d451c5e3d587cf0e2d1eae3db894a8e2f21c43d587db1296393c38b88b105be1e9a3edc871000e0cbc47b47178fb623dc3f1833112f21c5a3d5c9a106660ce43d5433b9c9e0cea3f1c33313411f6e3db800112951f3e000833111ed1ede19783350f5723dc0038870841f13c410747a7933a267c3d587a711611eae63d8871000e25e447b47a7933a1e9c54f88708f4f16e472483a08f432454198888c8f270d0418e47899692144a3bfc2790a5d1dae5c28d328e2f21c4727899c841f056c10746e3865e20e2132c5af053200e4047826484f712bc359425b9042246a0f4c4f320b5079e0f3880303d2001c44841e983ce0cd44b541e78fc6079c12d893b03d209ec17483690d83099c069867c84f709ec0f3436784be0a520f4c1e703d209ee000827b123107a612d893b06ce000448c81e70b5e099c0f489950f4d096e0da825b1386331440f427b87421c5a12dc1e70b5e096c3e689a484b7079c2d78365197e18d42db8501060a1b0412b8987165a345a0f3c27b03ce096c001898684b707044e3844d0752232c0da86cd103d079e0f380010f9d079e0e0827b138e232c12d800703cd096e48c83011fe2272c3fb831701fa1a0c4dc825b138509ee3b586e283cf22444e582c703ce153429c827a8ed706d4551830106263fc418b471786622242363c5050d8e15a62b4863083d3078c0f4803905c22242371c0011231195e3dc844705820b421f8c05b1a550e8e28384b30a41081e2088ddb07e211745e083b31a6e1d4c38b414b840e052a154c0070745027604e8007136a3cb41d182a88c97195c5624403860e03a21ffc307157508b668c8d65045a2c5a04ec6a50a6e18ac4da8f2d013a0ffc154c3b305510ffe6f68e931c410aa60a584150729027604e82a905e3070478642a985521892172c3ff0c950aa620a8f2d136a0ecc11480d91d7e06bc0058386813b0aa42ec86250a6e13dc79682a905ca02742ec89b5076613ac0898e0d080606bc17842a99e5a26d41d9853709ee18ac2f6858b177a0aa43bf8cbd0dc608a4084813b0532) (ReplayFast.packedGroup 6 0x6d405480b10bfe180c60983bb06620c4c2c582c502e63d6451442c59cf2355c162819905fa0dd20b9c58b06263c8c213882b0fd60ed41748172884f162c5588e511c5e209c31e882c87e702a429d839f0a950ed641582c510910d5e36e80a886330c9c325428b8ed634da0f6c28b03da0f941ef8cf6825304ec24b40a9982602c409481c101520c648018f2306ae0ed44db88c90a0e1cfc1d043b59826188409481c10152180418c80b11e460d5c79081e308a61eac45c81830902263c0da81bd00a61a8424b4357936223141d0835b1e0226f474886970e2d0c6609480b11e46070460983b5111221f467583b50c42304c41886f502520c4c2ff8603109e0b163e282c5089619cc22340a98252189460980a90632162c1ab839f161204a21dac33102510d5e1988830863302a41cf81c1025218842ff8c1306322c2446488b90966141c2298719162622a423188be86332c2446240a9838204a405886210bfe304c05482e107420d6c18c87c50a2a20640b98633211a0fca18cc621038202a4801862506ae304c1d0835b0632378c0588601076a114c5f28bdf096612e41ef898f152216bc8338edf0212092477b43b59d0626da1abc45d083a1bca18cc0a905c20e7c0948313182604ec18c80531782343c32443198a362e9a054c1c102520c4c609860d046a121c18c83570a360ed43798ab5218616d4213812f0a260a948738e4b053202a41be888910e621f425682d48a3706d46fe43578632121c76184b0863318942438c130b22014c6ab8d37092212c2094c1c100020fbc09484b3000204a475d83ee825304a46098903020e263a094cc13025200044814129800202c40e08a3707dd02c605886210c0603f418e8c1306ae0c6447c8e9102510c6628d8357025202c460981c10f9e1c5c4b985070b460c644d145a386ae1f3c60980b10c4a162c2d147cf8a3604a40588c13020606d41d387fe8b77141c256851e8a370d5c0588c13036a16ec0e0851a8b7714742dd451b8a3620622ddc357036a04a405886210bfe304c31285070b761f3c2568f390b6e118c5c185130cb6402474147cf8c4a304c058812906ae06d42dd8a7d134516ee2c585a302060cc43f845a3866221ca1abc0fd06ae03f43108601092e304c35584950c56377c2ff85ba825302c431080fd0c02304c094898f192e377c35589b112f60a941ab89b70633114429141298c42180c07e831d182602c44818103036a2032058c6210c0603f418e8625016204a418c858b0b4621b419888f28b470c6407e8356863304a405886210c0603f418e86250c02304c18c8c971bbe1aac24b85911a6e168c125837f06b63a1c4d98f091359168e07e84b0863323cc4c885911d0e0d6c1d08979115904a605880fd0252400c18c86210c060c743008c13078a168c64b86ab092e0fbc28989091bc612cc6d245a38cf223ea18cc129200602c407e86210bfe180460981c10632377c38b847f9ec2118c7178998863307040949003016211fc18c871688ff03f40948c130c42180431284971bc634dc2588135048609241e2831519160cac5fc43199ec239444ba4129816218842ff8601063204a40e087171ca238bc432863d10dd04a6310860301fa0c7405883191826082c19881c10e2e11fc8058c7b112e04a438d81350e162f4223fcf6111f50c6607e83191826188430080fd046a325c35585130c060c74105833107de24242598d1e8633188430086ab192e0d5c39785b91ec23da444142359ba61f6a094c4b1003e392c10e8c91046a2b32058c1c108fe188430180fd063a18942ff86011826183409487cf07de1f8c41d820b0632402c1d580b10b56168c2208f168b4733f468f83b30c7a144a058d00b04163de460f85b7016216ac2d183b30cb633f218cc1290f9e188430180fd063a0fbc18c87e3a0061f5c48247cf8252040c3e79003036a202c3eb880e8f9f040c09481b506621faa094c12902060ddc48f81b50f9d12a6198872e8253188430180fd063a0fbc28384ad08d203f46098625095204a40a1863506b60cb456982430fb739341bf47cf866208221abc6250c4218046ef84971a6e162c1ab8135096114f654e8b1d094a2c1a064c0c90a79185e0038fc08a7b14f40038617020e36ea30bc617000e0ce438647bd929e3a444ac47b987561bda3d9c36b179d1bde37b8ad9045e336237bc22b0ded0066096801f003200345fd47ad8d4a079a3d5c4b31f211dae00f8019021a3b0a165c2cb1f7118de282863685a316dc168472f8e5e222c43f8ebb0e5e222c259887e866f0cdc75a8842866f0cdc07e811d10ea1cbc44584b916550cde19b88930e5e222c190831d03c6180c716887509722a0a19bc337000221820c8d0cb032103ae06b80ea82030384080473d8d4a246a397c1c110c23f143978843098e2cc431081e30c2628a4447472f83823ad232bcaf3045e33ca2dfc3071aae195c21d87b905fb16fc17e471d9d8a091c221469d8e3a0fbe1d889130d3a244454a8e5107de23aa38ec6a5122915f638e83a90a7215f2372cb230d5316dc67f43b18d522444352891512020ec426286eb1db20e7c34b89088d731aa4488853b0d4a24542a5854d0756226c03387168d531a9448a869d8c2638b454a46958d161c5a1b3c8df10ba20fa16dc2db06cd199e4b68ba5000e0cd444945a58c82))) (q (q (ReplayFast.packedGroup 6 0xbbc401406b8a7e0722034c8f10ff201f444f40598d4a0e0c0b880590d9201a402c8171065e1b22034c6c3000e0cd435f405982e201643bc80690e8a001c19a86fc80d305c402c832f0ef101660b881b700b201ac034806d07e60ed2036c32f0e69016670f805880d7016403584090ff501a602c860d00d21dbc0358409169501ae183810e80d3016470f806d00e2102401a83430ed10166034805900da01c4035806f06da022c047870306c231b46968b8b02fa02543ae82c91a920abc28440958c1a1af2047c08b00da01bc1a4408b80da022a034c06d00d2022e73d874880d301a4280808b000e403c1d8408b80d21404197900f0e4501a6045808f00d201ac037836d02ee2dc2047c3611d39022e03485990c1a05e4316406981161674045805900da01ac2cc859f011e2d74641806918fa02542b18c690b921dd4807875c811f022c2cc80590816023c306806d00d63b9c70a838908e615bc5a88b5f0aaa2d5a047c08b0b321834036806b011e0e245ad40958bd212342f2858b1d2d023e045859f0b32016428d808f012a17a424685e50b16384a04ac5070f7d023e2288095011e1d9c28285770edd025638385770a0a1c3a047c06b00de09f2045c06d00de3184045806f00da318c317836d18b5022e0ce860d0b2e0e22034c41701ae117a02cc05900d20dc4035807100de2dd40aa808b1dfa2e2a045c07100d201ac02c808b012a2eb2045c05900d601c4034815506e2067c5c5808b02ce2d341078ba9011e12945ce83d100d601c42ba832d16d50256107809480d3083c0aa808b00b203e40d4819d04ca01ac0378069033e2dc41bc815f0d8a0c940a981ee86f301bc035819d02ce2d145bc8e0d1cbe129404741ef9f760fd40f78ace864b0b5c1758ab684cb0ad433e41a982aa0db402c820f064903e6107815501160164035859d01f2184c1b684730ade196c1bc83c702ce099207cc1550116167430681a90bc20de458a80f90c150de6107805900da01ac5aa426584ca023c035862f174612945a7426580d62e445c48b47094a1ed428287ae841f022c2894155869e083c133808b00b206740aa82650c9a3b12192c06b00de2dec5bc862f16e1099603484431d8a099c827843b033a166c0aa85d505ae12da107c05900d601c4037826716e902563178ba8811f1db41af8750811718348024059812a01b403880590b6636cc3fd808b0f0e13543c1408b80da01c404587c306861c5a045c07100d60fcc526879a80b301b40378059011611fc26c877081171154045808f00d2193c2d78267061e0c941aa405988aa025427885730732083c3ba878d089a0d8404a84f10732022c047806d00de317c63782b908c601640d38516841f0254036806f041e0f0c1bc845318be31bc143828505722e041324379812a0de4228835f0e950de6036806f18be0a141bc8c6687332aa41cc902a87870f0c3b34573841e146e3b8806d00de13661a4842c88ff01b403783f30ede0d243aa446380da01bc1e1877506921d7222ac17d0f890f1e5b68bb30aaa2e821d8c749066a1ba20b8c3b102e20eee26380a2831b13d43794171878e1b841d884550e3e0eec3a28007031a1bf43c881710b560a043f343bb862610240b8c171076201b4038862d16ee13cc1dd87c882e3189c307817088ab0ec42e985af02e31ea41e386e1076201b4038806b02e20d0c3a28bf70f91109e2d7826708a90f1e0dd83b087770d0c3d443b187620eec1e387c907e701b403884d4878f0f1c05184c50f363b1c3d743c7814613140368071068637043cb43bb87621f0c1dac7b500da01c426c43b180da01ac1d8860d014600041da83ef098a1c5c2048b4b02e21b6a1dac0010c1a0ed41dd868d169613bc1e386cb074e1b521e3c4f109da1b3a1dac0a30956102434687cd09de0f1c1da8ebb0f2d0f1e3968729074e1cc21ddc00108110ec600083b10dc21f641dd85730f2210241e383c30fcd0f1e0ad84f100d201b4038806b00de18b42fe8a11142627bc3b2859d01aa035c2f443bb80021d1472e876287630ec4000874487630ec4564871e87630ed41d887a8876b01b4035817087631f64038806b0e421f9c1cb879100da01bc3cc83c70ec50d5e65c828e85a70c1c56041b9800e1cf20d5c1ab03710b162d88e84851f01dc03c80b918f105ce03c865482531a9445e40b1851e0e22054c3b30772011c16940a3836a18940b980010252028c2c587330c4217fc3018c13058a1a12051c62502e600042c58129015202c460983570dce0f140e083ef0a0e12cc728883701463c4441c43578c4a05cc000858b025202a460981c107de08d410583c509660f446834173800204a40b980a90c42180c1ab87330762233c743835b06a206b41bf82af037a03021d8c17312de02a21abc173015204a47b081c1076105ce0008173025202c40e083ef076a0d5c47743b5a0ce28dc47d43579ca202a20b9c12900022412094c17306ae02c40548129076a26441d5853b1dba3c8c4d68d1711762ad44be43b5825205cc60983b5095e12cc1dd43b598260f440b9835702520ed405483c507e618842ff8c131b222c9423f83bb83821e9a1dacca3015104a60b983f306ae188430087bb0d2e144c12c8b3b025211741da8b1d1b560f8c6cd43b5876a0f941f08b18876b365c1f38afe82e7188430081c10c4a) (ReplayFast.packedGroup 6 0x88c01880b701e605e42ca40f3816e070407941559d06022a079c33101e61a740aa835b002e3a0c0ce415788a6315a079c001016f06440aa836d016e0b041b58402816f055c0c88155016e0db4343866d0092042c26f83070c2203cc3098a791e09076e4a28281114d064600b80310446164419883350672239430984cf1c5a057a0acc8e3153e23820aac031002e088c2ca8017044600c40aa84c51609055600b8159066a1ef40ac801704460dbc0af833502aa1c5c4a38ceb032224720aac159002e088c1b78155066a0fa40ed82d5095e25520edc4ab0d29057e00b83350662238c46c83e90d3905660798331000206b400b80a3098e1a740bc8155033a141c28c879e82af00c400b82230b21055607982230062005c2c88613026e188209cc131190e07cc3ca413183f63012079c031002e088c2ca40719b0a0c9c68c4031802e00c41158227064e01c409c80f30cae37b46a640f3802e00c4113832700e204e4195822b044605545728c170262055c079828c82af0554018822b0656109460b4155802e01c463f4139844632ac2ee8cb5056638c2038c0310656089c03885dd026a2ff2038c031065608ac038828315ca04d460b407180620c9c19a8331044601c409c8f0d1606236c741869c827301c4018832b0456088c09c81571d322b940988c16827301c401883270456005c11186610cae353409886af063a0ad4303876080e300c4195822f045601c460b8ded154101c6038813515c901c61be8031064e198409a865680630cc409c805f192a2b940aa8661025e2f1c038827105122dbc062803101e23162038c13900be088c64a81ff000201c20aac0710272017c1be8ae480e304e402f8ae5002e088c567864d0272017c64a8ae50446005c17a828306720cd4198865700e223941ff901080e304e402f866104462b9400b8acf05ea055464a833506622c0c03888db0a321a742838d2282730cd4198822315a205640af8f0d1606236c34e85071a46144c70c8661026204e469086ab095a23620afcad1026a056456882230cc20db47f985a482b306f41118ad10c820962050c33903ce005c1988a9f0e7901c60f981fb074a1e5200bc0710002005c03882230142047423c8339066a25a470d901104463a0c7e040a186720cd400b80710c22254481780a10ee625441d5892c81430eac69e815e802f01c40ed8603002e189485c8e15002e01c405082e315c9028603882231c9a1774050815786da3fcc0ab40a18446393403881ef0cae028469c8922802f38541e88071002e0aa40ed861b03be38540388611066a0b8c1e78159076608a42f186f6802f076c30d80710446180c18e803b03be385419a82e30636005c32081311fe61c241e8879f0fc2127c4a384b912a9005e03881db0c060c6c70a82e30c36088c18e803b1416077c10583d103da005c553865c84170db47f987050fbe100a0f6c01707661074105401783da0c9c00b420b863221420edc07103be133c70a833503b625944ab8ec71299076e03881df099e0cd469c8955043a3dbc0ed833500e2251c1d5820b1c2a31ec4518c410b7e0b8c1d9836d19cd0876038863503b70d6c050819186d610a2038c33106720cd403888e51c2a238469c88da80e30cc40ed807107360cc40c881db0446164c0bc8071075623e463d8896841f0ea44d540718322088c0ed859302ce39e41748ab5035a06f4393807083b70cc40b38339044638540ed84b703fe1c8417482b111fa3a8c71087b883b70ce41118e150662059c0ed889f0b7a38ec7f1825e83b7088c73c82e90b662f4416c871b0ae10646111834d0446083c0eb821f043a02d405f81db032109662ee8cab06fa04d4330420f86620ce419a8223041e0f2c0ff825909763cdc0f3425984460f2c0ff85dd0282028a107c8e10416236c1e88b4083df1a1c3d9842883bf280471641a987561b620bcc4c50145059e111816701460cc419c808b035223f40e08178835307040af816701460cc4111808b0d3a140c25981a9025e144c62683290c6906a60d481670e9e0a2c25841a98446196427c82230672059c051825f06621a742268df702bd067e667831517cd059e0b384c7098a12ac0af8331033e06a447983ab1a7906a670a83310d3a11c41988f411a7223e20cfc167098e0cc434e84c50956057c0ce8503033e3eac47d419f82ce131419884c70d3a06740af84711e81067648283e911e505f67c88b090a9a0f540ef4167866207040b384ab02be088c34e808b0992140c352859502fa113400188f082fb147c34e416784461a940cf8167066205f4261819d11f905f611186a50f420f2c25d81ff02be022c281851319a5059e26386d121a205f40b3419f82be067c26386d121a2059c12c8a9f0549059e11181671c7e39340a087a2833f088c35284ab011e0cc40e087a108a62af4483419d9d22022a0bec3311211059e691822702ce334a0afc3390662057c00082630146131426388ff11ea05e6763869c82bf057c19c833512c6133c716894902e32574763895282bf0ce419a89630c26057c19a8d3912a5059e5738d231bda1bea0afc33512bd055605780b905f5054e14b8960821f21a41d6886e81f33e7c7cb88a481af09d413c8c98812b23541988852811f12a439e408b8df21bba038c5b30ff62e5a037c3ab1e3101b600385870b16)) (q (ReplayFast.packedGroup 6 0xa9c7318927036e025a062c09b03f603142f181b1214903164fd8e6d05ed026e125809b0c1a183c4fd8a631cda094204dc23f049617e42fb83d10af608bc095402980fe0344014824b14d900a6068806d00fe0314138809b13c629741ef8a6d14d2090401440d180da01fc062827101a2026c74a807f04e201b406280d1013609040bf80298c1e1834264807f04e201b4062809b01aa06dc6b08137005105fe06a860f04523b0c6b0817f0961034631486271c8603440f6866b041741bc21541ed8496298c125860d0c1e0f6c1188a7283af0f1440140c58c52183c31389f7018a27cc1d98927086227d41c683dd077201044e640c587c627ec12589cc80ff01b406281d703da01fc38d89f313ee0f840a089f883db09c403680c5029a183430881d9833a274a0a6c6290c1e189c0a689f707ba0f8c4fa89f3124e0eca0a6c60d0c2207b4306861107ba026c0ce8a1a8137035431486270cd641bc215814d0135075e53689fb0e363a544f4818da0de0642062c27103de0312036c06d0c1a183c0c6827100da183430786110d4a12ec50f90851e190636264860d0c220bc2062c6a503ad01b6105827100da01ec06281d914c608741cf818c83b30abc0fd86290c4e249c33586b507a22d4c6ee418d855e18a430686270482178c2c681d91bba249c219859d21490316036807b0c52183c31380c514da298c49383b314b20f8c1f089e9028229ca062c06d00f618a4306860f0c4e090412580c5086a063410b89dc846306dc264418d8bf2189c66d866b082a1682062c07b03f618a430786270766249c51383270e2a292a036c22300f618a43078627077e01b402f80c507b20f7410e8e9514a6287412083b3145610c475086431c8a16740c6421d855e038c118821d14b101b61df807b0c1a183c0368237043a094652c83d7047729cc29a84c8846f038c15782318bc60be4852822f83820d8a036c3bf0c52183c313822b0496278c1ea89dd076610c41c68ba7139e41dc1e2859d00da4292115c6290c1e189c53689e907aa29641d98ec3219e0104555421d83f617e43078627076610442d081b180a204ac0d8836284170874105421f84f63c6210ec6a50c4e183c1d98ec3073e17e430686710b4e0fdc5d383b91e86010425884ab090a18343078611161223f2105c07b0c52189c1058227124e087c10e42278c1a183c10b421f84160f5c1ec821f04ee287c0a089d2843f28ec0a089d6843b286c13b8a34842f1a945de420b943209dc51941fb8c4e01dc2fc80790b4d0636515818d0ebe29ba0f9c4bb143d0176306805c83df183484741ed8d4a12ec50e41db8c1a18447e141d98c52183c31380e303b2058c23041d98bf217dc028858283af18343088604833b1a9425d419187c629620c6ca2b14de155452e416793aa277c2aa89ea82bf0984814867c82af055c34e41599dca3c220aac30d0931046627a816281e712d412940a99d4602a2076c4bf0972266a05bc71b17a102c605880b712ae001c1978902816f03cc48180ed023222e40aa880d1e46040c05b415581e6240c076815512f63dec3c7898e82ab0d3c0764119823203b4002887d05be26dc4d880ed014612ac7da852112f62ad41524119877603b6076890301e7001c05840ed8666079a05bc179131d02c6002887c814302c40028857000e3c644a780a1129a3d9c25584c7128e262438b40a18162253c0028857000e3c6446c85b914521f540f5893f0142063445040b1816e1c5c058894d0d4a2544002885720063c9425586010bfe251c2838e231ca211f431e893e816f02dc4a8800503f2215a05bcef1000e0e72058c0b1000e001442b40b19c2a3c62050c7130e2d01ae2fc90ac80b301643be403180b218ea00bc0590d210016035800100d600c417180a10172085c00286070a821e4a002c339066a028400282230062075c035801712da0afc1718b8320da02c44a283090ffa3ee40db896881632e0c83681da814301ac0188223002b1f4c8304005806201ac1718217017e02d405c861304461edc3088017099e1194050831d0636042c1a0823b071e00140968014814301ac185801700620b8c30984cf016a11940ef8217017e088c3db861f0ada04b4050862b016e01ac018822302621d3475483b300290286035803105c6184c267822303ae028430880b705260a5405887de816f02fc018806b05c6184c2678519061604b431084ab0c3e15b4304801703be02d423282170446075c3db8429014202dc190900701fa04643d2813f04a21e8c1cf8781091613a44c640b78062088c11d865d002b0b341948014814301ac018822310e1025683581e680d702841118339066201ac05b869d01da025467586f881db00c41118df903b20cc403580b70d3a075c1a8835b02a902860508339066201ac3a382231e1a00c40ba837f042e06b40de836906e90286050806b866202dc34e806b00620cd41118179098a086425988da816f01ac1988031002e0cd411184c3016e028c58184cf11c6236c22084790c0215ac0d780ed02761eec7268e3f11c2378c2dc8c19046208dc55f40b784460bc2035c0b7044600c411a80b70662059c00b82230062075c07988fb120a0e9c03588ee81e702dc0e08017016e0cc434e8a8f033902de1988339066a239405b8331002e0cd40ac40b78c26133c0af4031802e) (ReplayFast.packedGroup 6 0xe347058431031e0a1c6fe8a3513fe33547208ee080ff01ac02f808280db01ac111805f006600a4306860f14862764511909700da190c72283e307ba28f451f8a4703ee19d42c68a17149234a2036c02907c628f430783dd147e0e2c8378ba719bd01ae306803300d601b403f859514d901fe3068595211501b6306806c80d71834035806d8b2a27a2035c60d006603142ca8a6d031a01aa02fc0290c1a189c308809700be163c621806d14420a4c0ce406d8052189c30881cf00d9017e014805f012e01fc12a405f812e30ac02f4097806600a4306860f0c4e184404b80ad018e03444f489e30ada159c11e89df13d60a644e983d50b92277439e8ba51d86011c18a81b521c103460638271015a025c01980290c1a183c313861101a215b42b3823d0532422406a8a6f14ba0a8c22283d907be2014529911906ee0ecc054841b0c863c641fe838114ce1a7c69e83ec81ab183430883dd14ca0a8c2e4880506ee2e92068c033015a025c53680d114ee15d474a40d1844617e42fb85b701aa15e2063c0ad0446025c01980d1018e15b42ba8a6d14ee035606a908b144103562e482a30c1e0f8c52c83b320de0ff471489fa818f00cc06880ad012e3a542b3823d2112031c53283dd14dd031e2fc860f0c4e031c52e83d914a644641d9864507fa39c467a89f708361682063c60d0c22031a068c0ad012e00cc306861113d2278c2b3823d13d6274c063c5c90d4a3f9a062c0330c1a165474a40ad818a025c019856d0aea29b40568a76818b00cc06285671d2903162fc85f70c1a3fb2056c5c9013700143974097806600a45238a4313b215b41ee8a3e80d72884014860d0c4e184414c819c806700cc03580290c1a43bc04b858d0b2a154c111809b13ca02b44ee83d70d36277a056c9d313ca00a44ec86290c1e189c1d9842107fa058c14c89cd015a33d422c8651035e1a0406081c7057a275204dc60d00d643bc04b85950052163434d82230052183c04d80c5148a031c52f409793d228845398097018903360d38372810700a41264033a1de020c03580290c1e026c01989e5148a297c11980c787b229541d9842107fa1dfc4fc40338052183c06289d913b6277c150805507ae27741d9841108420ff44f089cd087e00cc06382791c0a064c6ea89e6818b00a430783e507be294451f83b3084208cc1fe877f13e9026e4e98a1b07be287a041c029010601ac04d860d0d361652056c60f02a241c204dc9e914e6025e5f180d081073b9c03f89e90a6a29cc1ef80d11bc6298a03fc60d0b1901b640d81fe80d7078c2a8860d0c1e184456a806e80bf17e43138f1680a31834307861100dd00b6202802980a21834014802d0482426a016c029005a3adc4f440298052183402f806b07a201b4531807f05c204a41e287ac80ff183430881d70d6501b6028860d0bb21632035c05f00a200b40fd806b0496275403682ed06560c9c4e8866f13b501b6016860d0c1e184478c83ab13ba3b0c016832b064e274421289da80d7017c02882b5005a07ec2fc85f70c1a183c308857f1ed627a41c5910114b201ac03682e100dd01b601689e901b601440d680fe80d700a487182ef0dda076a02fc02d0bf217dc02f806b1ed627a40088ec080d70144306909a80bf0144016860d07a2164c53189e90e3608ac2ed8de680a300b4306805100be164c4f48a7701b63afc007801104363b54517806d14c5017e016806b0482017a035c05107a201ac12580510c1a298c53b8a2f00db15543d6406b8d4a0144016860d03ce0f440b340518bee1834036807f0482092c2c3806b0d4a01446c68e0080ff17dc3138c0700da18342ca90e31d6e18440ff802d0c1a0762036c02d0bf217dc2bd8f3d00da01fc4f44051805a1834307805080ff036c0c4406d805a017e11f89e880a30ecc5de89dc805b00b4314862700be249c837866b00da02b4308805105c207ec16b85fd050a437470080210bf6058430686ed20221acc780814e80db00b4313866b0c52017c493906f085601ec04b805080bf0144111802d0c1e0ecc02f82470482105415382270c8e294c50c8a2514b60334875405f8c1e0ecc0368e1100bd01b6016866b16a60f42028c02d00a207bc306860f17c60352028c02d0cd618a431380510416249a028c0510c1e0ecc02fc19114d90146016866b0c1a16545a98592805b00a4306860f0c22014402f806d14ba336c1f383b314c6297c1fe85950992171c87185d90a3a07fc5328a1b029a10f4016808280db017c02880290c1a183c30883dd07b229b452985950766438c1fe81ff029a1f1c50e405f80a207bc002805e80a307ec111805f00da178c8528051035e0d8a036c22300be01b41208a270c1e336c7618327149610941958a0880db088c02f82410c1a183c1ee83df07b201b45298a2b14d23b0c26481af025a0cac506406d87ba088c02f802903f60b0c30686110bc642942db80511bba0ff429780c505c2173c5d2405f80be00a430782f307660ff474a84210a5e27ea014c5f90bee183c30882710052382c0ff8ded1d46091c11c8f6b1daa0bda014c27100da01fc111802901360314700866b17c60f440088553012e27344e989dd13c22a141fe89e9048210544ea89eb0ebe03ec33f4097818a2f8c306860f012e035611d80d187ca296204bce010022038c31486270bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x283c004860d005e165200bc017005600a450780090c4e179c2f480a501ba00b4017c243065628b2016c0090e363afc872800f0c4e00a414c860d0c221a947868f87097605d42c0402b8282002200bc6a5002e1834308860f03823c6401580091e1a0194031802d1c12050409a86b3095e297c50784a5065229c43348a4e805b005c30686110c1e070478c80510012050404b402b8c1e189c08c81b71c2e1e7200bc60f0c1a1324306860f1efe1a94004801700ca183c3068611005601cc016867712563c62016c029010a0dfa015c0290012005c032862713f200b40158298805b00a452280090c1a18440168a1f04f2227c18a813b140900b6004802b9cb229ca00bc005001200a4306860f0c4e184438d90910d4a0a6480e81f2801301340158009002e0f7c1f283e7006600bc22b8a5c805741cc0044017801200cc00b802b08ae41ca015c0090c1a183c1d989dd01922ef200bc009006600a431383af0bd2278c1ed83e113be19d44ee400980561834307802d13ca01844ef800913ba0f5402e89e2801300b4015860f1d8600240d289d08013183c1d9802d13ca01844ef805500522764019862700b201ac037807f0842011c20d85e913c60ee402f808100120a7c14e89d50cb6275a004c9e1086e00a44ec85f90c4e00242d3802b0bfa158415d863f059d002611180330b8e00a4313827118a60a4c00b8187001102063078047077200cc0148627076610842f4806b0c52058c01586111c1608f404689d50cd20cb44ed407f80de00b402c806b0446183c1d989e5005200cc306807f058a132203fc9cd0c1e0ecc1fe802913b200cc2e386290c4e175c218838d1d46274c714829d0b3a275a037c02d13d101ae306859313d101660168059000a01aa02cc5530c1e0ecc01489d90066189c3088421008e106c1d785e913c60ee44f085870b82159c02f8437096e27544e98059030e0b3a035c60f07660ff40168033005218440358ea30ab212da035c9cd0052276401985c713a638a415185bd13d5018601580330052189c69d852900c100b6016804d80d60134019802b08ae18a42fd866b0f1101ae01980290c4e01861d784150bd10136080802a805b00ac016802f07c60f640808a5c805f183c1d9802b020201fa016c04d005a00a41ec8a3f00660bcc1f18a5d0bae299415185c7000a00a41ec8a3f005e01841bb8050805b00b4307802b0c1a01fc02ec529099101360268a5f0c1e1834264852b0055013601583dd009a14ac30783dd009a1834264404d805600cc31485fb14d2115c2088788805b18641f2908080570174035804d0066171c0148005188a01bc1bb81c1025e00b409b8081005641cc53a8a4505460182040c60d0c1e3dfc502406f8c1a18443078f19006601ac02e806f01020ecc09b809794aa12bc83c408180660134014860d0c1e184422b8f850102132452240818c1e1834308804d0066115c7c2845b00d60174037800501960ff409b8197025e295450281c3084200ac6c18169010227e2037c051005e311400285c706ee06f409b806f00c20a6c344406f80520f9452240618196018202ec06b009a00cc02e806f14e2025c530860d0c1e13241ec84570766295a04bc60d0c1e2f8c2648a5708ae07043768bbc80df017403583df14c22f8c1f28a5680bb01ac04b805d00de0f7c504406f97c60f94503405d812e0134019805d00de283a04bc04d006600a4313805d094212940378a5f065628b40728e8d0bcd01be306860f09921834307861108ae070446b83a71e31017603780290c52183430786110bf61acc85781bd06fe017426484e302860da4053406f8382183430886b280d71834307861113ce01ac4e8806f13ca12840568f7e80df43bc026406b93ce01ac09789ce80d704dc4f280fd20f212c424f80211c02277a026c06b009a00cc01486270bd20ebc20a806f13a204dc4f2406fa13204dc50683dd141101ae014803300d60ebc31385e9082a01bc03f804d0c1a183c308809713ce279406289de812f00a41d786270bd210542c3860d0c1e184404b83dd14d229ac062c4c9094a02b60e086b2812f1834307862714be132419581af037e289c15f8221055a008c5d5407f94a2294c1ee89dc80df00a401983af0c4e17a420a860d0c1e18441cf839509920704037406d8aca164a035c03300520ebc30685930052189c2de85e880bf00a484b80cf13b1013631484ab0a6e41ca019c06b00be00a4126860f00fe025c4ee8ec3076601b401989e3019e017c4ea806b044618a430686270c223a8c026802307160e3470589df0862063c143843907b643a44eb89e513d2273c2c6855320ee072c0c384c9025a14ac4e884a513cd025e019807f13c601b4306860f07aa277c4f4858d0aca27ac2e483ab01071a944d3407f80be00cc0418a2b00fe420c534832b026e283203fc03300be020c5158029212e01ac11186290c1a183c313861107663b0c536858d0aa601fc751804d00460e347058431031e0a1c8738a391406335472086a2810701b4035822300be183c1f183dd010628bc5128a27076641bc0fb867507fa27c450a8a3105461724714408387ba0f9c1f1806d00d6088c019860d0c1e184403f908b0b1a154c0418cdb14aa159452d85c9174a06d4352813d04b627f2041c6290c1e189c30883b31d863a8c02681f70046) (ReplayFast.packedGroup 6 0x123a126c06d0875091e0028100847f00140a64237816220ac4bc883a84070d8406441d3846e04b20dec32f03ad06ce64c8b6304ea32820ccc32f029d02a60dc81eb038d0276002818680db00fc0cc864d007e0db40368199007e027436081c2813b02742d980a905820ae416d85eb1a1a07847d0817703c6074c1018587016f28a43d640a9991a06ca04ec06d033200fc07081c306e60ae4362895a80db16cc03780330a4e14c404e85e8807f07040da81bd007e021417485b301520ecc05b84c900d902de05485b321b600ba054c5b3037a02a401f82e9048e01b411f85b3084600ba054c08500020ba42d980a900222ca45e685e91fba17b201fc0010b6600fc05b4247810a132211fc29508b61c1473c406d8bd217b40368228837b0e840cc81bd036a32e42d9802f05fa0302042c5b3010a0f24017805321b502160de8e791972021211dc14d19d604d207dc00501f508e63529074846f1a947e840478d4a011a034c6a500d108ce35282dc84631a94333422f8d4a09ba115c6a50f41089e3528638828f1a940a342218d4a406a10fc6a50e71087635288b684371a9441042178d4a427210ac6a51131082e352830884031a9415b41fb8d4a2f820fbc6a51fbd07d63528f5483e71a943a341ef8d4a1d020f6c6a50679079e352899283bb1a944dd41db8d4a24ca0ecc6a5120d075e3528924839f1a944b441cb8d4a25b20e4c6a512ed071e35288aa83731a9447841b18d4a25fa0d4c6a51289069e3528984834b1a943f941938d4a20020c8c6a51039063e35288e4831b1a9446a41898d4a23f20c3c6a5111905fe35286fe82fb1a9445a41758d4a23320b8c6a5118d059e35288a682c71a944e441618d4a24a20a9c6a512790546352892e829f1a943fe414d8d4a214a09bc6a510d504d63528880825b1a9444f412b8d4a20ca08cc6a50ff1043e352884482031a9443140ff8d4a204207dc6a510ed03e6352880681eb150c31a40ef88ea005a04bc4f5012d00fe38d8ded007e3a6a076c2010eb1002630a800881cb1a0c00b40e389c2005a06dc419002d03560dc833681a30c4c25584c30d163c62067c4f5005d032e26384f31bea066c07740c981962564064855d0161032600288591c9e0322065c0c9000a216403380a11c2a02c480184ab1e4a0eac242847d03f217fc30080f50c7a2502064c6170d6500260048310818f002420940c580122f12056c0091f01029e0048e06814b00245bb409780123b8a04ac0090f8102360048b2e8103002453c407f80120f3a03ec0091fe901be0048cae80d7002439d406580123762031c0090ead018600481dc80b300245f940518012331a026c0091c0500ce0048de4805f0024316402d89de005a015c005108d005e0158017005e258400b802b006600b4015801700ce01444a9402f8056005c4a9802f12be0134016802b002e1fa4028ce910141013600b802b006500be01580170cf2254a015c1b5005d005e197802f06c2005c31a81b71211005e002837700c20db4028802b000e013417a805906c200bc0c5801680c300b470f802e80b316b401784fd0d1a00b2015c02b000e0cbc02c88d1005a00bc688869d19d623fa02cc37700b2018430386a90895018613385af06a203a416081f480bb16d4134844b02be171202cc009218600ba015c02f036e001402c802b035221ba02cc02d065e370c0ef890880570cbc015405180120d8401780510b66001401a90c300b2043c02e884b0dae152a02ec02f005a001402c832f1c3e20f202cc02d0dca0146016802f00a200147bd887900b23b1c4374059805e06dc4414051805a0cbc00381f900ce1ae403088f4805b1a94017802d00a101560048fbe80a306d40a740478b6e16e404a402f80aa011c017814f099e131c3098051200601644b0855d12bd0166023802f029e015402884c720062c0c197890d0b123424485405580aa0164017805d00c623d4033802a80c700bc02e869d00c33b1c47f405d865e01540238059005e237402e80670662216a02ec0470142011c0b84059808e00bc02c895d065e1a7202cc05900a30144197804700650166023802f00b223741b08e8311fd016602a832f008e258402389531ec2257c3f4848101410156023802f029d011e02e8055008e1a9402c85d31382114c3d589ae80bb015402386a500b200bc48788c303d6017427c8b091e420e7c07e849b038226bc25589c11d5a05f202ec81713060ea403e821480b31a94023899b125607044e04055808e015435289c480ab0154023805900ba205c4cd81c1138203b41d58e8080bf040c1a3405d8666015202cc055066601540238ff9008e12f424e8983008e39440f34055805e011c352890e80a300bc01540478146131c0178179008e23d474888fe808f011c0bc80511316015453e899880ab38544cb8979115e0b7c7cc4051808e0eac002805110121fb448f8e4f1029014605184ab1d01011e0bc802f07de204c38b89a902062c32019c00510b500b6003802c805f00bc003802d000e00cc02384af000a21e2023c1df008d00ce0ef80070d1600ca026c0f902a5011e0038033800a21ba017c001000e00147e6402d800a221a015c005107900a62a3801f04da0c340aa81c91e0d005e1d989ed1a8d0026004860d0c1e184410f90870013005c09a8008802f00ac53980170056)) (q (ReplayFast.packedGroup 6 0xbac0438ec4808b024c02e8ff303c2099c2d7828f0132344c5cb81e3008a19c43a185c3016d026656e805c8127017456e8ec480bb078413386df209e0d441aa859b061e024c7628de700ba02cc7878265015901762218ec51c66057c2d7828f00b9024e1338351061a0c3c36f83550b5e0a3c043815b02ba026404981728133026400885ca82b7099c1a8830f209e1b7c1aa85af03aa3c3c6f3826f172d021e1338351061e0d5436f80b3010e3c3c134874280bb0bec02e860702be3b1413385af0b4e075417d815d0e3a1c0471e40fb8312001c07d415986020c4c197816703f60d1a0aac5f10a9d04de2db8c2882570724081819282431a74229873c822f154408b82230339045e3758117097a1eb208fc1951e1d045e11081368223063c0dd8fbd00d103560db80d4813b01540c68d8f028a02741ae84671f7a005a04ec18900aa06346c781451b8e095c67f8d090b6e1eb429f85a907d606aa03ec07d00aa023658d863480fb13dc12f850500fa001c04e407d89ee056412f4065800e08fa02dc007048d015603e81e1036e06d40468111022e05547d0805500b619dc0908fb10a0a048427d84d3028a0f4c7d38b5880b707ac05482850d3901560f08fa1022e05540db807d00b6094408f80650a9e07ac02a819c823f045c02d8fa1011a06d410b83ad04ed045e0888117023e19b208bc1b5036e16ac088808d022e07d409586b306b611c4269814506a6182452081bb02b63db208bc1b5036e16ac04681170cee056e35985071d76148c6e6845101e505662828676822305640db81b51f42044408b81f50d6642fc0a28f92822306dc08885ab011a08720acc1110c5606d479d874302b2056c1434159836a18247d081e1036e0444315808d00fa056412685ef03ea134c7a881451859056646b86771e323154235831f091104467d081110a7e055401a805b0d8e0942088c11103c602da088c7ad011a06d434381f70b563cec0aa817b0222016c23587d104a2315417f815884a306dc0da867682f7007c011854702f504460db807d036a3cec088854512f21a740aa82510a0a16dc2d083eb1b7e0762126c2ff1e92094c0c741f783c206d434387ad036e023403e8283049a2e945148971015101e603c8274838f000412d41bb86c2063a0d5c3ad0912327c206417b804a09b42e585a682573c04359407d80fa0784095800703a505d631f82aa80fb06ec0da807c82570784002812a80fb07840b38171011a01f4775815480fb07840e381670b5607840b88175065e04b400382cb0255019629c86c680b7016c3d6807d0355016e02d808300fa019202dc15500fa05ec38b85050c6a0d6c02d41ab8a7e055438b85050ad2055438b850503ee13420bdc2891a5609ac0bd831303563c620bdc1e107e21a1c0c4405b8f5a019402d808280cb1c5c0aa85051db1016e3d681e102fa25e40c4842902f6016c33d405582aa0194003869d0a0a015439e81b90e32001c7c14055800e06240aa846b00aa06e4003869d031212e46814289993a0a3a143c26104d209d2141c16712f2063a126c17112f21a720aac25f005d045e08b84fb02b603bc13a8155148209a408841e1836e078412f80ac83c3078412682670c9e0d54303835b00da112c0b185b70c6d09362e381e10b5e099c327828f06aa011c183835b084e022431b8f6c83c30a0c1268005030e0b8404685af04ce3b140f08afc849b09341418163039e0a1c0448007030e0b447d942879eda0a0e141904f0b6e4142141c35b1e11093601f806d049a413c04485b720a23db213bc32f035106965a3816b17e105be12c80e2826f04dc09586cd034905b60778259092904661f58b530f59035603481c1031d01a606a8089025a05b40dc811900d205bc0a28dc307523c741f584cd049e09da0b6c0d502da1cf41b08cff06f616dc16182c484f71cf467f8d090b6e1eb413780c282db02240968361208103561bb81190d3a0a0c144816d01fa00140b7807b050e035413d85050d62315426984ab0f62062213dc5b10d3a00b413780e3086209ec79a428781120a1c0964289823202240968f4d03710a0e0a2828304a600b41378276850f2a6434e42838d3a05140dc8283050b11346fb428381b609f634e81d91f063aea13dc0ef1f05005e271801684ef139400b427589ce005a139c4e9002d09be1fb801682bb057400b426987f2005a132c4db002d098e26e801682b7056c00b426188f6005a12fc4f1002d09662768016849f13ac00b403b800e00ea0afc5af02bd075686281d4845f16bc1ab41ed800a07b20f9c271045d06ce27c824e814b16e42e6408981121cf40d985b7014a01b482740a581121cf40c685b303e6005c05280890e7a00fc0c7835f0d3a3a0c0ec41f381121cf401f818f06be3c040ec41b381121cf401f8cff031d022612c81f30b5e15f40dc825f011206ca12cc5af04b2011c12b8267060a063212cc2610d3a174c00b818908d609640d94261802e141476c87ad04c216dc31842618da62c9c0c6425f8b6e16e471d87ac84b71a7412d850703b1096e39e869d1db21eb429f825b002e11d431e425b88a62c4c0ec42598b5e099c023825907d6135c0a28e4906a909660e686df0a7e0d6c12ace870f59094e775869c84a33ce40ec41b3997e0632086c4c30219035e0d980d716e609cc5bf40d781ae) (ReplayFast.packedGroup 6 0x17c001810d0d66151c7008069006209b41e683eb1e0609ba044c00303a5017e0db80550042017c044818b00b502260108385011101ee359807b0ced02360db8055000603240e7807b96363a0a032c06500aa01ec04681b700b50236001800500aa001c0db8fc1029a33ac0c3408b800602240e9407b80ca017e001805516360c4c0db805e80cb008401a8003077e01a4018804503a601f403d80ef03d61acc04286770a0e022c18b80fd02da0194255872b11ad022e01a807d0be217cc6a840858986410c3dd80fd073e055418b407d8006044203dc003006a1acc2868471077e01a4018804503a6066418081eb09a218c426985f507d616dc29c83170b5205ac27f4069800600d4359833f16363c04001833f06da2c6c01080350d6601a4261807b0a02036c08282e480f7000c04640698006017e3598e830ced00d60108003000a001c70d8fc1028e00d407790471d06061a029c003163500d678081348063000c04940098cee000e0e08003006207d486c4003806207d4004800302a610b40ed84531f6d00c60108065036a00c40018215006a01f201bc0ef04b21e2402340318012000c01b805f042a0ea42078551000a01ec0f1818300d100260188009006f014c01040098062002429f81cd0da616dc117802100aa07c401086310c6607d41ad825901de09a42238f470e8500c601b803081071eac119840e80fb07743d58162806f00dc04183a3006e076409481eb0aa202141cf80fd00f9021600180211e46071a03ec0211a820394233807c8107008434e817103d62c24791854d073e03f42f78d4101ca01f630481f501e900c600180550062085403e800300aa1eac01a81dc806308040b880310a4500d60018083006a00e2041c17100fb02940c84035806a02643d580fe806b1eac09440038042000c01a40698476061a02fc1b1034e33ac0b0405b80b6076201ac03500bd00e60d887ab034d00d625e800980121eb476a80350b5a16ac0e0858d08ba085401c405b8d3a33ac0c64035804200d400180350382002476a858d0f5a01a40fa84cb00b501a6010806589f203bc1378789007d016e6d483c51db2077201fc26f008d00d60e0803500123b542c6821508ba1eb401ccda3078a2cf40ee4035838200e472b8f2f026e00e2004c0090a8a008423b8bff073e1bac3d64009804211dc1c680bd00120fd413484cb03ea00d401f8215113900d61c6802108ee3d4405e800907ea09a426581f50ade004400e87ad013e00d410a8da100b62eba01ac03905de16ac3ee8784801300241fa87ad006e008422e85ab006a14ec08b854d075202a2004c039006e00fc0e082e115523b14004405f800a04d40c382210f55016e1e28232808f03bc0b740398072070401b87ad011e022c7b0822a80731eb401b8021010a06745144037820e0082018c1710a0e04a2010c065007200dc01885c7025a011c08782c7004217440e08120808f008400381c1006e09f201cc021006e0004044403780be00dc02d842d1256054201bc03700b6011c03e871706020c5c0f1803908d63b742a48d50808f01a401b803104ce16bc0238f390c62079c07f8505020600e40f18f20806f020c02d803702e1020e0f5805b00d200c4041871701f2079c7b08f390f5a16dc29f8301062e027406183eb1b8209ba04ec06900b60c4c01881f3015a0e5c392827e810701a404180ff08d2016c12e81910a0e0fea041c1031e41017e01081c100be00c438b836512de32fc182809d0f5a16dc12b81a720da2fb40b8407d80d200840e0823880bf01f40348303006e020c675805f01fd01f6018896f197e01f4182408399d6079a01bc069062605f41138a37025100c601081c10062079c7bf8ebb0e2d00c602d8f7f010600841d5803f036a01941bb848b044e3374242803703d60794236846f03de00c434c81ec8107020c032873c8107020c034805b02c6086c51b81dc80d306d401040658002008202dc1c1004302dc11880690042016c050831300c901a6197805b81f601a402d818e80d301a406a8005000e2c3409a40d580d2001c05b8119000a2c6c0a68cbf1a12371c2db87ad04ae41b406a411981fa19b4034c02100d214046e1406583f62c34064402180aa008418980651e3101f612b87110f59019605b802100ca01f458d832f0396059c5f681a9013b027412a407d963602dc032802100fa072c31985b70b72391c6ff87ac80fb0cbc0104065837a0086010805500ca0632010c07d000e0084123409d8c6616dc04e8304804301f419f8b1b016e046400285af0041046600380d584160dea04ec257152501f60c7835d00fa18d428080d480fb063c03e80b70d3a1cf4593827b013a06e205bc0b71e32046405b812b1c1e0762095c32f016e063c09581d702322c6c7868e4704ae04c4576854e8263078c0f58aa502cd04ae05b818f008a01540ac4119875602dc78c40f398f6046478e40b7800e001410f8007000a1bc47e0870d1d76061a010c00702fe04e401081310c660c142db8257085d02b60e480f302563c42052c1a7042a059204cc3a9094d024e0de818c810f14340584039807206b40224039808a00fc0f085af04ce00e422182c305c20b9c01781d5005a08d43d6858f02121774052872e80db16d4016843080bb093c0374045808a01b40f0826706aa06548278f75070e))) (q (q (ReplayFast.packedGroup 6 0x140018031002a028c25580011076355441c40318032000400a820e8057001441d40298776000a00cc00300320cec00180191c2a00a401587c500060eac05184ab00023554342402b80520eac0168003014612ac69e4029800600642d8800100520eec34e40298006005400088f3014612ac70a88f91562225c63d88390b163ca200cc00300020eec34e8019004b000c22980a30956149200cc0030002005405184ab120a33e447d401582f2000a008ca9706522baa000c0310002065c00c8001800600040028025006e001c0ef8011002a0864154813d06421f4c71f8e33016a0afc3ef8e1508ca1cbc0158029007219741d985150e9900e66a38d770b9235c2015caf515ae1724577402987b20f8c6c3856d1af500560088001006e12ac00a80b5017e070c08a8149200d004e43d8b0d0e2d00460018029000e009400281df002200ac336831d0c1200e443688490076308c59386350a02004c016886716721134610403b804a2eec00384ab0906050c2438c1a807300947418028805700a40088025000a000401b813d00763bb4612800303be001c28384b910d900a60018011000e00140ef8001006e21ec38b8029027a12bc01d4029806e0094336831d17760c84304830b1dda10b40038c250056004c12f802d0fde358c04881a48027005c0a28e7a8023000c0148013000a077c012803705aa0cac0a08ac3027a0044190831d181a1824185879f1ac600ac1398f3f0cd6339c1ec8c088053000c0038037000a077c776879f094221b425c887a8027001c08a9007002612ac3854013806e009400281150072039c505860902d20c4c16a832b02822b0c0098177030200a4265802b19e1004e0098c7316cd00e61958bc2802b001c00a4031800200c201bc02500060aa400084cf0c26131c008836d000a077c003836f00fe0ecc4f68d7315d20f7c1e88d6c806b2a5c1958ac6806300441b6402b800e1434282887a80533bb400b402580220004003802a8023000c0008007060e00440188fa1004a0c6c33680290e3619040ef810b027e02cc06e81130f163c3c867875300da1972014c029000619b40088625026600da014c003004a00c400880350c3e031c05d8307063619b402480251f421a3c0148794806b009420f841d0ca500960018035002219b40128037027e189201bc031002200041698037150e0cac61f83dd189500de008800105a62b2a01ac00300222c0c183800112b60dac074403180060c1c040861307a10086001858507a100460018007000a0044012802103be387c4f680ed17610096097866c80430044336830706360004003810b004200941548e35035e41645d8806f00a21cdc7008228804b000c010866d0002004401d8307063601241698007004a378472c80b31fe6188400180010c2614641e8879f0fc2127c1ed82031ae10096001866d0d1e0c1c18d80010022387c3ef80e903a20d04010810b1c6a39d408f80e104c208a405383d08043000c0ef83070636001c062865d1e7e17fc0e64011827a19b2005c0030c4a000c27c862b03be0084012858b0c4218040058011076e124469b84b7191e12c2010c0030042028c012861d000a000c0ef8259046e11c42868f0109a60d6c423814506a60bfc3e88126804b000c5828021800616241e880030c4217fc30084f30b1613e422e858904b200943758021016216dc7b44025873e1f2c24b402184b218ac2a586eb0b4217bc0438fc880231eec249875b1676004401080030c4a3d9c67d81090492092c3f240218006400c22e401189261eec59d84970eb6002c00880030d5a18ac051862500420a640ef86648043178c1c94011892e000c3108613027633ea006c6210005002e1a284f3001e002c00681b30022009424b803d1c020082012c345008212440fe4021800600440258049008608a43f2845d0bc618742ef401d9bd6000a004c07500f1000e018800303ea370c0124003800600c400e8035008a015401088d700120ea400e844d010500860108003008a007400386871fae04740724035800600dc01a8f0c806f001c001801d006e00e434987ac807301940018b530b0e2c6c1b6866b1b0100de018801d0042085401c83a9080e0fac01b403180620154029807d065e0092029c021000600c4022801d000e1a1c7eb811d03d100c601a81b700fa00740018021036e1acc0cc80690062130c5a18052804b00740018021019206a40128271008a023455781cf00e600d4045806901a2014e0778122804b000c064802500aa075c0298ceb039d014e0db80258006059c00e81a9029e009400381010502072c1d480f2804b000c00e81a9004a059c0c781eb0042000c0a7801d03523c7c12b808500060084064860901de3c04286807306b242fa012c00301922abc0e7401d80ca000c00e802500a6032435b811a80a700d41978056804b000c02f802109f203bc029804500b6001c34786870e6e157c7a380290049016e001801d00120e8c3594057803a1a741d181d880a70074029803500b5014e189800300f600760018057008a0db402f800300ae011400e8e0100fe01a4032800700a616546c0406980d200c2039c0030192053c5a181d6803b0084011801d0219015e01a802100ca000c26180570112023c00d8077001601cc05780b90696081417c8e0101ad023e01084c300ae) (ReplayFast.packedGroup 6 0xaac0458025177d003e03b8085002a00e4008808700023b9c7768007003a3694007850d00da0cbc32f400f801603bc06d80470a1604940078080803b009c01c83dd07aa00a401e801d0a7a04ec124816d0a1a067a013c00b004d00ce61d8329065635f468382bd00b500a61ea83c50079007634e8453122d00560428001010e00a43458011810a021c0008011032e00740038ee7011200cc01e83ab0029007602684af009602240144011810a021c000801d000e0f9c1ed804d095e0f44014800b009606bc04781bf011618041559043001204ec0608a9700220cac15e8ac6809712cc025404d87c200f2025c69d00960cbc2ae807080970cbc028403d8dd602c200ec085010e0004224803d01622cf400e403d810e3b9c0478601010a03840558ed3000212bc0148025092500ce2578028804b107c019402384ea01647a5401d80da0cbc482401b803a015c03d8bb0801f008c70080d901c2003c00d814a801f038406c8229219e006c07080d9045201cc011800f0646164200fc04b00d9006e07080d9045201cc06980df016a008c00f801b001e01d403d90cf076e002c048849500c20134031806b007a020c01280070e5e02342298b610b5a033c4174025812e009435d407381c203640118e010452003c04c83b701360364070814b00e603dc00685ff1705026e04c80d901be196c3bd409980ea015c1094097845a08941ef87768027004c09340038196000a04ac01306cd024e009821881233d8c001408f899e000a046c013108d022e6fa8002811332240014087a006000a042cf670005020e0098ff28103004c73a407d8026091203dc61d000501e6263800280ef189400140758c26000a039c58b000501c6009896480db004c064406980260282033c01310a90196009894280bf004c1b6405b80260dca02bc5890005015600982f480a7004c41240518026259a022c4c5000500fe00983611069001e000803f008a0cbc028836100a6001c34e40539d0623ca028c03f065e0004015404b800a0612022c013000600fc0028001065e012c1b0883b095e3a0c1b384c7099e184c42083d10089012e02580498d1612bc024404b9c9e000a024cca3016101161e28d9e80830014371403f8026010401f80c88083000c6098003008a01040258d1900921892025c00b064e0cac6c28c47034631da020c01300820282024c049008a196c121823d0482350c58b8ccd185e3592020c013008a010406483d11b3e0f140258daf0b8a19cc15f80708097004c064846900963a0c31a89650a0214341278536809718bc798404980260114020800510be1cbc10c85b91a3236bc1958327188e36140d18c36808b000c0098001008a184c7b384cf06ce12cc0644045808a004c00180c9095e028400584b307be0f142518965099e066c3008c77092a04ec54d40458006004c06484af0142002c01c8041008a37d40cd8c771872004c19583291a0a35ec15e80cc808b004c259896712ca16e42ab40438006004c000836f06cd01060098003000a000470a80c9007e400c42f853b078a010425984af06ce028423c8039025e30e4195855a8083004c064885f078a367c6f180391516365201fc003002612ac2628cf9014100f60308095052100ee30f80028073002c6f1898080631404286803e805f000c26089b5040e011a016c3c50b22369a015c02b012e00b2015c69d00560e8c0018067120a197c00187e9007900ae34e83a3005500b6016802f006200e44748e51016100e634e8039089a001441b40398f561a72018c02f00620dbc0014031800613cc260803101961eec30080510c4500c600184f30982385c01c819b037e00c40b683bd01820e442464031800600bc27984c10072066c01682ab006100e6017802d0a5a00c600184f3098226d458180510b2100be001803109e6130401681f9099e18042499043073e3d2c01784491bea140401b8e511db223ba01bc8ed089e245a017c013005a00bc37588e106c218d47808501008d00c6001802d098a400c0ab869d0f5600be01e8904805b000c3f480031c2a000c30984cf0d3a055c3d5802a800f00640038005000220e2003c003000e07e42638f670053004c050832f11f6342447c402587b6089200cc013065e028200ac013014200047f240138006005401480a30956009438b8edb002a00b4014803b004a1c5c00980191322268c741897906b60e844594025800600ec0148013036a006405184ab0062009405889b3006e00bc3588e51007225f2018c03108a6004c01e84530b7500f659e80b08063000c01680290446005438b8031014612ac595403b80060cec016402f9e4622ea016c00300260eec002803b10f602c401687d70e5d00b600180050076005443680130162028c2558001046e0eac72885b3090a219c017846b005900ee0018005002a004c00c80a3095600ec012887313121cbc5588979105100ee0018005002a0eec05184ab00623c4438b40258006028c2558cf88027000c7278e150136009400180050062393c00a83bb002500e601687c4806f005400c880f02062642018c1c1036a006400a83770e2e040c1044019800600041dd869d006e00ec00c80251209006600180010032005405184ab006200e46aa88e680770cec001403980060eec000869d089a000c00083bb0d3a028c2558f90806f)) (q (ReplayFast.packedGroup 4 0x124c0d78c771c722b6c00e8ba104f207fc661401d8a1a00c47a580e2802f00140498d071ab60a7c6d2850f0a1a144429980e3002e03ac0788b9f009e09e401a86631981003e2968002800f007c00983c507a2025425985070126003c6be83271a0d000e00d800d00120004002801f0022004c1e28003012a12cc28381ff001e0f446608d7d03d600fa001c0010012007c00983c5000a0034008800700ee00741f384af002a00e4001802b090e07fc0f58ab2803b004c1e280110b2207fc29d807f003a345c00a8039005607ac660401d800a0072006c0090002006c002801f0026008c03b8021001a0f1430180250052005425783ab004e36442808f2d076500a6011800b00dd009e6d2802700be02346be402782ea0172012c013003e0f1400280950966141c6d2800f0a3235f40d083530119008e00080090036004c00f802307a200b2009c0050025008e0048001003e12cc021401d80ce00141978836802b0104034401180a60cbc411400f9c322a02004c085010e00040088015001600e4013800f036e06bc04781bf0c02124c00e802f001201f406080070066002c0048493005e0e7c01e9043027606dc1ee843900520f040118263162200941068037151210041978064804b0a6c11183fd021a0fb40e282110d4e3294566401d8016) (ReplayFast.packedGroup 2 0xe012400280030e2e01a400080191d4e23ca001c0450005001e03a800700ae00ea003c003008a000c2558001002a33e400f400580f2000e001801b07a200340048001003e004c1e2800700ee023c300800f000a178c02a4005836e0014008801f002e12bc00a800b092a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27711 : (runProg 6 (evenMask 217) (s27711,get4 s27711 0) p27711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h50 h52 h54 h63 h64 h76 h80 h91 h94 h100 h103 h107 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27711 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5010,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u114 114),Z6146,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1928,Z7220,Z1928,Z1928⟩,(R u121 Z2956 121)⟩,⟨⟨Z269,(R Z5163 u107 107),Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6723,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2145,(R Z7395 u52 52),Z2145,Z2145⟩,Z3501⟩,⟨⟨Z458,(R Z5383 u107 107),Z458,Z458⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6861 u52 52),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2401,(R Z7610 u52 52),Z2401,Z2401⟩,Z4192⟩,⟨⟨(R u80 Z693 80),Z5725,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1659,Z6986,Z1659,Z1659⟩,⟨Z2664,(R Z7780 u52 52),Z2664,Z2664⟩,(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5054,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z6394 u52 52),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1963,Z7260,Z1963,Z1963⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u7 Z302 7),Z5237,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z6762 u52 52),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z7515,Z2196,Z2196⟩,Z3645⟩,⟨⟨Z484,Z5514,Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6881 u52 52),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z7628 u52 52),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z4248⟩,⟨⟨(R u71 Z746 71),Z5772,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u50 (R u36 Z1715 36) 50),Z7019,(R u50 (R u36 Z1715 36) 50),(R u50 (R u36 Z1715 36) 50)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7824,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5083,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z6510,Z1003,Z1003⟩,⟨(R u7 Z1993 7),Z7278,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5289,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1175 71),Z6807,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2280,Z7548,Z2280,Z2280⟩,Z4056⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5599 u107 107),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1461,Z6901,Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z7677,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4305⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5821,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u36 Z1767 36),Z7089,(R u36 Z1767 36),(R u36 Z1767 36)⟩,Z2858,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5124,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u117 Z1053 117),Z6642,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2079 u100 100) u103 103),Z7340,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,Z3412⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5347,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1219,Z6835,Z1219,Z1219⟩,⟨(R Z2342 u125 125),Z7584,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z4115⟩,⟨⟨Z646,Z5629,Z646,Z646⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6950,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2643,Z7718,Z2643,Z2643⟩,Z4414⟩,⟨⟨Z859,Z6006,Z859,Z859⟩,⟨(R u36 Z1829 36),Z7158,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2920,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5021 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z6206,Z917,Z917⟩,⟨(R (R Z1946 u46 46) u166 166),(R Z7225 u52 52),(R (R Z1946 u46 46) u166 166),(R (R Z1946 u46 46) u166 166)⟩,(R u121 Z2963 121)⟩,⟨⟨Z286,Z5173,Z286,Z286⟩,⟨Z1114,Z6727,Z1114,Z1114⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7493,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R Z464 u12 12),Z5390,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1270 121),Z6866,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2408,Z7615,Z2408,Z2408⟩,Z4212⟩,⟨⟨(R u7 Z716 7),Z5750,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1680 u161 161),Z7002,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2701,Z7791,Z2701,Z2701⟩,Z4528⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5063,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,Z6426,Z973,Z973⟩,⟨Z1969,Z7264,Z1969,Z1969⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z315 7),Z5263,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z6773,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2212 u59 59) u171 171),Z7519,(R (R Z2212 u59 59) u171 171),(R (R Z2212 u59 59) u171 171)⟩,Z3670⟩,⟨⟨Z493,Z5540,Z493,Z493⟩,⟨(R u28 (R u27 Z1347 27) 28),Z6888,(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2485,Z7637,Z2485,Z2485⟩,Z4271⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5789 u107 107),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z7024,(R u50 (R u36 Z1724 36) 50),(R u50 (R u36 Z1724 36) 50)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7830 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5106 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,Z6530,Z1012,Z1012⟩,⟨Z2030,Z7284,Z2030,Z2030⟩,Z3355⟩,⟨⟨(R u7 Z338 7),Z5304,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1197,Z6812,Z1197,Z1197⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7555 u52 52),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z4071⟩,⟨⟨Z609,Z5609,Z609,Z609⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6909,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u50 Z2570 50),Z7699,(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z4371⟩,⟨⟨(R u1 Z817 1),Z5850,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,Z7112,Z1782,Z1782⟩,Z2888,Z4643⟩⟩,⟨⟨⟨Z194,Z5140,Z194,Z194⟩,⟨Z1060,Z6674,Z1060,Z1060⟩,⟨(R u57 Z2086 57),Z7350,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424⟩,⟨⟨(R u1 Z392 1),(R Z5364 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1223,Z6848,Z1223,Z1223⟩,⟨(R Z2347 u125 125),Z7598,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4135⟩,⟨⟨Z652,Z5636,Z652,Z652⟩,⟨Z1582,Z6963,Z1582,Z1582⟩,⟨Z2647,Z7729,Z2647,Z2647⟩,Z4431⟩,⟨⟨(R u50 Z879 50),(R Z6022 u52 52),(R u50 Z879 50),(R u50 Z879 50)⟩,⟨(R (R (R u36 Z1844 36) u52 52) u164 164),(R Z7168 u52 52),(R (R (R u36 Z1844 36) u52 52) u164 164),(R (R (R u36 Z1844 36) u52 52) u164 164)⟩,(R Z2928 u128 128),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5027 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z944,Z6246,Z944,Z944⟩,⟨Z1951,Z7241,Z1951,Z1951⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z291,Z5185,Z291,Z291⟩,⟨(R Z1123 u94 94),Z6743,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2180,Z7497,Z2180,Z2180⟩,Z3545⟩,⟨⟨Z473,Z5398,Z473,Z473⟩,⟨(R Z1282 u91 91),Z6870,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u63 Z2420 63),Z7619,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z4224⟩,⟨⟨(R u7 Z723 7),(R Z5758 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z7006,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7799,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4547⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5068,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z981 28),Z6446,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1974,Z7268,Z1974,Z1974⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z319 71),Z5270,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),Z6798,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z7534,Z2245,Z2245⟩,Z3823⟩,⟨⟨(R u76 Z574 76),(R Z5552 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z6893,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u80 Z2493 80),(R Z7658 u52 52),(R u80 Z2493 80),(R u80 Z2493 80)⟩,(R Z4279 u107 107)⟩,⟨⟨(R u80 Z794 80),(R Z5797 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1756,(R Z7034 u52 52),Z1756,Z1756⟩,⟨(R u126 Z2812 126),(R Z7846 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5112,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1020 u92 92),Z6602,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2044,Z7314,Z2044,Z2044⟩,Z3375⟩,⟨⟨(R u71 Z361 71),Z5332,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1205,(R Z6816 u52 52),Z1205,Z1205⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7562 u52 52),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4084⟩,⟨⟨Z625,Z5615,Z625,Z625⟩,⟨(R (R Z1495 u94 94) u125 125),Z6919,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),Z7706,(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58) u178 178)⟩,(R Z4387 u107 107)⟩,⟨⟨(R u65 Z843 65),Z5962,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z7140,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4656⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5150,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z6690,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z7367,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨(R u65 Z424 65),Z5371,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1227,Z6852,Z1227,Z1227⟩,⟨(R u126 Z2384 126),Z7602,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z4162⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5710,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),Z6973,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2655,Z7771,Z2655,Z2655⟩,Z4443⟩,⟨⟨Z892,Z6050,Z892,Z892⟩,⟨(R Z1897 u53 53),Z7179,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z2946 57),Z4916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5037,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),Z6370,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1956,Z7247,Z1956,Z1956⟩,(R (R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z295,(R Z5199 u107 107),Z295,Z295⟩,⟨(R Z1128 u94 94),Z6758,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2187,Z7505,Z2187,Z2187⟩,Z3582⟩,⟨⟨(R u76 Z480 76),Z5410,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,Z6875,Z1322,Z1322⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z7623,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,Z4236⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5765,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),Z7011,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2755 117),(R Z7810 u52 52),(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5078,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z6474,Z997,Z997⟩,⟨(R u7 Z1984 7),Z7273,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3317⟩,⟨⟨(R u71 Z325 71),(R Z5280 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z6802,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2253 36),Z7540,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3868⟩,⟨⟨(R u76 Z581 76),Z5570,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z6897,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2507,Z7673,Z2507,Z2507⟩,Z4288⟩,⟨⟨(R u80 Z798 80),(R Z5809 u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z7042,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u63 Z2830 63),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5118 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z6622 u52 52),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2071,(R Z7330 u52 52),Z2071,Z2071⟩,Z3384⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5342,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1210,Z6831,Z1210,Z1210⟩,⟨(R (R Z2321 u61 61) u173 173),Z7580,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z4092⟩,⟨⟨Z632,(R Z5622 u107 107),Z632,Z632⟩,⟨(R Z1499 u125 125),Z6926,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7713,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,Z4396⟩,⟨⟨(R u65 Z851 65),Z5986,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1822 36),Z7147,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2911,Z4667⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5157 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,Z6713,Z1088,Z1088⟩,⟨(R u121 Z2119 121),Z7384,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489⟩,⟨⟨(R u65 Z431 65),Z5377,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,Z6857,Z1232,Z1232⟩,⟨(R u126 Z2391 126),Z7606,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4180⟩,⟨⟨(R u80 Z682 80),(R Z5717 u107 107),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u28 Z1611 28),Z6979,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2660,Z7776,Z2660,Z2660⟩,Z4463⟩,⟨⟨Z904,Z6086,Z904,Z904⟩,⟨(R u117 Z1914 117),Z7208,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2951 121),Z4950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5012 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u114 114),Z6150,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1931,Z7221,Z1931,Z1931⟩,(R u121 Z2957 121)⟩,⟨⟨Z270,Z5165,Z270,Z270⟩,⟨Z1103,Z6724,Z1103,Z1103⟩,⟨Z2151,Z7396,Z2151,Z2151⟩,Z3505⟩,⟨⟨Z459,(R Z5385 u107 107),Z459,Z459⟩,⟨(R u57 Z1242 57),Z6863,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,Z7612,Z2402,Z2402⟩,Z4199⟩,⟨⟨Z696,Z5730,Z696,Z696⟩,⟨(R u1 Z1663 1),Z6987,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7782,Z2665,Z2665⟩,Z4523⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5057,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z970,Z6406,Z970,Z970⟩,⟨Z1965,Z7261,Z1965,Z1965⟩,(R Z3121 u92 92)⟩,⟨⟨(R u7 Z304 7),(R Z5238 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z6763,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z7516,Z2198,Z2198⟩,Z3661⟩,⟨⟨Z485,Z5516,Z485,Z485⟩,⟨(R u28 (R u27 Z1343 27) 28),Z6884,(R u28 (R u27 Z1343 27) 28),(R u28 (R u27 Z1343 27) 28)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7630 u52 52),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z4259⟩,⟨⟨(R u71 Z748 71),Z5780,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,Z7021,Z1717,Z1717⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7825 u52 52),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5085,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,Z6514,Z1006,Z1006⟩,⟨(R u7 Z1995 7),Z7279,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨Z334,Z5290,Z334,Z334⟩,⟨Z1182,Z6809,Z1182,Z1182⟩,⟨(R u76 Z2281 76),Z7549,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z4059⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5603,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1464,Z6904,Z1464,Z1464⟩,⟨(R u121 Z2548 121),Z7678,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4306⟩,⟨⟨(R u80 Z808 80),Z5830,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u36 Z1771 36),Z7098,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u117 Z2864 117),Z4623⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5125,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1054,(R Z6646 u52 52),Z1054,Z1054⟩,⟨(R Z2080 u103 103),Z7342,(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3413⟩,⟨⟨(R u71 Z370 71),Z5349,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1220,Z6836,Z1220,Z1220⟩,⟨(R Z2344 u125 125),Z7585,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z4116⟩,⟨⟨Z647,Z5630,Z647,Z647⟩,⟨(R u63 Z1563 63),Z6952,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2644,Z7722,Z2644,Z2644⟩,Z4415⟩,⟨⟨Z864,Z6010,Z864,Z864⟩,⟨(R u36 Z1831 36),Z7159,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2923,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5022 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z926 27),Z6210,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7226,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z287,Z5175,Z287,Z287⟩,⟨Z1115,Z6735,Z1115,Z1115⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7494,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u76 Z469 76),Z5392,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R Z6867 u52 52),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2412,(R Z7616 u52 52),Z2412,Z2412⟩,Z4216⟩,⟨⟨(R u7 Z719 7),(R Z5753 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z7003,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2710,(R Z7792 u52 52),Z2710,Z2710⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5064 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z975 28),Z6430,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1971,Z7265,Z1971,Z1971⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z316 7),Z5266,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z6774,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z7520 u52 52),Z2242,Z2242⟩,Z3696⟩,⟨⟨(R Z515 u12 12),(R Z5542 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z6889,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨(R u80 Z2487 80),Z7639,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z4272⟩,⟨⟨(R u80 Z787 80),(R Z5791 u107 107),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u50 (R u36 Z1726 36) 50),(R Z7025 u52 52),(R u50 (R u36 Z1726 36) 50),(R u50 (R u36 Z1726 36) 50)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7843,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5107,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1015,Z6574,Z1015,Z1015⟩,⟨Z2033,(R Z7285 u52 52),Z2033,Z2033⟩,Z3357⟩,⟨⟨(R u7 Z340 7),Z5305,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1200,Z6813,Z1200,Z1200⟩,⟨Z2295,Z7556,Z2295,Z2295⟩,Z4079⟩,⟨⟨Z611,Z5610,Z611,Z611⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6910,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),Z7701,(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58) u178 178)⟩,Z4379⟩,⟨⟨(R u1 Z823 1),Z5866,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z7122,Z1791,Z1791⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5146,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),Z6678,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),Z7362,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),Z5366,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z6849,Z1224,Z1224⟩,⟨(R u126 Z2377 126),Z7599,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z4136⟩,⟨⟨Z657,Z5645,Z657,Z657⟩,⟨(R Z1600 u91 91),Z6965,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2648,(R Z7730 u52 52),Z2648,Z2648⟩,(R Z4434 u107 107)⟩,⟨⟨(R u50 Z882 50),Z6026,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1871,(R Z7170 u52 52),Z1871,Z1871⟩,(R Z2929 u128 128),(R Z4912 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5029,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z6270,Z947,Z947⟩,⟨Z1952,Z7242,Z1952,Z1952⟩,(R u121 Z3046 121)⟩,⟨⟨Z292,Z5190,Z292,Z292⟩,⟨(R Z1124 u94 94),Z6755,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2183,Z7498,Z2183,Z2183⟩,Z3546⟩,⟨⟨Z476,Z5400,Z476,Z476⟩,⟨Z1288,Z6871,Z1288,Z1288⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z7620,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,Z4228⟩,⟨⟨(R u7 Z725 7),(R Z5759 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z7007 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z7801 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5071,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,Z6462,Z982,Z982⟩,⟨Z1975,Z7269,Z1975,Z1975⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z320 71),Z5274,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),Z6799,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2247 36),Z7535,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3825⟩,⟨⟨(R u76 Z576 76),(R Z5557 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z6894,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u80 Z2495 80),Z7661,(R u80 Z2495 80),(R u80 Z2495 80)⟩,(R Z4280 u107 107)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5799 u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7035,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u126 Z2813 126),Z7847,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5113,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1021 u92 92),Z6610,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2047 36),Z7323,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5333,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1206,Z6823,Z1206,Z1206⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7564 u52 52),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4086 u107 107)⟩,⟨⟨Z626,(R Z5617 u107 107),Z626,Z626⟩,⟨(R (R Z1496 u94 94) u125 125),Z6920,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2613,Z7707,Z2613,Z2613⟩,(R Z4388 u107 107)⟩,⟨⟨(R u65 Z845 65),Z5974,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z7142,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2905,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5152,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R Z6694 u52 52),Z1077,Z1077⟩,⟨(R u57 Z2100 57),Z7371,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446⟩,⟨⟨(R u65 Z427 65),(R Z5373 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1229,(R Z6854 u52 52),Z1229,Z1229⟩,⟨(R u126 Z2386 126),(R Z7603 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4170⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5712,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6975,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2656,Z7772,Z2656,Z2656⟩,Z4450⟩,⟨⟨Z895,Z6070,Z895,Z895⟩,⟨Z1902,Z7182,Z1902,Z1902⟩,(R u57 Z2947 57),Z4919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5039,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,Z6374,Z966,Z966⟩,⟨Z1957,Z7257,Z1957,Z1957⟩,Z3105⟩,⟨⟨Z296,Z5201,Z296,Z296⟩,⟨Z1129,Z6759,Z1129,Z1129⟩,⟨Z2188,Z7506,Z2188,Z2188⟩,Z3585⟩,⟨⟨(R u76 Z481 76),Z5415,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6876 u52 52),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z7624,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,Z4243⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5766,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),Z7012,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2757 117),Z7812,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5079 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,Z6478,Z999,Z999⟩,⟨(R u7 Z1986 7),Z7274,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319⟩,⟨⟨(R u71 Z327 71),(R Z5282 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),Z6803,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z7541,Z2254,Z2254⟩,Z3918⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5579,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u28 Z1407 28),Z6898,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u57 (R u50 Z2509 50) 57),Z7674,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z4294⟩,⟨⟨(R u80 Z800 80),(R Z5814 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1763 u114 114),Z7044,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R Z2848 u53 53),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u53 53),Z6626,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2072,Z7334,Z2072,Z2072⟩,Z3385⟩,⟨⟨(R u71 Z366 71),(R Z5343 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1212,Z6832,Z1212,Z1212⟩,⟨Z2330,Z7581,Z2330,Z2330⟩,Z4095⟩,⟨⟨Z635,(R Z5623 u107 107),Z635,Z635⟩,⟨Z1553,Z6927,Z1553,Z1553⟩,⟨(R (R (R Z2637 u52 52) u59 59) u179 179),Z7714,(R (R (R Z2637 u52 52) u59 59) u179 179),(R (R (R Z2637 u52 52) u59 59) u179 179)⟩,Z4404⟩,⟨⟨(R u65 Z853 65),Z5994,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1823 36),Z7148,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2914,Z4668⟩⟩,⟨⟨⟨Z247,(R Z5158 u107 107),Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6714,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2126 121),(R Z7386 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3491⟩,⟨⟨Z436,Z5379,Z436,Z436⟩,⟨Z1233,Z6858,Z1233,Z1233⟩,⟨(R u126 Z2393 126),Z7607,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4182⟩,⟨⟨Z685,(R Z5720 u107 107),Z685,Z685⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6981,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2661,Z7777,Z2661,Z2661⟩,Z4514⟩,⟨⟨Z907,(R Z6094 u52 52),Z907,Z907⟩,⟨(R Z1919 u103 103),Z7209,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u121 Z2952 121),Z4984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5014,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u114 114),Z6154,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1937,Z7223,Z1937,Z1937⟩,(R u121 Z2961 121)⟩,⟨⟨Z272,Z5169,Z272,Z272⟩,⟨Z1105,Z6725,Z1105,Z1105⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7490,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨(R Z461 u12 12),(R Z5387 u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6864,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u63 Z2404 63),Z7613,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4200⟩,⟨⟨(R Z703 u94 94),Z5736,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1666 1),Z6988,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2697,Z7787,Z2697,Z2697⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5060,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,Z6418,Z971,Z971⟩,⟨Z1966,Z7262,Z1966,Z1966⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u7 Z305 7),Z5239,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z6766,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z7517,Z2207,Z2207⟩,Z3663⟩,⟨⟨Z486,Z5519,Z486,Z486⟩,⟨(R u28 (R u27 Z1344 27) 28),Z6885,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z7634,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z4260⟩,⟨⟨(R u71 Z749 71),Z5781,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u50 Z1720 50),Z7022,(R u50 Z1720 50),(R u50 Z1720 50)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7827,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4571⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5086,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,Z6518,Z1008,Z1008⟩,⟨(R u7 Z1996 7),(R Z7281 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3352⟩,⟨⟨(R u7 Z335 7),Z5293,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,Z6810,Z1193,Z1193⟩,⟨(R u76 Z2284 76),Z7552,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z4060⟩,⟨⟨Z599,Z5606,Z599,Z599⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6905,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7683 u52 52),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4307⟩,⟨⟨Z811,Z5835,Z811,Z811⟩,⟨(R u36 Z1773 36),Z7101,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2876 u103 103) u127 127),Z4624⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5138,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u117 Z1056 117),Z6650,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2081 u100 100) u103 103),Z7347,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,Z3415⟩,⟨⟨Z387,Z5350,Z387,Z387⟩,⟨Z1221,(R Z6837 u52 52),Z1221,Z1221⟩,⟨(R Z2345 u125 125),(R Z7586 u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z4124⟩,⟨⟨Z650,Z5633,Z650,Z650⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6955,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2645,Z7723,Z2645,Z2645⟩,Z4416⟩,⟨⟨(R u50 Z871 50),Z6014,(R u50 Z871 50),(R u50 Z871 50)⟩,⟨(R u36 Z1833 36),Z7163,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2925 u128 128),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5024 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z932 27),Z6214,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7232,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z289,Z5176,Z289,Z289⟩,⟨Z1118,Z6741,Z1118,Z1118⟩,⟨Z2163,Z7495,Z2163,Z2163⟩,Z3522⟩,⟨⟨(R u76 Z470 76),Z5394,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z6868,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u63 Z2413 63),Z7617,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u7 Z720 7),(R Z5754 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z7004,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7795,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5065,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,Z6434,Z976,Z976⟩,⟨Z1972,Z7266,Z1972,Z1972⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z317 7),(R Z5268 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z6793,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2243,Z7531,Z2243,Z2243⟩,Z3756⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z5543,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u27 Z1358 27),Z6890,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u80 Z2489 80),Z7654,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z4275⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5793 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R u50 Z1729 50),Z7026,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7844 u52 52),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5108,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),Z6578,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u36 Z2041 36),Z7287,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3372⟩,⟨⟨(R u7 Z341 7),Z5310,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1203,Z6814,Z1203,Z1203⟩,⟨Z2310,Z7557,Z2310,Z2310⟩,Z4080⟩,⟨⟨Z620,Z5612,Z620,Z620⟩,⟨Z1485,Z6911,Z1485,Z1485⟩,⟨(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R Z7703 u52 52),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178),(R (R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58) u178 178)⟩,Z4380⟩,⟨⟨(R u1 Z830 1),Z5954,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z7137,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5148 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),(R Z6682 u52 52),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2091 57),Z7364,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3441⟩,⟨⟨(R u65 Z415 65),Z5368,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1225,Z6850,Z1225,Z1225⟩,⟨(R u126 Z2380 126),Z7600,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4150⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5650,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1601 u91 91) u127 127),Z6968,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2649,Z7769,Z2649,Z2649⟩,(R Z4435 u107 107)⟩,⟨⟨Z885,Z6030,Z885,Z885⟩,⟨Z1893,Z7174,Z1893,Z1893⟩,(R Z2930 u128 128),Z4913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5031,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z6350,Z950,Z950⟩,⟨Z1953,Z7245,Z1953,Z1953⟩,(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨⟨Z293,Z5195,Z293,Z293⟩,⟨(R Z1126 u94 94),Z6756,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2185,(R Z7499 u52 52),Z2185,Z2185⟩,Z3547⟩,⟨⟨(R u76 Z478 76),Z5401,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1302 28),Z6873,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z7621 u52 52),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,Z4234⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5761,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),Z7009,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2718 u100 100) u114 114),Z7808,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5075,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z984 28),Z6466,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1976,(R Z7270 u52 52),Z1976,Z1976⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z321 71),Z5275,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),Z6800,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R Z7537 u52 52),Z2248,Z2248⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5567,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u28 (R u27 Z1399 27) 28),Z6895,(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u80 Z2498 80),Z7662,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z4283⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5800 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1760 u100 100),Z7040,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2818 126),(R Z7851 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5116,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1022 u92 92),Z6614,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2054,Z7326,Z2054,Z2054⟩,Z3380⟩,⟨⟨(R u71 Z363 71),Z5338,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1207,Z6824,Z1207,Z1207⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7572,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R Z4087 u107 107)⟩,⟨⟨Z628,(R Z5618 u107 107),Z628,Z628⟩,⟨(R (R Z1497 u94 94) u125 125),Z6923,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2632,Z7708,Z2632,Z2632⟩,Z4391⟩,⟨⟨(R u65 Z847 65),Z5978,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1819 36),Z7145,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2908,Z4664⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5154,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z6698,Z1079,Z1079⟩,⟨(R u121 Z2115 121),Z7377,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3447⟩,⟨⟨(R u65 Z428 65),Z5374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1230,Z6855,Z1230,Z1230⟩,⟨(R u126 Z2388 126),Z7604,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4172⟩,⟨⟨(R u80 Z679 80),Z5714,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6976,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2658,(R Z7774 u52 52),Z2658,Z2658⟩,Z4459⟩,⟨⟨Z901,Z6074,Z901,Z901⟩,⟨(R u117 Z1903 117),Z7185,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5040,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u91 91),Z6382,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1961,Z7258,Z1961,Z1961⟩,(R Z3118 u128 128)⟩,⟨⟨Z297,Z5203,Z297,Z297⟩,⟨(R u7 Z1132 7),Z6760,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,Z7508,Z2193,Z2193⟩,Z3586⟩,⟨⟨(R u76 Z482 76),Z5511,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6878,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2454,(R Z7625 u52 52),Z2454,Z2454⟩,Z4244⟩,⟨⟨(R u71 Z742 71),Z5769,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z7016,Z1706,Z1706⟩,⟨(R u117 Z2761 117),(R Z7813 u52 52),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4560⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5080,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z6502,Z1000,Z1000⟩,⟨(R u7 Z1987 7),Z7275,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3321⟩,⟨⟨(R u71 Z328 71),(R Z5283 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R Z6804 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2256 36),Z7542,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3955⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5584,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z6899 u52 52),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u57 Z2521 57),Z7675,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4295⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5818,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z7047,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u117 Z2852 117),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5120,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),Z6634,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2077 u100 100) u103 103),Z7337,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3388⟩,⟨⟨(R u71 Z367 71),Z5344,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1213,Z6833,Z1213,Z1213⟩,⟨Z2336,Z7582,Z2336,Z2336⟩,Z4096⟩,⟨⟨Z641,Z5625,Z641,Z641⟩,⟨(R u27 Z1554 27),Z6929,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2639 u59 59) u179 179),Z7715,(R (R Z2639 u59 59) u179 179),(R (R Z2639 u59 59) u179 179)⟩,Z4411⟩,⟨⟨(R u65 Z854 65),Z5998,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1825 36),Z7152,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2916,Z4698⟩⟩,⟨⟨⟨Z267,(R Z5160 u107 107),Z267,Z267⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6718,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z7389,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨Z440,Z5380,Z440,Z440⟩,⟨Z1234,Z6859,Z1234,Z1234⟩,⟨(R u126 Z2394 126),Z7608,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z4183⟩,⟨⟨Z687,(R Z5722 u107 107),Z687,Z687⟩,⟨(R u80 Z1640 80),Z6983,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2662,Z7778,Z2662,Z2662⟩,Z4516⟩,⟨⟨Z911,Z6138,Z911,Z911⟩,⟨Z1924,(R Z7213 u52 52),Z1924,Z1924⟩,(R u121 Z2953 121),Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5019,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z916 u114 114),Z6202,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7224,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2962 121)⟩,⟨⟨Z285,Z5170,Z285,Z285⟩,⟨Z1108,Z6726,Z1108,Z1108⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7492,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R Z462 u12 12),(R Z5388 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1268 121),Z6865,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2407 63),Z7614,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z4211⟩,⟨⟨Z705,Z5745,Z705,Z705⟩,⟨(R u1 Z1672 1),Z7001,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2699,(R Z7789 u52 52),Z2699,Z2699⟩,Z4527⟩⟩,⟨⟨⟨Z35,Z5062,Z35,Z35⟩,⟨(R u28 Z972 28),Z6422,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1968,(R Z7263 u52 52),Z1968,Z1968⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z306 7),Z5245,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),Z6772,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2210 u59 59) u171 171),Z7518,(R (R Z2210 u59 59) u171 171),(R (R Z2210 u59 59) u171 171)⟩,Z3665⟩,⟨⟨Z491,Z5532,Z491,Z491⟩,⟨(R u28 (R u27 Z1346 27) 28),Z6887,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨(R u80 Z2484 80),Z7636,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z4262⟩,⟨⟨(R u71 Z751 71),Z5786,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),Z7023,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7828 u52 52),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,(R Z6526 u52 52),Z1009,Z1009⟩,⟨(R u7 Z1997 7),Z7283,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3353⟩,⟨⟨(R u7 Z337 7),Z5296,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1195,Z6811,Z1195,Z1195⟩,⟨(R u76 Z2287 76),Z7553,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z4068⟩,⟨⟨Z602,(R Z5608 u107 107),Z602,Z602⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6908,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7697,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4308⟩,⟨⟨(R u1 Z814 1),Z5845,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1777,(R Z7105 u52 52),Z1777,Z1777⟩,Z2878,Z4631⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5139 u107 107),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u117 Z1058 117),Z6654,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,Z7348,Z2083,Z2083⟩,Z3422⟩,⟨⟨(R u1 Z389 1),Z5363,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,Z6838,Z1222,Z1222⟩,⟨(R Z2346 u125 125),Z7597,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z4128⟩,⟨⟨Z651,Z5635,Z651,Z651⟩,⟨Z1581,Z6962,Z1581,Z1581⟩,⟨Z2646,(R Z7728 u52 52),Z2646,Z2646⟩,Z4427⟩,⟨⟨(R u50 Z877 50),Z6018,(R u50 Z877 50),(R u50 Z877 50)⟩,⟨(R u36 Z1836 36),Z7167,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2926 u128 128),Z4723⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5026 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z6218,Z940,Z940⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7239,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z290,Z5184,Z290,Z290⟩,⟨Z1121,Z6742,Z1121,Z1121⟩,⟨Z2173,Z7496,Z2173,Z2173⟩,Z3524⟩,⟨⟨Z472,Z5395,Z472,Z472⟩,⟨(R u121 Z1280 121),Z6869,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u63 Z2418 63),Z7618,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z4223⟩,⟨⟨(R u7 Z722 7),(R Z5756 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z7005,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2714 u114 114),Z7798,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5066,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z978 28),(R Z6442 u52 52),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1973,Z7267,Z1973,Z1973⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z318 71),Z5269,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),Z6795,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2244 36),Z7533,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3818⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5549,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u28 (R u27 Z1395 27) 28),Z6892,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨Z2491,Z7656,Z2491,Z2491⟩,(R Z4278 u107 107)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5794 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1743,Z7028,Z1743,Z1743⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7845,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5110,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1018 u92 92),Z6586,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u36 Z2042 36),(R Z7288 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z5331 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1204,Z6815,Z1204,Z1204⟩,⟨Z2313,Z7561,Z2313,Z2313⟩,Z4083⟩,⟨⟨Z621,Z5614,Z621,Z621⟩,⟨Z1487,Z6916,Z1487,Z1487⟩,⟨(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),Z7705,(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178),(R (R (R (R u50 Z2585 50) u54 54) u58 58) u178 178)⟩,Z4384⟩,⟨⟨(R u65 Z840 65),Z5958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7139,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R (R (R Z2903 u52 52) u64 64) u184 184),Z4655⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5149,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z6686,Z1070,Z1070⟩,⟨(R u57 Z2093 57),Z7365,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3443⟩,⟨⟨(R u65 Z418 65),Z5370,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1226,Z6851,Z1226,Z1226⟩,⟨(R u126 Z2382 126),Z7601,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4154 u107 107)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5708 u107 107),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6969 u52 52),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2651,Z7770,Z2651,Z2651⟩,Z4439⟩,⟨⟨Z891,Z6038,Z891,Z891⟩,⟨(R Z1894 u53 53),Z7175,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u57 Z2945 57),Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5034,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,Z6358,Z956,Z956⟩,⟨Z1954,(R Z7246 u52 52),Z1954,Z1954⟩,Z3071⟩,⟨⟨Z294,Z5198,Z294,Z294⟩,⟨(R Z1127 u94 94),Z6757,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2186,Z7503,Z2186,Z2186⟩,Z3550⟩,⟨⟨(R u76 Z479 76),Z5409,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z6874,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7622,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z4235⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5763,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),Z7010,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2748 117),Z7809,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5077,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z987 28),Z6470,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1981 7),Z7272,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z324 71),(R Z5278 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z6801,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2250 36),Z7539,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5569,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z6896,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R Z2501 u128 128),Z7667,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4286⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R Z5808 u107 107),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7041,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2825,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5117,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z6618,Z1023,Z1023⟩,⟨Z2070,Z7329,Z2070,Z2070⟩,Z3382⟩,⟨⟨(R u71 Z364 71),Z5341,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1209,Z6830,Z1209,Z1209⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7579,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4088 u107 107)⟩,⟨⟨Z631,(R Z5620 u107 107),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z6925,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7712,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,Z4392⟩,⟨⟨(R u65 Z849 65),Z5982,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1820 36),Z7146,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2910,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5155,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z6710 u52 52),Z1082,Z1082⟩,⟨(R u121 Z2117 121),Z7383,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3449⟩,⟨⟨(R u65 Z430 65),Z5375,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1231,Z6856,Z1231,Z1231⟩,⟨(R u126 Z2390 126),Z7605,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z4178⟩,⟨⟨(R u80 Z680 80),Z5715,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1606,Z6978,Z1606,Z1606⟩,⟨Z2659,Z7775,Z2659,Z2659⟩,Z4462⟩,⟨⟨Z902,Z6082,Z902,Z902⟩,⟨(R u117 Z1905 117),Z7207,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2949 121),Z4945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5049,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u91 91),Z6386,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1962,Z7259,Z1962,Z1962⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z298,Z5206,Z298,Z298⟩,⟨(R u7 Z1135 7),Z6761,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z7513,Z2194,Z2194⟩,Z3613⟩,⟨⟨Z483,(R Z5512 u107 107),Z483,Z483⟩,⟨(R Z1339 u94 94),(R Z6879 u52 52),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7627,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4247⟩,⟨⟨(R u71 Z745 71),Z5771,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z7018,Z1712,Z1712⟩,⟨(R u117 Z2764 117),Z7823,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5081,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z6506,Z1002,Z1002⟩,⟨(R u7 Z1990 7),(R Z7276 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3325⟩,⟨⟨(R u71 Z330 71),Z5287,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),Z6805,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2259 36),Z7546,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z4051⟩,⟨⟨(R u76 Z587 76),Z5598,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1447,Z6900,Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7676 u52 52),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4303⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5820,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1765,Z7062,Z1765,Z1765⟩,(R u117 Z2855 117),(R Z4611 u107 107)⟩⟩,⟨⟨⟨Z141,Z5122,Z141,Z141⟩,⟨Z1051,Z6638,Z1051,Z1051⟩,⟨(R (R Z2078 u100 100) u103 103),Z7338,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3390⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5345,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1215,Z6834,Z1215,Z1215⟩,⟨Z2339,Z7583,Z2339,Z2339⟩,Z4114⟩,⟨⟨Z644,Z5627,Z644,Z644⟩,⟨(R u63 Z1557 63),Z6931,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2642,Z7717,Z2642,Z2642⟩,Z4412⟩,⟨⟨(R u65 Z856 65),Z6002,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1827 36),Z7153,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2917,Z4702⟩⟩,⟨⟨⟨Z268,(R Z5162 u107 107),Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6720,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2136,(R Z7393 u52 52),Z2136,Z2136⟩,Z3500⟩,⟨⟨Z447,(R Z5382 u107 107),Z447,Z447⟩,⟨Z1235,Z6860,Z1235,Z1235⟩,⟨Z2396,Z7609,Z2396,Z2396⟩,Z4184⟩,⟨⟨(R u80 Z689 80),(R Z5723 u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6985,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2663,Z7779,Z2663,Z2663⟩,(R Z4518 u107 107)⟩,⟨⟨(R Z912 u114 114),Z6142,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1925,Z7218,Z1925,Z1925⟩,(R u121 Z2955 121),Z5007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27711 ok27711)
