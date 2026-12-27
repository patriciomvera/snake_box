import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s39890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 7969930269934786052116) (lf 57349)) (node (lf 15235113123) (lf 109961632350236) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 9150566950839874437184) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 1130517867088445482) (lf 2023669) (lf 2023669))) (node (node (lf 110510650499205) (lf 17046757502) (lf 7453277329477995986980) (lf 110510650499205)) (node (lf 4228259887) (lf 11543199788) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 1144030862041071700) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975096895) (lf 1130522267282505802) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1204243) (lf 981901276328181844) (lf 909834889216999492) (lf 1204243)) (node (lf 32439015923739) (lf 14630600794) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087631) (lf 1130493675819008012) (lf 6376087631) (lf 6376087631)) (node (lf 3211559) (lf 999900281473581064) (lf 3211559) (lf 3211559))) (node (node (lf 981871590655615114) (lf 94561892663320) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1026937276696404162) (lf 1035933474257109050) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720846502) (lf 1103472078994309146) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 7305676342096147333132) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335429) (lf 109960223064088) (lf 972878684648833046) (lf 1335429)) (node (lf 10847144907794593103878) (lf 85767678803996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124497688531386436) (lf 1144024264971223112) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2040053) (lf 134701986414640) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 9060401210) (lf 972867686445547556) (lf 1155085)) (node (lf 16040452263) (lf 704570) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 1144040757645852758) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 1130534363252768862) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 1035947770123173978) (lf 118759604682840) (lf 1220629)) (node (lf 11732696719620923834398) (lf 94563771826220) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6376071249) (lf 1130525561656688652) (lf 6376071249) (lf 6376071249)) (node (lf 3178801) (lf 8191264170624869285896) (lf 3178801) (lf 3178801))) (node (node (lf 990895282651873428) (lf 105558217064472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 109964519030918) (lf 7114162234) (lf 109964519030918) (lf 109964519030918)) (node (lf 109412288176133265261609034) (lf 134700510019610) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 7453367388276404027404) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 139647037456408) (lf 972859989864153110) (lf 2483101701)) (node (lf 783720904639398026) (lf 8043681221830785957916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465225) (lf 1026930673317609544) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 16845832296) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 900825487650652224) (lf 8781650069469870669862) (lf 385055)) (node (lf 483379) (lf 139650862661696) (lf 483379) (lf 483379)) (node (lf 8120901657) (lf 1144050653250650218) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 7969660047360073564168) (lf 3293453) (lf 3293453))) (node (node (lf 10256524826167014998022) (lf 1144040758250029158) (lf 936856481612562500) (lf 10256524826167014998022)) (node (lf 106115624304824) (lf 900814489246040108) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930430971973) (lf 1103489670777962516) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506491) (lf 7010429357724455305228) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 5771984920) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852101) (lf 1117012562409111610) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076833871) (lf 1103492970386636836) (lf 61030076833871) (lf 61030076833871)) (node (lf 3342697) (lf 7231817312605183361044) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221798021) (lf 11543863340) (lf 7674755346455666966554) (lf 13221798021)) (node (lf 97318390292645) (lf 981870486714236956) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 119853881704524) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 1103496271069052996) (lf 2056411) (lf 2056411))) (node (node (lf 139277) (lf 109960223178824) (lf 909820590197129258) (lf 139277)) (node (lf 12819259559) (lf 16643981388) (lf 12819259559) (lf 12819259559)) (node (lf 12765696388194831515674) (lf 1130514566271811592) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326231) (lf 6493992579054663139336) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 85769020735512) (lf 972891875701358672) (lf 1269787)) (node (lf 15235342531) (lf 8412697176895033917484) (lf 15235342531) (lf 15235342531)) (node (lf 65428391796839) (lf 134702523662358) (lf 65428391796839) (lf 65428391796839)) (node (lf 3227975) (lf 6272586616372495335436) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 7114244120) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 105558888251456) (lf 119310502125705) (lf 119310502125705)) (node (lf 15973843152) (lf 1130514568285077542) (lf 15973843152) (lf 15973843152)) (node (lf 3375481) (lf 972878684514615316) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548869) (lf 3506559) (lf 7453178242589612261398) (lf 548869)) (node (lf 6778363941) (lf 119857237147676) (lf 6778363941) (lf 6778363941)) (node (lf 13624688778) (lf 9371972915721065496640) (lf 13624688778) (lf 13624688778)) (node (lf 2007219) (lf 138000118644778) (lf 2007219) (lf 2007219))) (node (node (lf 109960357789828) (lf 94567328596012) (lf 936849888569327652) (lf 109960357789828)) (node (lf 7449468971) (lf 116559775957036) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 9150611997831264501844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 1103512764146368586) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422773267) (lf 1117009263874179083) (lf 909835988728627270) (lf 3422773267)) (node (lf 11585104749883086422042) (lf 15301689444) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8523604047) (lf 1130500272888872972) (lf 8523604047) (lf 8523604047)) (node (lf 3326247) (lf 7453367386077380771848) (lf 3326247) (lf 3326247))) (node (node (lf 1946378261) (lf 954857684640038936) (lf 1946378261) (lf 1946378261)) (node (lf 1026937276696404100) (lf 109956263641146) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9076870067985174806694) (lf 1130500273828397082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 765688909446594572) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 116557561364504) (lf 7453367393773962166294) (lf 1335431)) (node (lf 15503515811) (lf 85769020981276) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 8486457146985404858440) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 134703329247300) (lf 8523817079) (lf 8523817079))) (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 909828290939273254) (lf 81000834017446539126980612)) (node (lf 1369121227842879504) (lf 868410) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5973401673) (lf 1026940568922259546) (lf 5973401673) (lf 5973401673)) (node (lf 3350935) (lf 5682227753418909384712) (lf 3350935) (lf 3350935))) (node (node (lf 5704491029) (lf 119853881704459) (lf 7453376422963449479230) (lf 5704491029)) (node (lf 17114341567) (lf 1116987273641410604) (lf 17114341567) (lf 17114341567)) (node (lf 193520355442768) (lf 1130534357749841932) (lf 193520355442768) (lf 193520355442768)) (node (lf 3309873) (lf 8191291192222633558024) (lf 3309873) (lf 3309873))) (node (node (lf 1302559) (lf 105560230330392) (lf 1302559) (lf 1302559)) (node (lf 126457193447558) (lf 981901273039798330) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 1130494776941264932) (lf 1941613) (lf 1941613)) (node (lf 3490145) (lf 7969903243938975268876) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 85765799510027) (lf 7453250302382673575962) (lf 4630618117)) (node (lf 95668988559498) (lf 9150485866255372320796) (lf 95668988559498) (lf 95668988559498)) (node (lf 14027399313) (lf 9371981927318366765128) (lf 14027399313) (lf 14027399313)) (node (lf 206716307161176) (lf 1130512370872401982) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187979) (lf 105562176667712) (lf 7969786166841337839658) (lf 1187979)) (node (lf 20669939732) (lf 119860189937736) (lf 20669939732) (lf 20669939732)) (node (lf 14564360392) (lf 1130488177992351752) (lf 14564360392) (lf 14564360392)) (node (lf 3244303) (lf 7305586267904576503816) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 139646433312779) (lf 8191264204709729747014) (lf 10671546515)) (node (lf 1597507) (lf 9150485875051465343020) (lf 1597507) (lf 1597507)) (node (lf 13134568226422340206660) (lf 1103500665894404116) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244351) (lf 7674512144379207122956) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 7114162200) (lf 14966841503) (lf 14966841503)) (node (lf 48933166948361) (lf 126450951569466) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503516619794991923246) (lf 134701181108260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3457387) (lf 6272631656766815633428) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 12885426187) (lf 8781559990880253329434) (lf 188423)) (node (lf 97318390243469) (lf 1116978477548617756) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 1117018059967332428) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 134703328591940) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 116557561364556) (lf 7453340386469849055280) (lf 3288473609)) (node (lf 16577454231) (lf 125358553464916) (lf 16577454231) (lf 16577454231)) (node (lf 122610245066907) (lf 1130522262853320712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 7674584199774221926408) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 475160) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1026915280154820652) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365639) (lf 1130511268676403222) (lf 61029808365639) (lf 61029808365639)) (node (lf 3457353) (lf 7453178237092054122508) (lf 3457353) (lf 3457353))) (node (node (lf 3422871587) (lf 119853881704472) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013001) (lf 1116998268757835840) (lf 119311039013001) (lf 119311039013001)) (node (lf 15839396016) (lf 1130525563401519142) (lf 15839396016) (lf 15839396016)) (node (lf 3473785) (lf 7453340371076686266388) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548875) (lf 85771235328024) (lf 7453223278585886048278) (lf 548875)) (node (lf 94569074278532) (lf 136349911810076) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1144019866924957760) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 1103489672657010736) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 94565113888779) (lf 7453340379872779288612) (lf 106507)) (node (lf 11879702699) (lf 126455380754476) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 9372062998708729348180) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678942) (lf 1130525566220091472) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013707411) (lf 119856096297046) (lf 108864000032838) (lf 12013707411)) (node (lf 105565801250972) (lf 136354877866086) (lf 105565801250972) (lf 105565801250972)) (node (lf 69825364451359) (lf 1103489670241091596) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260715) (lf 882780300735184904) (lf 3260715) (lf 3260715))) (node (node (lf 1279038238836817932) (lf 1144008871808172056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630151012419) (lf 1026930672914726970) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500738633) (lf 1103489671180615706) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424599) (lf 7969786150348663422988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 125353386082328) (lf 8191246163922941165590) (lf 1597579)) (node (lf 32438613270563) (lf 7822284264148849655836) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 1026930672914841672) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 134704134553680) (lf 8523800663) (lf 8523800663))) (node (node (lf 702640716170477700) (lf 7114014731) (lf 8191246172719034187814) (lf 702640716170477700)) (node (lf 11879702701) (lf 12885524544) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 1117012562409242714) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 7231754255613330292744) (lf 3211529) (lf 3211529))) (node (node (lf 85771907383428) (lf 1144034161180262490) (lf 8781560010671462629438) (lf 85771907383428)) (node (lf 17114325151) (lf 864785692227010604) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 1103472078591655956) (lf 7181492323) (lf 7181492323)) (node (lf 3424565) (lf 999873891047030792) (lf 3424565) (lf 3424565))) (node (node (lf 778271) (lf 109956934729752) (lf 778271) (lf 778271)) (node (lf 57729259987013) (lf 1117009263874179130) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693645) (lf 134702523777060) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 7453160227091591118868) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000343173) (lf 85770967367708) (lf 999900282681540634) (lf 10000343173)) (node (lf 59926672416811) (lf 1026906483658948636) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 116554004594764) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 1103500668712976446) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302667) (lf 105560230330379) (lf 999900283755282474) (lf 1302667)) (node (lf 12416606375) (lf 136352864600136) (lf 12416606375) (lf 12416606375)) (node (lf 136354006204616) (lf 1130500272620437512) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178773) (lf 8191029983444245594120) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 10469212184) (lf 936857581124190278) (lf 48929945346069)) (node (lf 5570650179) (lf 1026915279751970860) (lf 5570650179) (lf 5570650179)) (node (lf 125909316706469) (lf 137998642249748) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 8781316788803793485836) (lf 3375425) (lf 3375425))) (node (node (lf 4362313753) (lf 981901273039798296) (lf 4362313753) (lf 4362313753)) (node (lf 57729796874249) (lf 139646433312826) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114718439) (lf 1130496976098770982) (lf 17114718439) (lf 17114718439)) (node (lf 3309935) (lf 7453232284685629177876) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 1106006) (lf 7305676355290286866468) (lf 1237127)) (node (lf 8707709976289488486564) (lf 9150566931048665137180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531272257522401300) (lf 136347495776332) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2007229) (lf 1103500669249847366) (lf 2007229) (lf 2007229))) (node (node (lf 5436219409) (lf 126450682920971) (lf 7969903263730184568880) (lf 5436219409)) (node (lf 1107986675349635222) (lf 139652204838996) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956933029609626) (lf 1130534357481406472) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 8191102041038283653128) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 14227767320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97926681079912863791333380) (lf 1116987273641803820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 1130514567211335702) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 7305649320498383061004) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 1144039658134208536) (lf 11208532131) (lf 11208532131)) (node (lf 972891882211819656) (lf 9150539929242110165056) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 974899) (lf 1130534359494672422) (lf 974899) (lf 974899)) (node (lf 3219847) (lf 7453376399873705295892) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138712) (lf 6494019608349008805910) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 7822194192156302082076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1026930672914759752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 1130517867491098672) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 5100748811) (lf 882795693897973796) (lf 1155211)) (node (lf 11745452199) (lf 12885426234) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1144034160575987798) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 134704670769240) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 136348502523990) (lf 111063023288394) (lf 14161207443)) (node (lf 69823350956063) (lf 139654620758136) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967062686) (lf 1130514566540247052) (lf 14967062686) (lf 14967062686)) (node (lf 3391789) (lf 8191246156226359771144) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 125351036928024) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 5771984954) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 59930564976683) (lf 1130514567479771162) (lf 59930564976683) (lf 59930564976683)) (node (lf 3440987) (lf 999900281742016524) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 7113736203) (lf 909809595080851478) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8412697192288196706376) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 138003206307928) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 136348770959418) (lf 909818391173873702) (lf 253969)) (node (lf 11879686289) (lf 125357211287616) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 1144039658134257764) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326217) (lf 828743704423596040) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 1144039658738401380) (lf 7674755369545411149892) (lf 954848892909928580)) (node (lf 175926223028272) (lf 9150449846254446313516) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 6124985642184786214924) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 109958276907032) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 136347495612474) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941677) (lf 1103489671851704356) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 675621314945531924) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 1116978477548142603) (lf 882790196339834906) (lf 11074117765)) (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 7114244172) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 138001460822078) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 1116998270033264704) (lf 7453376411968333201450) (lf 1433759)) (node (lf 16577454265) (lf 14630469708) (lf 16577454265) (lf 16577454265)) (node (lf 50033349713947) (lf 1103489669972656136) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7453178234893030866952) (lf 3211543) (lf 3211543))) (node (node (lf 1677893641) (lf 85767007469592) (lf 8781650087062056714310) (lf 1677893641)) (node (lf 14161584323) (lf 1144008871808434220) (lf 14161584323) (lf 14161584323)) (node (lf 1099004218327990436) (lf 1130494776001740822) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567))) (node (node (lf 204817) (lf 1117009263874179096) (lf 204817) (lf 204817)) (node (lf 119310502125765) (lf 8412616123096857378880) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960209) (lf 1103490771497566246) (lf 16040960209) (lf 16040960209)) (node (lf 3391859) (lf 7453277320681902964756) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9739988966106397196292) (lf 1106026) (lf 8191120070829955956772) (lf 9739988966106397196292)) (node (lf 8707709976289488437388) (lf 9371981903129110954012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117112149942421) (lf 1026937269984608340) (lf 117112149942421) (lf 117112149942421)) (node (lf 1126034063100707004) (lf 138001997692998) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 11879456905) (lf 136348770959436) (lf 909831590682116158) (lf 11879456905)) (node (lf 16644571321) (lf 868438) (lf 16644571321) (lf 16644571321)) (node (lf 14832803997) (lf 1130485979237498892) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 891813890416492552) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 15435874328) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377215173) (lf 105558217064506) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 1130525562327777302) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 738667311682322444) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 1144050653250650136) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 105560230510656) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1130511270018580522) (lf 811091) (lf 811091)) (node (lf 3441021) (lf 7674755343157132083220) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 936830093333495828) (lf 90117)) (node (lf 8338730055520019054755) (lf 10469605404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 9371927879724791709760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 1130522265135022122) (lf 2056437) (lf 2056437))) (node (node (lf 79174032212100) (lf 17046683659) (lf 7969786163542802956324) (lf 79174032212100)) (node (lf 7449485359) (lf 105564659515436) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 9150566961834990714964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 1130525565817438282) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 1026937272601968724) (lf 972885284000301124) (lf 1543675923)) (node (lf 11585104751532957909034) (lf 136354072559706) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8523604059) (lf 1103473177566429196) (lf 8523604059) (lf 8523604059)) (node (lf 3227943) (lf 101164197412872) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 864785690750451736) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 954873085387358340) (lf 105560230330426) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 1130493676758532122) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 7453250294686092181516) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597573) (lf 9060319256) (lf 999900282413105174) (lf 1597573)) (node (lf 1324114368157466630) (lf 981870486714007580) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 12249124497688531386380) (lf 954873077937373256) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007269) (lf 138000521297968) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 9328836666) (lf 999889284209819684) (lf 42334217805837)) (node (lf 16040583343) (lf 14630469690) (lf 16040583343) (lf 16040583343)) (node (lf 5973401685) (lf 136347495776342) (lf 5973401685) (lf 5973401685)) (node (lf 3285391) (lf 134706147213416) (lf 3285391) (lf 3285391))) (node (node (lf 1946361877) (lf 1035947770391609434) (lf 1071975470918910040) (lf 1946361877)) (node (lf 11732696719070832476190) (lf 981879282807029804) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 778329) (lf 134699570495500) (lf 778329) (lf 778329)) (node (lf 3211569) (lf 909801898499457032) (lf 3211569) (lf 3211569))) (node (node (lf 990895282651873420) (lf 954868679756480536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 136347495530554) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133265261609002) (lf 137999044902938) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3375457) (lf 7453376395475658784780) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 999881587628425238) (lf 4630585349)) (node (lf 783720904639398026) (lf 8412616103305648078876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 9150611991234194735176) (lf 5436448841) (lf 5436448841)) (node (lf 66528440295513) (lf 138004682702958) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 647199) (lf 105562176585792) (lf 828759099868315690) (lf 647199)) (node (lf 1466531) (lf 13422395464) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 1130480481410842632) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326221) (lf 8191020976244990836744) (lf 3326221) (lf 3326221))) (node (node (lf 84023517438318590189256710) (lf 1144040757645852683) (lf 972885278631592004) (lf 84023517438318590189256710)) (node (lf 106115624304816) (lf 8043681230626878980140) (lf 106115624304816) (lf 106115624304816)) (node (lf 59930430971941) (lf 1130512368053829652) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 119852807847960) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 1144034160575987770) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 1130514568150859812) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359083) (lf 7305604288900155785236) (lf 3359083) (lf 3359083)))) (node (node (node (lf 7231862348606289805445) (lf 1105978) (lf 7969903251635556663322) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1026906483659030556) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 1144034160575987788) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1007725) (lf 1103500669115629636) (lf 1007725) (lf 1007725))) (node (node (lf 3288473613) (lf 109958276907019) (lf 909828291610361904) (lf 3288473613)) (node (lf 12819259543) (lf 17046683724) (lf 12819259543) (lf 12819259543)) (node (lf 122610379350227) (lf 1130517864806744072) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162395) (lf 7231862342004387381256) (lf 3162395) (lf 3162395))) (node (node (lf 50029859676187) (lf 1116978477548142616) (lf 999913473465630800) (lf 50029859676187)) (node (lf 14161633475) (lf 8486484153190006341676) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 138001058545686) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260743) (lf 828747003226963980) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 136347495612440) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013061) (lf 1026926274868248640) (lf 119311039013061) (lf 119311039013061)) (node (lf 15973843120) (lf 1130517866820010022) (lf 15973843120) (lf 15973843120)) (node (lf 3408249) (lf 999900282278887444) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548871) (lf 3539327) (lf 6272631657866327261206) (lf 548871)) (node (lf 10773348923200854310916) (lf 125354795368476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14631395466) (lf 9150620994035402981440) (lf 14631395466) (lf 14631395466)) (node (lf 2056439) (lf 1130534359763107882) (lf 2056439) (lf 2056439))) (node (node (lf 109960827576454) (lf 94563100622859) (lf 999900283352629284) (lf 109960827576454)) (node (lf 4228243495) (lf 11543429164) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834291348) (lf 9371981933915436531796) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884496544365527102) (lf 1130534361910591562) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570256915) (lf 1117009265149542484) (lf 936857586492899398) (lf 5570256915)) (node (lf 12953559213) (lf 136354743648356) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 134702523580428) (lf 8523603999) (lf 8523603999)) (node (lf 3162411) (lf 7674728314962298044424) (lf 3162411) (lf 3162411))) (node (node (lf 1946378253) (lf 94563771711512) (lf 1946378253) (lf 1946378253)) (node (lf 1630279) (lf 954873077803057210) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 134702523695130) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 828759097855049740) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 9060401176) (lf 7674728322658879438870) (lf 1597575)) (node (lf 15503581351) (lf 1144000075715264540) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 954873079279550536) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 138001998348358) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321394720901) (lf 125351036928011) (lf 972878685722574886) (lf 86321394720901)) (node (lf 11215908654132681342992) (lf 16643981370) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901719) (lf 9371972930014716657754) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 6051162634893771505672) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 119856096428122) (lf 7674755366246876266558) (lf 83418980732527781374738436)) (node (lf 140200686117039) (lf 1144008871808286764) (lf 140200686117039) (lf 140200686117039)) (node (lf 1859683) (lf 1103464382010146836) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 936823496263729160) (lf 3326257) (lf 3326257))) (node (node (lf 253979) (lf 1116998268757737496) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 1026937269984591930) (lf 1646665) (lf 1646665)) (node (lf 7315742821) (lf 1103475378200330276) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 909804097522712588) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 85771235573788) (lf 7453277323980437848090) (lf 2483200005)) (node (lf 1417261) (lf 954848888547278876) (lf 1417261) (lf 1417261)) (node (lf 14027391120) (lf 1117002666804592712) (lf 14027391120) (lf 14027391120)) (node (lf 206716307046488) (lf 1103492972131467326) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187975) (lf 105558888153099) (lf 792726999885283370) (lf 1187975)) (node (lf 169328146415636) (lf 125357748158536) (lf 169328146415636) (lf 169328146415636)) (node (lf 16644776148) (lf 1130493675550572552) (lf 16644776148) (lf 16644776148)) (node (lf 3260687) (lf 7453160220494521352200) (lf 3260687) (lf 3260687))) (node (node (lf 86871553228934) (lf 1144050653854679160) (lf 909835983359918150) (lf 86871553228934)) (node (lf 4765294659) (lf 9371846803936382615596) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206628) (lf 972858891627593748) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3277119) (lf 7969660049559096819724) (lf 3277119) (lf 3277119))) (node (node (lf 999903581552459926) (lf 136347495530520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729259970569) (lf 1117019159478976570) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538449985582) (lf 1103512761596231716) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3162479) (lf 6493992585651732906004) (lf 3162479) (lf 3162479)))) (node (node (node (lf 319495) (lf 12886040640) (lf 936833391868379162) (lf 319495)) (node (lf 103915728511117) (lf 1144000075715493916) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531272257522516036) (lf 1144039658134208588) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056381) (lf 1103512763743715396) (lf 2056381) (lf 2056381))) (node (node (lf 5435957257) (lf 9060401228) (lf 7453367408067613327408) (lf 5435957257)) (node (lf 855785096216887446) (lf 126458065109076) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122610245001371) (lf 1130525561388253192) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 8191093033839028895752) (lf 3293467) (lf 3293467))) (node (node (lf 50031738740763) (lf 12885426200) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 9150611975841031946284) (lf 55530505183301) (lf 55530505183301)) (node (lf 56631493189671) (lf 1130512368188047382) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490121) (lf 7969687071156861091852) (lf 3490121) (lf 3490121))) (node (node (lf 6644097059) (lf 1117012562409111576) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819716) (lf 1144019866924712000) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007735) (lf 134701315325990) (lf 1007735) (lf 1007735)) (node (lf 3506553) (lf 7453367392674450538516) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286739) (lf 196615) (lf 738672809240461334) (lf 286739)) (node (lf 125355869642914) (lf 139648446742556) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162635) (lf 9372062987713613070400) (lf 59928820162635) (lf 59928820162635)) (node (lf 2056419) (lf 1130512369932877872) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 94567328989228) (lf 7305793448880598712356) (lf 221195)) (node (lf 11879702695) (lf 11543593004) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 1026940568519524438) (lf 52232641470535) (lf 52232641470535)) (node (lf 1148555360443678910) (lf 138002668781648) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14161191059) (lf 125353386082390) (lf 936859785516154954) (lf 14161191059)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 105785658223678075989245982) (lf 1130512367516958732) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 7453376393276635529224) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 105557411708952) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 109958276907066) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353597059760200) (lf 1130511268944838682) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490135) (lf 792710507210866700) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 125353654517784) (lf 7674755344256643710998) (lf 1335443)) (node (lf 58827831877675) (lf 8043645193033766928412) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1035937872303800392) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 138002669437008) (lf 7986798679) (lf 7986798679))) (node (node (lf 774698310208405636) (lf 9329000506) (lf 7674755353052736733222) (lf 774698310208405636)) (node (lf 12953460911) (lf 116561118134336) (lf 12953460911) (lf 12953460911)) (node (lf 5973385289) (lf 1144034160576118874) (lf 5973385289) (lf 5973385289)) (node (lf 3227913) (lf 7453115184498247565320) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 1144034161448697946) (lf 7674737355146901635140) (lf 954848892909928580)) (node (lf 1144019871287591070) (lf 8043645201829859950636) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504023779) (lf 1130493676355878932) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 5534689831825006821388) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 981894675969933336) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 1144030862041055290) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 138001058660388) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 7674521155976508391444) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074084997) (lf 85771235803164) (lf 101165405372442) (lf 11074084997)) (node (lf 24741897609229) (lf 85769021128732) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 1026937269984591948) (lf 6107619411) (lf 6107619411)) (node (lf 136905573990584) (lf 1103503967247908926) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433739) (lf 105562445267008) (lf 101166479114282) (lf 1433739)) (node (lf 12416606359) (lf 139651399532616) (lf 12416606359) (lf 12416606359)) (node (lf 1794139) (lf 134702523547656) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 675614717875765256) (lf 3195157) (lf 3195157))) (node (node (lf 1677910025) (lf 774704900767711256) (lf 8191327255104513048646) (lf 1677910025)) (node (lf 6644392003) (lf 1035922479140929580) (lf 6644392003) (lf 6644392003)) (node (lf 130307497435301) (lf 1130534358286712852) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 6051207673089068548108) (lf 3408193) (lf 3408193))) (node (node (lf 237593) (lf 1026937269984591896) (lf 237593) (lf 237593)) (node (lf 57730333745161) (lf 1144050653250650170) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911023) (lf 1130500274633703462) (lf 16040911023) (lf 16040911023)) (node (lf 3342703) (lf 6494019607249497178132) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 15301927012) (lf 7453250307880231714852) (lf 1368199)) (node (lf 8707655931444491223180) (lf 9371927859933582409756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530437) (lf 139646433312844) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 972886379418288198) (lf 1941725) (lf 1941725))) (node (node (lf 9731940489) (lf 7114162187) (lf 909823888732012592) (lf 9731940489)) (node (lf 1107989974287171734) (lf 14630469718) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9224362949183415074970) (lf 1103463281961631756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 6494019600652427411464) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 704536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111478853827) (lf 1144008871808679980) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526567) (lf 1130517865746268182) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 7453223273088327909388) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 1144040757645852696) (lf 11476967587) (lf 11476967587)) (node (lf 972891882211803272) (lf 9371900858127027437632) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1007715) (lf 1130500274902138922) (lf 1007715) (lf 1007715)) (node (lf 3375485) (lf 7674737328758622568468) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 9060171800) (lf 7453250300183650320406) (lf 1106053)) (node (lf 125355869642884) (lf 774704904928591900) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928551710733) (lf 1035937872303718472) (lf 59928551710733) (lf 59928551710733)) (node (lf 1859763) (lf 1103500667773452336) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 9328754746) (lf 891802893152731172) (lf 1269899)) (node (lf 12819226795) (lf 13422362682) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 1117018059967332438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 1130534362850115672) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 136348770959446) (lf 972891881070067792) (lf 12013756563)) (node (lf 69823216705567) (lf 864785690750566444) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943790238) (lf 1103496267310956556) (lf 139652943790238) (lf 139652943790238)) (node (lf 3440941) (lf 891787499989942280) (lf 3440941) (lf 3440941))) (node (node (lf 121506572181645) (lf 7114014744) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 119852807847994) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801099) (lf 1130517866014703642) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 101164465848332) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 9329000472) (lf 8781559988681230073878) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9371810766343270563868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9150566955237920948296) (lf 7449862223) (lf 7449862223)) (node (lf 17114783975) (lf 134705074077790) (lf 17114783975) (lf 17114783975))) (node (node (lf 385041) (lf 139647037456442) (lf 8191327237512327004198) (lf 385041)) (node (lf 12953460881) (lf 126456722931776) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865689) (lf 1117019159479009382) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 7305577260705321746440) (lf 3178765) (lf 3178765))) (node (node (lf 116558702747780) (lf 1144039658134208523) (lf 909834883848290372) (lf 116558702747780)) (node (lf 106115691389105) (lf 9371810775139363586092) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 134702523645972) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 6272559594774731063308) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 1117002666804314136) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745223) (lf 1026940568519524410) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676909) (lf 1130511269615927332) (lf 15906676909) (lf 15906676909)) (node (lf 3178857) (lf 6125012668180596998164) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221601413) (lf 11543085063) (lf 7453376403172240179226) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 954848890023739420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295916739) (lf 136347495612492) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 1130534361105285182) (lf 1007707) (lf 1007707))) (node (node (lf 783713206245867654) (lf 1144019867529101376) (lf 7674755355251759988778) (lf 783713206245867654)) (node (lf 12416508055) (lf 15301640268) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844703002698) (lf 1130511267736879112) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227927) (lf 7674539163777948139528) (lf 3227927) (lf 3227927))) (node (node (lf 5972893717) (lf 85767678558232) (lf 8191291228506517274698) (lf 5972893717)) (node (lf 15235326147) (lf 954857686116761644) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 1130496975025029142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195205) (lf 7453160222693544607756) (lf 3195205) (lf 3195205))) (node (node (lf 532505) (lf 1144030862041055256) (lf 532505) (lf 532505)) (node (lf 110514274869385) (lf 900825485704495168) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960177) (lf 1130512369261789222) (lf 16040960177) (lf 16040960177)) (node (lf 3424627) (lf 7969786154746709934100) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79791760533807327459983364) (lf 1138794) (lf 765702103586127908) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 1116978477548781596) (lf 1433647) (lf 1433647)) (node (lf 121510599237829) (lf 1035944469373567060) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 1103512763877933126) (lf 2089087) (lf 2089087))) (node (node (lf 14026940553) (lf 139647037456460) (lf 972881985465417790) (lf 14026940553)) (node (lf 34638576115755) (lf 16643981398) (lf 34638576115755) (lf 34638576115755)) (node (lf 121510666338460) (lf 1103466580496564236) (lf 121510666338460) (lf 121510666338460)) (node (lf 3178789) (lf 909828288926007304) (lf 3178789) (lf 3178789))) (node (node (lf 120407194820755) (lf 868376) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111478853765) (lf 105558888153146) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 134700241584150) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 7453232280287582666764) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 94568469331996) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1144019866924793920) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1130512369530224682) (lf 811059) (lf 811059)) (node (lf 3473789) (lf 7969903248337021779988) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 8191327227616722354196) (lf 155653)) (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 8486529200181396406336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 1130525563669954602) (lf 2007267) (lf 2007267))) (node (node (lf 900799099506311300) (lf 17046790270) (lf 792723701350400036) (lf 900799099506311300)) (node (lf 3154468903) (lf 109962706092076) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406036) (lf 9371927890719907987540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 134703731245130) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 116555346771979) (lf 999906881764573252) (lf 1812111379)) (node (lf 11585104751532957909018) (lf 139652607492186) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8523604055) (lf 1130494775330652172) (lf 8523604055) (lf 8523604055)) (node (lf 3260711) (lf 7453340364479616499720) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 900814488306286616) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026930679425286276) (lf 1116998268757737530) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108012517094375590) (lf 1130494776270176282) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 7674611223571009454092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 9328754712) (lf 101165136936982) (lf 1138823)) (node (lf 1324114368627269638) (lf 1026906483658801180) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12249124496039062568972) (lf 8043735289215570313288) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007253) (lf 1130534360165761072) (lf 2007253) (lf 2007253))) (node (node (lf 80999653353768227677749252) (lf 119855827861562) (lf 7453250308979743342630) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 15301640250) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 1144050653250650198) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293443) (lf 138004682096744) (lf 3293443) (lf 3293443))) (node (node (lf 46731190542357) (lf 119853881704455) (lf 1071978769453793374) (lf 46731190542357)) (node (lf 12953575599) (lf 1035922479140782124) (lf 12953575599) (lf 12953575599)) (node (lf 778321) (lf 137998105378828) (lf 778321) (lf 778321)) (node (lf 3244337) (lf 8781559980984648679432) (lf 3244337) (lf 3244337))) (node (node (lf 8117414155484147122316) (lf 981890277923356696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035937878814244998) (lf 139646433067066) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288167125515646877738) (lf 1130534358689366042) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 891789699013197836) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 10470121500) (lf 7453223280784909303834) (lf 1409392645)) (node (lf 95669055742090) (lf 8486403079600620503068) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448785) (lf 1035937872572366920) (lf 5436448785) (lf 5436448785)) (node (lf 1693419988264484952) (lf 1103489673596534846) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 647215) (lf 105558217064459) (lf 7305703380186586021930) (lf 647215)) (node (lf 1466515) (lf 116561655005256) (lf 1466515) (lf 1466515)) (node (lf 136903762026697) (lf 1130484879457419272) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 666607518621007880) (lf 3162383) (lf 3162383))) (node (node (lf 10256777031044749778950) (lf 136348502524010) (lf 999906876395864132) (lf 10256777031044749778950)) (node (lf 106115624272048) (lf 8412616112101741101100) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139018789) (lf 1130514567077117972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162431) (lf 7305577262904345001996) (lf 3162431) (lf 3162431))) (node (node (lf 12819095703) (lf 125351037075480) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 125351439925306) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 1103500666968145956) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391851) (lf 7453178241490100633620) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 1138746) (lf 8191264180520473935898) (lf 1105927)) (node (lf 95119232770189) (lf 1035913683047989276) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 1035953265466703948) (lf 1744981) (lf 1744981)) (node (lf 25502367852) (lf 1103503967650562116) (lf 25502367852) (lf 25502367852))) (node (node (lf 5435957261) (lf 1117002668079775816) (lf 972878686393663536) (lf 5435957261)) (node (lf 12013854871) (lf 14227783764) (lf 12013854871) (lf 12013854871)) (node (lf 122610379350171) (lf 1103500665089097736) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 7305649318299359805448) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 1144000075715018776) (lf 999917871512141912) (lf 32437539397651)) (node (lf 15235375299) (lf 981879283881033772) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130507970141470742) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293511) (lf 7231817308207136849932) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 139646433148952) (lf 2885984291) (lf 2885984291)) (node (lf 114912455598217) (lf 1035933474257207360) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857723101360) (lf 1103500667102363686) (lf 130857723101360) (lf 130857723101360)) (node (lf 3424633) (lf 101165002719252) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 9060401163) (lf 6493992586751244533782) (lf 155659)) (node (lf 125905692565667) (lf 126454307012636) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860392116362) (lf 9371981922920320254016) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023651) (lf 138001058758704) (lf 2023651) (lf 2023651))) (node (node (lf 109960827576452) (lf 94567328743468) (lf 101166076461092) (lf 109960827576452)) (node (lf 7449468967) (lf 119858310889516) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1117009263874359380) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388959) (lf 1103500669920936016) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10134659219) (lf 1144030862645379156) (lf 972886383511928902) (lf 10134659219)) (node (lf 12953559197) (lf 139653278580836) (lf 12953559197) (lf 12953559197)) (node (lf 69825364451415) (lf 138001058463756) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 7969876220142187741192) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 94565113888792) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630151028807) (lf 109956934729786) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 138001058578458) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 7305703363693911605260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 119855827861528) (lf 7453376400973216923670) (lf 1204363)) (node (lf 1035923583015338118) (lf 7379562406379015110684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6376005711) (lf 9150539933640156676168) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 134703731900490) (lf 8121147479) (lf 8121147479))) (node (node (lf 95118293082253) (lf 126450682773515) (lf 7453340380972290916390) (lf 95118293082253)) (node (lf 1369129474381430800) (lf 17046683706) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5973401625) (lf 1035947768177016922) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 6272523563778688778248) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 1117012562409111563) (lf 7969903271426765963326) (lf 117108525670547)) (node (lf 140200686117023) (lf 7379562415175108132908) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913040483) (lf 1130485979774369812) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 8191327221019652587528) (lf 3375413) (lf 3375413))) (node (node (lf 253975) (lf 1144019866924613656) (lf 253975) (lf 253975)) (node (lf 44535120453701) (lf 1035944469373550650) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 1103478676735262756) (lf 7315742797) (lf 7315742797)) (node (lf 3375461) (lf 972854492306014220) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630814725) (lf 864776899422322716) (lf 909828290133966874) (lf 4630814725)) (node (lf 26941055131685) (lf 85767678951452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1144024264971468872) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 1130514569895690302) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302673) (lf 981890280943468608) (lf 909828291207708714) (lf 1302673)) (node (lf 20669825044) (lf 126457259802696) (lf 20669825044) (lf 20669825044)) (node (lf 136354006204616) (lf 1130494775062216712) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 7674521149379438624776) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 1144050653250650123) (lf 7969930297422576746566) (lf 1677910037)) (node (lf 5033730115) (lf 954857684640301100) (lf 5033730115) (lf 5033730115)) (node (lf 13134550210374361710628) (lf 1130525562193559572) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309887) (lf 8191020978444014092300) (lf 3309887) (lf 3309887))) (node (node (lf 253981) (lf 139646433067032) (lf 253981) (lf 253981)) (node (lf 57730333810761) (lf 1144040757645852730) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584176538181550126) (lf 1130534359360454692) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3244399) (lf 7453223277486374420500) (lf 3244399) (lf 3244399)))) (node (node (node (lf 581639) (lf 13422878792) (lf 7453232293481722200100) (lf 581639)) (node (lf 130304007577741) (lf 8486484144393913319452) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 126450951569484) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 1130514570432561222) (lf 2007277) (lf 2007277))) (node (node (lf 401425) (lf 119856096297036) (lf 7453376415266868084784) (lf 401425)) (node (lf 1107989974287270054) (lf 14227947604) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029675210) (lf 134699302060040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 738665112659066888) (lf 3391773) (lf 3391773))) (node (node (lf 50031738707987) (lf 13422362648) (lf 50031738707987) (lf 50031738707987)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 1103492969447112726) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 6272631652368769122316) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 1144034160575987736) (lf 3422904355) (lf 3422904355)) (node (lf 936859236700815496) (lf 8043735284817523802176) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974947) (lf 137999850209318) (lf 974947) (lf 974947)) (node (lf 3539321) (lf 7674728321559367811092) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 1105944) (lf 7453232285785140805654) (lf 548883)) (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921869) (lf 954873077803089992) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 909823890007081008) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 1116987273641295883) (lf 7674728330355460833316) (lf 352267)) (node (lf 12819243183) (lf 136350985551916) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 119853881704534) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148555360443547838) (lf 1130534362313244752) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10403111059) (lf 126452897726550) (lf 972888582535184458) (lf 10403111059)) (node (lf 35738356244527) (lf 16643981418) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202699612319) (lf 1103492968776024076) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326251) (lf 7674737322161552801800) (lf 3326251) (lf 3326251))) (node (node (lf 103914386186389) (lf 5100748824) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 1117002666804314170) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621361843598311496) (lf 1130512368456482842) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3359067) (lf 909828289194442764) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 7969903249436533407766) (lf 1597587)) (node (lf 58827831894059) (lf 8486367050803601473564) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1117002666804428872) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 134704671424600) (lf 17114800375) (lf 17114800375))) (node (node (lf 774704907479523466) (lf 136348502523962) (lf 7969903258232626429990) (lf 774704907479523466)) (node (lf 106114751766673) (lf 12885606464) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901717) (lf 9372063002007264231514) (lf 8120901717) (lf 8120901717)) (node (lf 3260681) (lf 7674476113383164837896) (lf 3260681) (lf 3260681))) (node (node (lf 116558702747794) (lf 125351439925259) (lf 7969885260326791331908) (lf 116558702747794)) (node (lf 1581121) (lf 8486367059599694495788) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130494775867523092) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 5682263784414951669772) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 1026930672914726936) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852103) (lf 119852807929914) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 1103486373316771876) (lf 7315497005) (lf 7315497005)) (node (lf 3506533) (lf 7969669061156398088212) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221568645) (lf 981870490002604060) (lf 7453340374375221149722) (lf 13221568645)) (node (lf 59926403964965) (lf 1116978477548535836) (lf 59926403964965) (lf 59926403964965)) (node (lf 5839151171) (lf 116555346772044) (lf 5839151171) (lf 5839151171)) (node (lf 2056315) (lf 1130525565012131902) (lf 2056315) (lf 2056315))) (node (node (lf 1302663) (lf 1116998268757737479) (lf 7453340383171314171946) (lf 1302663)) (node (lf 12819308711) (lf 14227767372) (lf 12819308711) (lf 12819308711)) (node (lf 52232909905995) (lf 138001058430984) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277077) (lf 7231817306008113594376) (lf 3277077) (lf 3277077))) (node (node (lf 5972893719) (lf 864776894657298456) (lf 972886378143219782) (lf 5972893719)) (node (lf 13356277955) (lf 94565114150956) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 1130488178931875862) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440961) (lf 6272568601973985820684) (lf 3440961) (lf 3440961))) (node (node (lf 532509) (lf 1035944469373550616) (lf 532509) (lf 532509)) (node (lf 99135754527527676485877828) (lf 900825483691229248) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 17114718383) (lf 1130507971215212582) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 7453250299084138692628) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 15301640203) (lf 7674611236765148987428) (lf 1630343)) (node (lf 8707709976289488486540) (lf 1026906484061798428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530389) (lf 1144050653250650188) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941693) (lf 1130525565549002822) (lf 1941693) (lf 1941693))) (node (node (lf 11879456909) (lf 9329000524) (lf 972874283515314224) (lf 11879456909)) (node (lf 1107989973884518550) (lf 15301640278) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853205) (lf 666609718919331852) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 7453250292487068925960) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 14630469656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 9372062976718496792620) (lf 125907571876035) (lf 125907571876035)) (node (lf 127008828350631) (lf 1103500666028621846) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7674584201973245181964) (lf 3391821) (lf 3391821))) (node (node (lf 12013838499) (lf 136347495776280) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 981890277923536960) (lf 1663051) (lf 1663051)) (node (lf 1007699) (lf 138001058709546) (lf 1007699) (lf 1007699)) (node (lf 3391869) (lf 8191246162823429537812) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 9328607256) (lf 7453277321781414592534) (lf 1138821)) (node (lf 1368103) (lf 864776894657544220) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 109958276939848) (lf 59928820162629) (lf 59928820162629)) (node (lf 1728691) (lf 1103503966308384816) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 116553870163979) (lf 7969903257133114802212) (lf 1400971)) (node (lf 16040452267) (lf 622650) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 1144039658134208598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 134705073422430) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 139647037456470) (lf 114361558171728) (lf 14161240211)) (node (lf 11732417495893935505438) (lf 94563100737580) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 17047478430) (lf 1130517865075179532) (lf 17047478430) (lf 17047478430)) (node (lf 3457325) (lf 7674755336560062316552) (lf 3457325) (lf 3457325))) (node (node (lf 846763051944411276) (lf 136347495383064) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821735768159698950) (lf 125351037075514) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 1103500666297057306) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539291) (lf 7453340366678639755276) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 136348502523928) (lf 936831192845123606) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 900805692481929244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1712209) (lf 9371927884122838220872) (lf 1712209) (lf 1712209)) (node (lf 2089207) (lf 138003608961118) (lf 2089207) (lf 2089207))) (node (node (lf 647185) (lf 139646432919563) (lf 972868785957175334) (lf 647185)) (node (lf 864788446912544912) (lf 12885770304) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901705) (lf 1144040757645885542) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 7453151213295266594824) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 126450951569419) (lf 7969930296323065118788) (lf 1237015)) (node (lf 106115557171377) (lf 900814488574951468) (lf 106115557171377) (lf 106115557171377)) (node (lf 1035953273856082082) (lf 138001058529300) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440955) (lf 6493920523659648335884) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 1144024264971190296) (lf 6375858207) (lf 6375858207)) (node (lf 48933166964745) (lf 1035947767908483130) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 1103490771363348516) (lf 1957999) (lf 1957999)) (node (lf 3228009) (lf 6272586620770541846548) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074183301) (lf 11543830572) (lf 7674737332057157451802) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 9150539909450900865052) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 139646433149004) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 1103490773510832196) (lf 1007675) (lf 1007675))) (node (node (lf 1187857) (lf 1144019866924613643) (lf 7969903260431649685546) (lf 1187857)) (node (lf 16577405095) (lf 15435874380) (lf 16577405095) (lf 16577405095)) (node (lf 12765696389844703002650) (lf 1130512367248523272) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277079) (lf 693629116385280008) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 1026906483658555416) (lf 936859780147445834) (lf 48929945329673)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820014244) (lf 1103478675795738646) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162439) (lf 7674521151578461880332) (lf 3162439) (lf 3162439))) (node (node (lf 532497) (lf 119852807929880) (lf 532497) (lf 532497)) (node (lf 119311039013063) (lf 9150485886046581620800) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040730801) (lf 1103492970520854566) (lf 16040730801) (lf 16040730801)) (node (lf 3473779) (lf 855785094202769428) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9740205138888510980100) (lf 16644104312) (lf 828759099465662500) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 1144000075715657756) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237781) (lf 116555346788436) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826975227999) (lf 1130534361642156102) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14027202705) (lf 139646433067019) (lf 999903583229689918) (lf 14027202705)) (node (lf 34638576115739) (lf 17046683734) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130488178260787212) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 936849886690279432) (lf 3227941) (lf 3227941))) (node (node (lf 711654513434574986) (lf 16643981336) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571875973) (lf 981890277923356730) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 137998776467478) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 7674593209172499939340) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 10469457948) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 8412697187890150195264) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 1103492970789290026) (lf 679987) (lf 679987)) (node (lf 3506557) (lf 8191264177221939052564) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 972858890352525332) (lf 286725)) (node (lf 6778298403) (lf 10469687324) (lf 6778298403) (lf 6778298403)) (node (lf 119860392116362) (lf 1026926275271098432) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007251) (lf 134701583761450) (lf 2007251) (lf 2007251))) (node (node (lf 900799099506311300) (lf 94561892663307) (lf 909828290805055524) (lf 900799099506311300)) (node (lf 4228243499) (lf 11543347244) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 1026937270387376212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14093884496544902529086) (lf 138002266128458) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 116557561544788) (lf 107764488405060) (lf 1812127763)) (node (lf 11585104751532957843482) (lf 126459138850916) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6376054815) (lf 1130496974353940492) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 7305793433487435923464) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 94563100622872) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 1144019866924613690) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720617126) (lf 1130496975293464602) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 7969759128750899150860) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 116557292929048) (lf 7453340372176197894166) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1035913683047759900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124497688531337228) (lf 8412670170690432434248) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023543) (lf 138001461477438) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 119852807700491) (lf 7453277330577507614758) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 15435874362) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603545) (lf 8486529214475047567450) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 5460866824533992112136) (lf 3318163) (lf 3318163))) (node (node (lf 5704458261) (lf 119855827992666) (lf 130854232637544) (lf 5704458261)) (node (lf 12953575583) (lf 94565114003500) (lf 12953575583) (lf 12953575583)) (node (lf 729169) (lf 1103512759985618956) (lf 729169) (lf 729169)) (node (lf 3260721) (lf 7969930263337716285448) (lf 3260721) (lf 3260721))) (node (node (lf 990895282651824268) (lf 1026926274868150296) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 126457260597382) (lf 116554004594746) (lf 126457260597382) (lf 126457260597382)) (node (lf 109412288176132714901618730) (lf 1103473179177041956) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 7674755338759085572108) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 774704907143184412) (lf 7453232287984164061210) (lf 2483134469)) (node (lf 94569476931722) (lf 900805694495195164) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396576851988690042896) (lf 9150620998433449492552) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307161192) (lf 1130511271360757822) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 81605370723245044590002182) (lf 954868683179196480) (lf 7453277332776530870314) (lf 81605370723245044590002182)) (node (lf 20669939748) (lf 13422477384) (lf 20669939748) (lf 20669939748)) (node (lf 136354006204616) (lf 1130485978969063432) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211535) (lf 828744803935240200) (lf 3211535) (lf 3211535))) (node (node (lf 10256777031044682629126) (lf 136347495776267) (lf 7674755370644922777670) (lf 10256777031044682629126)) (node (lf 106115490054320) (lf 900814490588217388) (lf 106115490054320) (lf 106115490054320)) (node (lf 59930162274341) (lf 1103496267847827476) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211583) (lf 7453151215494289850380) (lf 3211583) (lf 3211583))) (node (node (lf 14966579351) (lf 126450682920984) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745221) (lf 1144039658134208570) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438291535) (lf 1130525563267301412) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441003) (lf 7969687075554907602964) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 12886007872) (lf 909811794104107034) (lf 73735)) (node (lf 103915728511141) (lf 85769021210652) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 125351439925324) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 1130525565414785092) (lf 2056429) (lf 2056429))) (node (node (lf 139273) (lf 1144024265575612488) (lf 101166881767472) (lf 139273)) (node (lf 12819161239) (lf 119860995244116) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066955) (lf 972852294557827080) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 7453223270889304653832) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 11543085080) (lf 1071978764487688286) (lf 50029725442067)) (node (lf 1613893) (lf 9150566939844758159404) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1103489670912180246) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 7305604284502109274124) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 1026940568519524376) (lf 2886000675) (lf 2886000675)) (node (lf 119310502109321) (lf 105560230428736) (lf 119310502109321) (lf 119310502109321)) (node (lf 15973613744) (lf 1130522264866586662) (lf 15973613744) (lf 15973613744)) (node (lf 3449251) (lf 1071957876316946452) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 85770966892568) (lf 7231862349700968775702) (lf 286731)) (node (lf 125905692565637) (lf 10469851164) (lf 125905692565637) (lf 125905692565637)) (node (lf 119860392116362) (lf 1116998268758081600) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023635) (lf 1130507971886301232) (lf 2023635) (lf 2023635))) (node (node (lf 1138699) (lf 981879286095626284) (lf 1071957877390688292) (lf 1138699)) (node (lf 7449600047) (lf 125355869110316) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1144030862041235540) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 972891876976427088) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403094675) (lf 119855827861590) (lf 999907981276201030) (lf 10403094675)) (node (lf 12684992669) (lf 15435907174) (lf 12684992669) (lf 12684992669)) (node (lf 69825364451407) (lf 1130507969470382092) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 8191237149027105013768) (lf 3244331) (lf 3244331))) (node (node (lf 1946329101) (lf 1116987273641295896) (lf 1946329101) (lf 1946329101)) (node (lf 56630687899719) (lf 981894675969933370) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 1130507970409906202) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 7453277316283856453644) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 119856096296984) (lf 7674737329858134196246) (lf 1335435)) (node (lf 1400875) (lf 864776895462899740) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 981894675970048072) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 138002266783818) (lf 8523800679) (lf 8523800679))) (node (node (lf 6346382602072256233604) (lf 7114014727) (lf 7453376409769309945894) (lf 6346382602072256233604)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 9371981937213971415130) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 6493884492663606050824) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 1117012563684425818) (lf 8191264200311683235902) (lf 117108525670533)) (node (lf 17114325167) (lf 864785691555921964) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 1130488178797658132) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 972852293282758664) (lf 3391797) (lf 3391797))) (node (node (lf 516127) (lf 109956263641112) (lf 516127) (lf 516127)) (node (lf 48933166964805) (lf 116555346772026) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 1130500274499485732) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 828744804740546580) (lf 3391845) (lf 3391845)))) (node (node (node (lf 9463472261) (lf 954848892238331932) (lf 972878684917268506) (lf 9463472261)) (node (lf 26941055131661) (lf 981870486714155036) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 9372062992111659581512) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 1130517868430622782) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433745) (lf 1026926277217255488) (lf 972878685991010346) (lf 1433745)) (node (lf 12819308723) (lf 13422641224) (lf 12819308723) (lf 12819308723)) (node (lf 16644776136) (lf 1130496974085505032) (lf 16644776136) (lf 16644776136)) (node (lf 3326223) (lf 7969669054559328321544) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 1144050654123114616) (lf 8191291226307494019142) (lf 13745439023113)) (node (lf 5033746499) (lf 981879282807177260) (lf 5033746499) (lf 5033746499)) (node (lf 13134568224772871192612) (lf 134700107366420) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3350935) (lf 666609717644263436) (lf 3350935) (lf 3350935))) (node (node (lf 253977) (lf 116554004594712) (lf 253977) (lf 253977)) (node (lf 48933703852041) (lf 136347495776314) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361574202983892762670) (lf 1103475378334548006) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3285391) (lf 7969732111551181389844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 14228217940) (lf 828755800930730020) (lf 1122439)) (node (lf 6936768500368374268044) (lf 981870487788011548) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531270608053633044) (lf 1144040757645852748) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 1130517868967493702) (lf 2007261) (lf 2007261))) (node (node (lf 663569) (lf 125351037075467) (lf 7674755358550294872112) (lf 663569)) (node (lf 1107989974287270038) (lf 136353669906516) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956933029675162) (lf 137997836943368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 7453232278088559411208) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 622616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 9371981911925203976236) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 909809596355919894) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 828752500785184780) (lf 3195211) (lf 3195211))) (node (node (lf 6644129827) (lf 125351439925272) (lf 6644129827) (lf 6644129827)) (node (lf 972888033719779464) (lf 954868681233039424) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974931) (lf 1103512761730449446) (lf 974931) (lf 974931)) (node (lf 3187075) (lf 7969876226739257507860) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 196619) (lf 8191102048734865047574) (lf 548899)) (node (lf 125355399856260) (lf 774704902915325980) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710789) (lf 109956934762568) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056371) (lf 1130514568956166192) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 105562176487482) (lf 8191237164420267802660) (lf 614411)) (node (lf 16040468655) (lf 139649520484396) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 1117012562409111638) (lf 65427317907527) (lf 65427317907527)) (node (lf 1148555359906676926) (lf 1103503968992739416) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 7114244107) (lf 999910180299456586) (lf 12013723795)) (node (lf 69823350956091) (lf 17046683754) (lf 69823350956091) (lf 69823350956091)) (node (lf 17047478490) (lf 909804098797781004) (lf 17047478490) (lf 17047478490)) (node (lf 3375405) (lf 7969885227341442498568) (lf 3375405) (lf 3375405))) (node (node (lf 103914386186381) (lf 5771837464) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217785703672605851654) (lf 116553870311482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 1103492969715548186) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 972878683977744396) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 9060565016) (lf 8191264178321450680342) (lf 1597603)) (node (lf 58827831861283) (lf 864776897476165660) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1144024264971305032) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 118759604838488) (lf 16712130791) (lf 16712130791))) (node (node (lf 774704907278172292) (lf 136347495383051) (lf 8191264187117543702566) (lf 774704907278172292)) (node (lf 12953460909) (lf 119859653066816) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 1117018059967381604) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 5682263782215928414216) (lf 3293449) (lf 3293449))) (node (node (lf 116558232961156) (lf 1117018059967332363) (lf 891820485338775620) (lf 116558232961156)) (node (lf 4362592305) (lf 864785693569187884) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 1130496974890811412) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 6051198665889813790732) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 1035937872303685656) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 7114244154) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 1130507971080994852) (lf 1941733) (lf 1941733)) (node (lf 3539301) (lf 8191029990041315360788) (lf 3539301) (lf 3539301)))) (node (node (node (lf 10000375941) (lf 85771235967004) (lf 7674728324857902694426) (lf 10000375941)) (node (lf 59926403964941) (lf 1144000075715411996) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151123) (lf 1117009263874179148) (lf 5839151123) (lf 5839151123)) (node (lf 1040507) (lf 134702925938750) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 1116998269764829248) (lf 7453367404769078444074) (lf 1433735)) (node (lf 12819308695) (lf 704588) (lf 12819308695) (lf 12819308695)) (node (lf 52232909840411) (lf 1130507969201946632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 7305604282303086018568) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 900805692213133336) (lf 999907975907491910) (lf 48929945346057)) (node (lf 13624713411) (lf 1116987273641558060) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260004) (lf 1130493676490096662) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522881) (lf 6493929530858903093260) (lf 3522881) (lf 3522881))) (node (node (lf 4362280977) (lf 116555346771992) (lf 4362280977) (lf 4362280977)) (node (lf 114912455614661) (lf 8043681241621995257920) (lf 114912455614661) (lf 114912455614661)) (node (lf 139654017630382) (lf 1130511269750145062) (lf 139654017630382) (lf 139654017630382)) (node (lf 3359091) (lf 7969759133148945661972) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122313) (lf 15436144742) (lf 7969759141945038684196) (lf 1122313)) (node (lf 8707709974640019669132) (lf 1035913683316555804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510330785989) (lf 981901273039814740) (lf 121510330785989) (lf 121510330785989)) (node (lf 1810621) (lf 134703462809670) (lf 1810621) (lf 1810621))) (node (node (lf 14026940557) (lf 136347495530507) (lf 999895881279586352) (lf 14026940557)) (node (lf 16711688377) (lf 15435874390) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 1130484879725854732) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 7453277314084833198088) (lf 3244321) (lf 3244321))) (node (node (lf 120407194837147) (lf 15301640216) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377182403) (lf 900825483422728250) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941383) (lf 1130522263792844822) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 7969732107153134878732) (lf 3457357) (lf 3457357))) (node (node (lf 15235063971) (lf 139646433312792) (lf 15235063971) (lf 15235063971)) (node (lf 50032947060803) (lf 1026926274868330560) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007667) (lf 1130507971483648042) (lf 1007667) (lf 1007667)) (node (lf 3416479) (lf 891794097059708948) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 105562176487448) (lf 909828289865531414) (lf 1204357)) (node (lf 1324083581831888902) (lf 85767007715356) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535388872717) (lf 1117002666804346952) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 1130525564072607792) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 116557561364538) (lf 936838889426518052) (lf 1663115)) (node (lf 12819226791) (lf 14227767354) (lf 12819226791) (lf 12819226791)) (node (lf 103367511405016791359471638) (lf 1117019159478976598) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3219847) (lf 138003608305758) (lf 3219847) (lf 3219847))) (node (node (lf 7748434236364146507923) (lf 1026940568519524363) (lf 999917876880851032) (lf 7748434236364146507923)) (node (lf 96114251527134608856825886) (lf 954857684640153644) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 139652943790238) (lf 1103503963892465676) (lf 139652943790238) (lf 139652943790238)) (node (lf 3506477) (lf 7969903241739952013320) (lf 3506477) (lf 3506477))) (node (node (lf 990878240020267148) (lf 139646432919576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520195) (lf 126450682921018) (lf 127007083520195) (lf 127007083520195)) (node (lf 58830516477995) (lf 1130525562596212762) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277151) (lf 7674701295563557027852) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1409359877) (lf 136347495104523) (lf 8191327228716233981974) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 900805693153017884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465229) (lf 8486529204579442917448) (lf 5436465229) (lf 5436465229)) (node (lf 2023655) (lf 16443179112) (lf 2023655) (lf 2023655))) (node (node (lf 385035) (lf 139647305891898) (lf 999890383721447462) (lf 385035)) (node (lf 1466419) (lf 136352327729216) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 9372063008604333998182) (lf 5973286937) (lf 5973286937)) (node (lf 3244301) (lf 7674512142180183867400) (lf 3244301) (lf 3244301))) (node (node (lf 47830433718291) (lf 1117019160485757030) (lf 8191291225207982391364) (lf 47830433718291)) (node (lf 869299194305118384) (lf 7822320301741961707564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1130507970007253012) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 828743704692031500) (lf 3473723) (lf 3473723))) (node (node (lf 10671579287) (lf 116553870311448) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 119853881704506) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1130512369127571492) (lf 69826438324327) (lf 69826438324327)) (node (lf 3309929) (lf 828747003763834900) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 11543085067) (lf 891797395594592282) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 9371900838335818137628) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698569923) (lf 1026940568519524428) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 1130514570298343492) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 954873081494143048) (lf 8191264189316566958122) (lf 1140957193)) (node (lf 16577405079) (lf 868428) (lf 16577405079) (lf 16577405079)) (node (lf 12765696389844702937114) (lf 1103492968507588616) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293463) (lf 6272631650169745866760) (lf 3293463) (lf 3293463))) (node (node (lf 5972893705) (lf 1035913683047514136) (lf 8781650089261079969866) (lf 5972893705)) (node (lf 14161600707) (lf 1116987273641639980) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 1130500273559961622) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 6125012663782550487052) (lf 3211591) (lf 3211591))) (node (node (lf 10625612833327407104016) (lf 125351037157400) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 114912455614601) (lf 954868679756578880) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906513073) (lf 909818392448942118) (lf 15906513073) (lf 15906513073)) (node (lf 3252619) (lf 909828289731313684) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143287027277830) (lf 16644137080) (lf 7305703376888051138596) (lf 9740205143287027277830)) (node (lf 3288719399) (lf 9372062967922403770396) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 1117009263874195540) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 1130517869235929162) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 936845489248239752) (lf 116557292945492) (lf 104465953521726) (lf 936845489248239752)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087639) (lf 1103472078054785036) (lf 6376087639) (lf 6376087639)) (node (lf 3162407) (lf 972878683709308936) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 17046683672) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377182341) (lf 1026926274868150330) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 1130534358420930582) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 828755799320117260) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 105563585773596) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 981890278997311552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651140118577370775602) (lf 1130514568553513002) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3539325) (lf 8781559987581718446100) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p39890 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c2901c6a3053e37c434f823704d238941328e0b03ce09f49279202a4af1a7c02c82b5010548fe15391bf043d1b663f786fe8d471a7c11b82691c4a09947058059056a19ac32f8333068e1a8c8d08cf08d3f1a7c068923e8d3f34a411b922301c2024433586690cce498c7058277247e07240e281c11d4235fc6d281a303161a7c0a9814d24cd1a7e0838069243a48cc32f9257018e050436c869f0dca05c40b78503046a29f291fc23724460a5432f923ea4cf354c678805d239548fe91f8332a4cb1fc437252639a5208dc91180e124660a54048824b0cc2197c13082491b9a00cc01b804724a236940c580a50d761a6c3719263066607240e2840f1d4235fc745810709ae05c2931c237247e488e335866704ea09e404e829b24c10ad611b866b0cce197c06480cd019e0ccc15a922304ea09e4930c1f30491488e11b80cd0cbe033c19982b51c4a0cd4064824b0cd6198407b80f308163a541a38cf11d1648cc16a8067012e37c413f92228ebb1fbc3ae525f8dca390e3f886c6846f08dc7215257820e01a492b5239a4721b3242bc66b0cd2026404d81a310ae08cc425525d83be031c91286f2a4b7198492ac09b03014886910818b013234a2926c6170c1601c403982f0846f086c705865f046e0094013806f0196035406b920919e20ccc6d2833b24421a8c71242378cbe493411b8e2506760ccc925c0cd057908de10d8e0b046e09346e6824f1a52016404c827d249a1984919925519e21a8c0c380af019a060416b82d51b4a35fc6f8810703ce492a351c06701da48cc13e80950d4607240e281c11d4235fc6d2921d02a6496608380c724af1b1c364869f0d421b9436d817109fe050a351c27d0cbe0ccc16b83351afe054c351525580b2494e0798082a4a3070490446a381da48cc0ef86f90d461c9c156524d819e086c7058237052a38941268dcd049e34a414f8df103ce09ec06c82d7249a35fa927c06b043e1bfc34d86af01d248cc9258153000a01e2926c059042200cc9048da50366041c925808319e1492e03581530282087c924c6dd0f9e1c12923c14100f2491636b92438fde1aba369c7f10da548fe19d8e428437027410d523b813e103a91cc21f242f1a9c3834b4389ae48e211bc6610cbe2a5c54682370392485c750423795262a04430821b1c1608d411b8b43151e16ac297885b10ba217c3308a8d0cbe2a5c919831324760ccc067829f052a37c4712821f0e061a84364923f018e038c0748d2919e249060278082a47f195490e83fb0d16168491ec8050f8b1fdc3e2523b9c860cd45498a8110c2086c705823510b6217c3308a8d24660cec71280ed24520fec91cc40b1d1548de38380c70d4e1b32915c6612455086e14d82448427084c010821aa46b0f9c90a5233835219840d581ad1b4a35fc918c09b245548be0f3821ea45b147c7505203a40635fa915c115030948a61539227818e1c84912c7ef0d89488e33080f1054e1c8434d86c5018e10a4215921aa443061c0c4818b1aa634a490fc057015d487633084370866486e73e91c71d15486654b8a8d242f1434545521580de0222909c47f026d48461a383329d3745d43224b439d36199c33086130c06155c2aa92110bc20f8c2038b43168e3a2c1fc8b3ca423199c2f0806124223a94309860b077e39f48cd92050b0148468ca8cf0a33301d48cc520f8046483601b8210a41701548ca46ad90021ab43f9c7f30cc93a6e9018e9aa4131984903c09b03093a6e74d8d7f0cc2197c545848f1d42072428f51778c5245da902c2d51c85480e16b8e42a403174434951eba3d61ce20fdc1fb03fa187a326c621098a1932355c6ab0fd547fe31491eca3fb0b248fdc7e30e5f1fdc39751f98d361dec22351f78c72188417b864ea3eb18cc1c7849aa3e7072428e51f1a35a00e28f7c5290f0a1fdc3d251ed8cae1a228f5c8030e5946be16487318cca46bc39851e9887a17823edc7db0bfd1e1e3f38786a3cf197c31a86928f2b200c3ca51e58cea0d0a8f1c6210c9947862ff87990fce1f6a3c7c8030f1d477e8ec861ea3bb1f9c39851db85760acc06d51d9806600d429e51d7861a19e2120c29b0481475614c8242a3a714a43f287e70f4d474631185550ce6120a8e7c44f08d5473600f80350705472e03791c981f2020a8e3c09f06ba103a8e2c10d0261470e8e18f27076e3c5a8e1d1b71e560eec78a51c1855246fe37f87ef0e4146f60668518a377071c28c47458fde1d128dcc65f061619e28dbc3cd076a3c6a000c009000a000421583b509220e540a191b58ec646ce3e786dca36319943d891af8fce1fe28d6c1f503ee187a8d5c075074146a61f48084a34f0a5c06d51a58226118a8d1d0051f6e12447fa46518c6e19428d0c06f0105194e3108652a33f01bc07c8086a33b338426b8cea880f027c1ab8406a33701d41eb919986aa0e8a8cbc06f07be0e8a8cac06f01f60f94042519387be0e828c8c66506721fd43fb8752a31f1304324518d8cb60fe42d6918b89b646263328795230f200c3f95185853a09128c1c6470a9646063f187af8fee1eba8bfc6650e3a1f543fd517d8c3a183c0df917b83820bba8bcc65b07f213828bbc6470d0e45d63f09173900620028b8c62d096219228b7c45b08ba00e28b6c64922d717c416351698cb613fc22984da87ab12a4221838f07a9) (ReplayFast.packedGroup 6 0x14460b585111b3d1ce6151865f24320ccc39c866b054a0d1a90cc7390cc2197c0e492191c7949d613e827f1ba149ce0348e051bf649cc0dd92749bb701a46678e091bf6054c1df807e90b710dc2198dda8e730a9499189670e72216c0e092512456007c16a93291ab2054c666485b8cc22a34540866b0cd206844fd816905aa3612405c10f24a11ce615293230d4203b4090885b10be19845468a810cbe2a5c2de83130caa0b0416487370e5a1d64401880b0e720c0c182827d02d64b8c287868aa43f0334068921e9a5f34bc67b818919f934be0c7818b1a5d4c8e9929319054a19ac33486030c2a4ca400f804f00a2015492881a3091203b44b3821b264627ec54481251a6d4ca6037866701064c9e07d85e8a64b0b5c10d931901da4c8c6678d5b02a6259a991c2a304fe01ac32f85d70abe47049565321835a35c297bc2c125ed4c7e0d681ab1aa94c760d481ab035a361c9158d5aa63716248e392c6a6330a94974531784764c560638e430e194c4e3f7870aa62301bc33091c71cfe03ec1ef808aa61f19846ff91c71bf54c36035828324d5498e04e829b04920784931530b83ce15b411353098fbe1c0a983cd5b1a6e333c982c14f02814c0e07480e3198548162c09204a6031bdc97fc7df0d654bf63308ce1238e3372973c06b25cd1a8616b86a0a543023c04980951b0a37440e092a08d431a8c6ac80690d3e4bf414186a11ba2027414d82450492092c019925101da06b46c2809325c51a863518d5925e61a7c14180ed0d414bee0a981de8d4301a404a81ad25fa031c36486a10db64a3c0a08153029a333469a806f00a2020c06692faa5fb198421a84391bb737848e38ddaa51f01a4063928f028d4bee330865f25f2147c6ed8de9238e37842ce8b010a1a2c5a979c101020e4bca97cc6610cbe126428f8de8a5ef0b1c8f58304a5eb200c39c52f3a4a23612978c66125df027c20552ed858e47ec32352eb813202ca933c70d24ce0aa2974c6670bc54b9e01f8078a5cb37842b68e6c8d7b1fc435e52e3a44e0aa2970c6611b0a36642b691c71b29461e2ff8665230e1f5a96fc6ad0d114b7635691fea5b74a8c74852d981ee4b5e02c80aea59b025c966806b038a4a8c70292d5836e4b4e96980c6a59b01c406e80f101d2038c7008ccf259a341a969c6c90d421c0c11252d1812a01ac0f392ad04761c04967c7f10e194b3602792cb87be0212964c06b25594b1e6f08ce1255a03a48e052c58356062c06380a725871b143f786baa58301c404292bf8cd619a4027805103491aa621a84391cd91a9e3b380c70d521b3a34dc6ff0e0e1a6c35386af0eca4a0a95ec6c9018d4aee06386c50d921a6c35086af0ec24a0e941807ca573031c1cb86c9256f1f7c3b052b58e0e1e843b252b380d601b46ed52b183c20922957c2d71c794ab60f38220a5570264954c66108154a9e30b860b05e14a961a7849907394a8e330865f0a3d4a86904829b253f00cc124529d8536092294dc661086a10e494cce17238e384a945c59d069e135c202522b813648aa69ed1c71ce91a8e351922304360b5469e8df4a4e7040408392511b0d34f634f82d5053e01cc335865f012a38341a3833305ce03340d481c90382358c939928b029a020c0288d3ca52f36548e38d98a52b01e40028140854f029415386bd24cf1fc43914e0d85aa3832908c051010534ce04f80da8d470b54699829f0d3e499c90881a9039207140e086a2a5274a3c0635291a512031a946c7df0db51a8e04c86a31c1a4a3402c8073010549ce1418d631b1a01a408380ed028249cc947c6db0fbe1b22946d2811ac64a2e66a8069050603a46c6927302a6041c944c6cb23660502908c29f0cd6197c90852878d4e1ca2942d2851b3e06ec6aa5285836606dc6bc528380120e5a940c093012a361a93fc1f100b20842699c29f0cd6197c699833324fb0b541a3527b9b0e06cc6ad52718fde1b5a699c66b0cce0a7c04c86a304e21a7c06681a9039207140e0926f012a0a2493880731b5e355c6c18dc701da10ec93d9259029a054c6998ccb00ae020a93dc099030e062405780571a6549c634f829f01321a8c9378289012a07140e481a9019a19ac333827124e2357c70f843b24f2334402780b2a4b301a492c527980d20104073815324ef01e4912c0c7244a1aba938c69f053e0264351926f038a07240d4824d05aa03b493852758932051a938c289012a49c4390869b0d8a49ce6b18e3d00d210ec063527185120aa2937c2d51be949b63e786e8a4cf19ac32f80cd242136ee6dd8ccb076636fa919c65f04662ab42df8aa6a40b197c5498a970b7e2a42351c1f904911a7e9028237a46608da15ac335247d08de6f8869f01320ad432f86a31c4a0a54933823706660cec92680da846f08dc34f82631c160a1404a806b03923a8490e926b818e1b24934c6a10e0648ba933c69f056a039c678804f23411a8e3518dcd1be2078c34f8099046e19ac33382a504e20a6c124803324a23694049926701da498a933c29b0d3e02641248029056a487406d81c91d41498e13f925780d648e691c80c68d471a7c11b826504d2382c712809504fa1a8c0d481c9038a3a846bf921d00d203b406386c90d421c0c902922f1be11a8e34f86a3030e016415a924f813202c2921d2430dfd480e0d981408d471a8c06b920324ae)) (q (ReplayFast.packedGroup 6 0x39c10e81a927c24e846c482231b064df46c38285248d088e0a980e7043a06a406c80670cbe078c9239295051a1e846d2870704454e860d493e127aa054c073806726ea1b5c3f786af2742342401e8078a7c3054c073827f248d4e86033815303524dd436e87cf0e0a1b5c3f786af01ce036432f93a1248e01e4146800700824f6c111c22327bf157c2eb53dd831602929edce0b26fa37329d0c06702a606a49ba86dd0f9e1c4438286cb0126039c06680d90cbe079c14280c7044e157c15e85d7049608ec11c93a10b820bfc0e48e5aa7b306a406c865f1b5e079c14280c7044e4a6c2af93d78bae38929e8d3d10cd619a410e81a327ab019c0a981a927aa4dd436b87ef0d5e1b743e7870502a6039c0d480d900ce197c923807904fe0a141468007008236bc111938f0abe175c70553d582a6039c10e81a901b2491c13f82851b124e3c6c352a981a24aa29e8c21d030e054c09e81a901a2019c3308d850126041c9ba86db0fbe1b9c0b893d1081637829e8c6170c16135c9d1cde903920bd210ec6170c1648ac0e082f501b20344330865f27024e8c9e893c104394f4604a8091012e341c9d7d2ab1bfd08769d19381038206a403393d11bee039c9d7821d018d4ebe9c0828f0502382c6f985dd0a4a380210ec21d02a64ebc9d153d1843a054c07381c127a24f4c9d181a900ce4ebc06353d3850e09f470753d1a74607040d4806701ce4ebc06382870512396c9e7c5dd279b149472753af843a06a403386610cbe1b2436587df0f9e1b6c0a293af0a0a27b29d1d381043a070c0e081a9019a036406880670cc2395470280e702a6025414393cd018e1b1436487ef0fbe1aec37986db2746050419a8337020200140818e1f0306353415e8187264a092c0528d20a79b4e040e18e05012a08740a980d10cc24f2c74191c7081e39d401a8357085610e40c18e671d223a840c3804307664aac69085dd26f2093c70f53cb81b2197c21884351cea3a849e4c57b0bad4f1e2ce8e82a78b00f401f8d05264a34d29e1c06700860f2c03d485b8cc2216a9e0c433087610dc90e85d70af6102c73653bf851e382a9ded3810cce178c2bd8dfb1c26392414380e927770cdc1564dbb81a2019c03b86611b86471c2078dbf06920d5c24c8dbb07294ee61d98396843b48ac0e18d79274a07046b2821d1ab24e046ad828701ce06a40338095018e1b343d087d10d921f7c3b086c50fde1abc0b0868901b203540688661250635fc2ce8d71081e00dc9d993b78abe08b2941c0d900ce197c2eb857b0abe35ac6be83bf25054ed62ee85251ae54ece34185cc843b070491586170c16087417a524780ce4a543d08707043e004c0039246a5634ac4702529580ce1adc36f9294a76310ec90e53af8dba06a4033815309fe05129d6c7cf0e954e8e0d480d100ce19840a9814103be04049d153ab881639329d4c0c70d8a1fbc39082aca74f4e3c67c53a58cc210cc21b8d71238e35aa9d1c18703054e8614281e7012a197c3658705018e089c2af85c10bae48747504e438032031c721869ca73f1e84389539d80e2052c0e282ec9b5f36bc6f99261813a49829cdc10d272d4e6614b85d6a6fb07cc9be539780e2071c0a55395881e385a9c6c1b501264e329c9c1f304e94e461488dd08ecf1d3c3b3538f8132098c122538d863a05bc3a686eb8f421baa9c5d343271347ec99752c3a586031a9c3c1f304214e1636380c6a4bf0bfc063925f02dd4e0e6f982ff1c1d4e0604e9350a6ff03d415e537d813a09841235301a602077a9a3c2d5068535de9a38d76a6f705a44f3537980ce037c052807b26ef4bfc35f5375820e05029b9c2ff04714dc617c82eea6df114c27f84dca6db197c0e0936b852a0cca9b4c0950471060604d866b0cd2198414982bd019a03d40c09209021e069a9b3c31706714d96335866704f209dc9b1c29104911cee3fb873aa6c3019c07381ad03be050437bd28d0ded4d7e3e787109a5b4824087922b02a60564696535da6864d6e16091fca6b301bc02891c88d871e043a786c2a6af01d41aa83a0a6ab1c4c3d086c0a6a703d413482bca5af026407a826925ad4d460fc82990491275e4eb8123024e296a4ebc9d7025225829a7c6610cbe145a352c7a10d494d36323934b8cca1f8c3fb87f4a693007c02781a703054d1e0aa815f198d35de6bb815319d14d1606680d524211aae355878aa68718a432347978fee1e5a99fc5bd0bc51f963f387e4a31f1b3406348799b1e48ac6b246899552197c58b866b0d120c4c18b8abd06860d0417b8b1512f618a4160933f10f20b2439b87590fda463a43cc97b10f219ac33486030c2a0484093812302b22bb450784890342069c02d922b01ea020c663533f92f64cfc8fd9342a40b48ac6c6468995521984580865f162e195457c86310a1a1a2440287f70e7648123c2c7f70f094d0e0a682c8a6830b04164533f85ee2c544bd862902aa192299ec40f1c994cee1248df6a673197c5938b73062e2cda99bc6170c160bd299ac33b1b194cce11f92690e1d4cc631885050d114cbe16082c6a65b393421a8e5aa657026c12382450066036490453298796010c03e522b837e48aa992c09b0cc2043c0c98182a40b0b041824801900620048ff4739854a184c30587390d3e1a8c90253239b0e16746cc521980a64ca28ced19d1991) (q (ReplayFast.packedGroup 6 0x3640689237255a4ac29f7c2491c094e8e68080d90cbe1bec2eb855f043a06a406880670cc24e8c073929727ca092401b81e1081e48dc04b8d98a7cb4a046c393cf83ce48da94bc661086610dc94b53a38126088c68080d90cbe1bec2eb855f0352034403386610c26182c07385850716471c9d181e10026001c0f38249261e10cc26b80c70d8a1b1c3f787f10d5e1b9403c93b983a605c29d1d237044210b421986ff1cfe1fbc2ee87212776385a111cd0101b2197c37d85d70abe4e940e293dd044606a403388792676395404980e7246e4a863308433086e393490ed1c71c91340637d93a5038a4f74680828b04fe39549e78e0e9a031bec9d281c527ba37546f482811ba62d0e2ee85251bc51bee9d281c50df6237646e828d051e375246ecdf10516396a37dc0e7274a07149ee821d03520364068806711ba37c46d28e5b1d42487404980c70d8a1fbc35786fb1686382c124824503c207cc1258dcd008248dc03e820b0b1a3a925a1c21d1b4a024c0d48067243a031c36387f10e1a1b9406680d10cc20bfc0f38239049648845a1817291bb039c9d281c527ba087433088dd1bd239546cf8d011c0a0bfc9508435087234f669e8e82a543340470281e7043a367c04981a901a2019c33080c70d8e1b243f887df0e1a1d8411f859d1d06471c2078e7506920d5c2b68dafa772399a680c21d1b3e024c0d480d901aa03440338661049200dc0f081f3081e371c7418041086a48dc063855f0ada1b1473a87ef0745237607393a5038a06a4033866b0cc2197c21d8d0106864e8c46e8093018e1b243ef876127de36bc6ea8de11ba61a0c9f24dafa54219ac0e2834301b20344330865f03c2078c99d82491b5e1a0c6ff93e5866e135c60152a1887606a403380932471237633593a5038a0d0c21d821d0352197c6c28d8f1b121a0c19b88dd25414e8e9d281c51a0210ec10e81a9012a4f946c28d8f1b120cdc9504d018876039c10e81a901a2019c3308d010d1236149d192811b0e4c8c063859d238e103c36492e11b2a0d241ab87df1b261d849dc53a3843a06a406c80d501a2019c124938f006e078467e8091007a031c91b86c50abe15b43f78d9507471abc1d14d018876039c0d480670126031c36487df0ec24f949f786c50fde1abc35d93a5038a036406893f327ee1a0c68084d71bfe09149c7824b274634629fbc09301b203446fb8245271e092c9d18d0e9a03039c06a86130c16148c2928d011bf6380c70083dd27eb16041d34d01843a036433586690cc2197c9c7937d034629cc0e9818b1b6634029f9c43b01ce06a40338093018e1b243ef876127ca4fbc36587cf0f3e1b1c3f8876f274a071433086130c16195432f838b0b124fcc6ea8de10d06135c1a784051786144c65785310b2e0bf424b8493230d4fce21d81a900ce024c06386c90fbe1c0c06c80d10ada4fc412481e104414fc6330865f1bee37fc34184d7195d4fbe06c80d100ce19841fa840f006e0d241ab82491bf237449f7930ea7cb10ec07381a900ce024c06386cb0f9e1d2c36387f10ede1c349d281c501a2198420593e4a7df15b49dc53e5812610ec0d486610caa197c9f68dd52676393426b867d8b3a2efc11d8cb308061014180867d27c94fb634193b585fe0c8a9d3c59d177d4e969ee8223043a06a406c80d100ce35546ac8d7901264e849d293ed1ab6092401b93b51afe0a349f7923701d2037c9d38d5ea7df03542af856d075235aa9dac223043a35549ee8d7901b235649d293a1012606a4033865f0bae157c9f7923704fe4ed46af5237a46e08829f6c22327ba35e49d28d59274208746aa809303520364033865f050a4fb46bf85d70abe088438387a10d9a031c9f7c0e901d6357c2ee8d72a7db088c6ac828527ba35e49d293a1043a355404981a900ce198432a865f255235c426b859d19662efc33e830101ce031c36387f10e1a1dbc11d8403080a4f962da835106a6461a9eec1c703924cda9d0c0d901a207840f382491ab54bce06c865f0bae157c6f68224a54f16746fb52a1851a019c07493a8a37f09fc06c865f0bae157c1108deda37e0ab26f3c2b704350e8e1d183ab00f9375e3fb87d90bfd343618982f496f7092c11c46a18a1a2dea111c6a127424f9411181c91bd2216c97992a1043a36140a980e703520364033937526c21b740c587cf1a0a1b2c9c780c71ba214941448de30bba37c2350d3e503924e841118de925e6054c073813d0352036403386130c16197c6e992a70d42175c6f685851a1a01fc03c93c307560f4c01d803f1bae379c69a835508fe0e0a686c6af0fde1b5c6868142a7b301740984d0d8cc2197c27f85051609088e10e81a927c234346c48d8d0676088a686c1a927c2054c07380670126041c9ba93610dae1b740c3818b0fde1f3c11186af0d961c146d993d9067634326d9c06727b9343668692d71b654fae15b8342a7d30bfc18e53e7a5fe1c92912d22500fd4cee06c80d103c2079c99d53e5827a08749a781caa7c7033422553d58312062c69f80b11a1d4f4633085168163015c05853a1866a054c073813d043a06a403393d10446361404993750dae1b743f787cf0d5e1b2c9d080c727aa36a49eec04100f14f5607380cd01a2019c03c803b007a341496b80af1ba6099493a53a3807a4f729d0c6170c16216c9d1422382a6) (ReplayFast.packedGroup 6 0x71411193810cc2197c6e693a38512356c7028499192a171464c4dcd9b8e071411182d51b5e08749c092810352019c06386c90fbe1b6c6b192a9093238f26e3c187016236bc37d81ef043a088c9c092810352019c6fb8e5b051206240c580c71a7e343c36392d7243e1fc46db824b0d3a1c349d14dbb843a088c9c09281047208f40f28dcd1b8e16746dd540588fe1322a01cdaf0df6088c10e80d901aa034433093fb081e4edc1ab8d92a80311fc26853f7829e050a5bdc1e516f54aa60338153028502c610e822327024a046d781a900ce1bec9df80c70d961f3c3cf86c70fe21dbc37286610caa197c95493fb2802382c6ff834f27ee02c49a78e050d06135c2028bc302e2144c2cd859705fa042c24b91868163088c9c080cd01a2061c0c480b11a6d500637d92a927f608741119381250236bc0d48067277e031c36387f10e1a0bfca01823904965002a01c6fb04460e2c06c80d503c2184c305857f0459500637d92a927f60bfc10e822327024a046d781a900ce4efc06386cb0f9e1d2c0f780cd01b24ffe15e833506394ff619a82bca7f7088c9c0821d26471a249918da4a7f3167420253f784464e0410e8d870cd619a468381a303164fcc9a78e04a7e7198432f868309ae29ca9dfc287277d4ede36487df0ec20d2401b806707664edc1cb4daf8df610e421b934f1d411bee0f780d10cc2177437d84310856102c73f46fb83de197c06c85dd0bae157c111821d27024a040d480d100ce198437d8daf1c123a4c14383b9018e1b243ef876108160e5c1a78e869b5f019c0d482232702087494080d90cbe175c2af86fb077e19849f98daf0ec21f7c36480c7050e145c7024daf80ce198432f8397069e145c6d753f38446087437d831303de177427e81cb0a4a0b6c7195395881e37fa6bec5251b351bee111821d0df6363c16a8d8c8df707bc32f80d90bba175c2af81a9272a396474981c503920ee46be86fb1d3d4e5632f86610a2e088c9ca8e5527af0b5471e5395877e07bc32f80d90bba175c2af81a9279a07149ca86fb820e1bea9cac223043a072c711c2d51ac51bee0338153272907be111821d03520364033865f0df636240f78e0f038a07243518d5f1c3e175c9e48153020e157c7118e13077e10dc9cac499028646d41cd41ef84461bec06c80d10cc207bc94d8e252792384c218840b1c2d07be11193810df637cc143821d1b120bfc94081a901b2019c33086550cbe031c36387f10dca1c343b793951c26471c70b83fd279238942ce8bd1177e08fc11e84010cfe13640f6c1ef03da16d48c353c98cbe4f221fec28705fe005400b817507fa08fa9cac21d04464e0494086fb1be60a1c0d48067018e1b243ef876101a2198471183bf27ae0e5c1a4834f27294f5e06c865f0abe158c9eb52bb877e4aea9f7d2f11cd94aee03392baa7bb031c36587cf0e960c726d7c0d100ce198474191c7081e39d41a483571b5d4f0606393bd8d961f3c3a58322a74b471c74153a384464e046fb821d2502034403386610082079400c823b069249fe2ce933c9bb7054c9b046fb8cce1bec2f14d5782a64dd2354c6a91cfa10c47454b439caa071c6b246fb968608741119381250206a406c80670cbe175c2bd93a30496376c13e824d049e355c37d81c91d3e34849d292ab0d5e3a0c3f793cb1cf31b140634d578446355c0e382db1c791bee9d18ddb049e092c11180d90cbe175c2bd821d27024a040d4806724fe4e9473c86fb1a4a10c49558e86a4ff4e8c6ed824f04fa088c06c865f0bae08749c092810352019c35786b30fde1f7c3628725018e4ef49dd84311a1e4aac7264d5782a633e493f8d56a74b0334068806700fe01e41df803b0166344a6edc22301b2197c2eb857b16864e0403b8e050392071c9418df71ab64eec9f38ddaa747199c11180d90cbe175c2bd8b43043a4e0494081a900ce19ac9d2827525564e8c7028dfb1bfe0724218928325c54e8e33382230cd64e049d282752556036432f85d70af62d0c10e92810352019c13e93dd03924e8c9e083371b2a36642189228a7bb088c06c865f0bae15ec10e9381250206a40338e751d0610c497153c184fa199c111866b27024e9413a92ab01b2197c2eb857b1686087494081a900ce19841a193a3066e0bfc91482ab16fa2e0c392872307f61f7c3f88e871cda1acc38683bf0472001c03e53a584462d0c9c0866b0e720d0c94193a3066e2a0a9d1c22301b2197c2eb857b00ce395472c8e49038e0efc6b282a902a61ca403f87a10d6d4ac619b8e2785fe2c6a5a1c22301b20344330865f2782199c2f184fd043a088c9c092810352019c5a181cb2506031c36287ef0e424eec16d8e26a5074f4c1408df69a03031c97186c50fde1c849dd8df7049a36da5a1c22305aa088c0e29381168609f46fa4b43843a088c9c092810352019c06386c50d921fbc3ef86af0ec21b6c941815326ea363237dd3811c1209f406386c50fde1c849dd8e5905aa3902111c21d0352019c9ee93a5038a34041118d851baa37a442d809301ce031c36287ef0e421bec9dd8dd28df7088c9ee8de916861bea111cd0101b2197c37d85d70abe4f7410e80d100ce088c9d18d9f0126039c95893f31c3e0cdc8df81e103ce4fba9f9c65f01b2175c33086130c1617742c28e91238e10a474152b18352031c36487df0e06)))) (q (q (ReplayFast.packedGroup 6 0x487c958888910c6036a444ce170cd6199c444421d89ae06dc049930f043a07bc704843701be0a0495d521f813a0924014921e9113026468c8275049e2222958ce171bfe0c4c335866701ee0d0c68c8275255f093c958521f8cd6199c04e82450492036c0f993fa82cb19840b2828725de135c0db809300ce197c73f80eb085a031c36487df0ec21c0c2eb855f1c2639b49e492ad1bc1384e2168067077213fc1cd416589ae06dc049816527aa05b6709930e82cb37fc04e9351049207849e5402582d605a40b6921f02ca009406b82a327fa3952012cd790162197c01292af1ca9009617f93fd1c0a00a40128248a72b00ac06d41658cc24bbc0b284d7243e05b40b480b10cbe4a2c72682a3255f0ccc19a8dda82cb135c33082ff02ca00a4012802b01ae09249ca521f82d601c490f93fd255e39529fec093016219ac33382ff1c0a02749a8829d048a4f541248de91d0607840f9828b28064ff4748540380ce197c0758429275d487e26b807102ca19849778e4d05ae38ba0b2c4d702d6024c058866b0cce0bfc90f8165013a4d4414e8245049207840f993d527964ff606d85dd27f703dc13c53d5813a0a7412480370cc2103a9e5c0670cbe39fc6f080eb085a0a2c9d7c5d724df157c91b521f85fe135c330838b243d384e21b84d70126198497780671bfe39fc04e9351053a03ac709521fa4364bbc6ff521b8c26182c32f809d26a20a74737c5850bad384e12483b91bc207cc1458dc3018e01046d7c6c925fe01f25bdcbc30a0a2ed2111d3c91c261774737421d9c0a341c26b93ae83df37cc2ee8e008163039c111821d01b2198405881ef1b2a471c9e493fa933f35fc72d810705fe05d20f7d34f04464e040f78daf01b202c490f869f051249ba0f7cdaf044607bc058921b133e08749c092810352019c0638b7b05aa071434f93d5279619848e3821d04464e0494081a900ce031c36387f10ede1b143f786af133e358c0a993fd27f238ba9fec0d500ce0d2400483a1075601ea9eac0b11c554f2e11193b7a70237d25bdc6c70fe21dbc38686e5250206a4066866116f605cc0b8801524420bfc7248e5b238e4fe472652219bf6381429285231c02380c1ee844a96f706a406680d1030e4edc91093d50cc2197c17f8b7b17862efc8e393c78d064f1a910ce5b24420bfc1258175002608e29dbc6610cbe37dc7028e0b0d06074c4f646cf8d9e031a9d1c2ff03db195432f859d09b20ff45e8823d047e100433f81eca51735e426b8d70a4b33a8426b8dc6a43f487c14382891c924f2472d521fa70237dc6fd93c9277d37361d583a09b7f4c3c21a8e0a9b774efca03499fa69e267a5bdc1870312062c6a18d1325ae487c5bd8dbe933f02c40f7821d04464e0494081a900ce059490d899f03964a2c34f8289018e1b243ef86db1b76355c6bc4dbb9b76088c9c080b102ca08744cf81cb25161a7c14481ef24364a040d4866109ae49648e38dcd1ae14966058821d04464e0494081a91ad637360a992589b7708741119381250207bc058921b0352019c0b2899f03964a2c34f8289018e1b1c3f8870d0cc2061c0b48dbb1b9a39d26ddc169030e08741119381250207bc058921b0352019c0b2899f03964a2c34f8289018e1b243ef87610d8e1fc4386866109ae4e8c8e38d710312062c6a28d1925ae487c1258dbaa747135c9f7528b844608740e582d5016203649e48e2a933f088c0f780b124364e040b2821d250206a40338661038a1bec17f8287018e267c36387f10dca1c346d7816f002608e411f824b251639d475091c7278d4a2e10e822327024a040d48067018e1b2c3e7874b016207bc06680d909ae371c34193fd063d486e06c86611c464ec473a93cb2749388e9e485dd1cea10b4737499f830e088c9c080b102ca071437d828705fe087494081a900ce198406386c70d961fc43e7870d0e9636bc4cf8e751d4237368e3818903163a0c6a68d210b3a487c125823c933f1bec14382ff09ae371c341831f0cbe07444cf4dc78cc2486a6d7c0b103de088c06c93c90bba35a673a85251cdd1bee3308e491caa471c26b8e4c82cb4c3c26b8e04816308741119381250206a403386fb1b5e02c46d28d8728060a2406340b181621bec11193810cc205946b48bbf1b9a07246fb8e5b1b8e16747264dcd8cc205946b48bbf0cbe2f0c6e686fb07160874309860b03961a7c2df857f177935a69a78dcd1b5e1bec10e822327024a040d4806703961a7c6b480c705124edc0838d5a82cb05946e680b11b5e1bec10e822327024a040d480672516388c06394090cc2197c0e593a30d3d388e6e680b1043a088c9c0928103521b1c3f886e502e2041c7118d64a51737340588daf0df608741119381250206a4033816d2516031c9db94098392501e6fb82891cb54ede1119381043a06a406880670cc2072c34f82891ab6381424c84d7255237fc36e840f0f9e0d241ab8763072a0ecc6fc528b8cc2197c28b8d698d921f7c36d81a900ce355c6e68daf0446036406a80d10cc235e426b8d71081e4edc1ab8d689b9b02c46d786fb043a088c9c092810352019c09e81c5168637dc72d8289018e1b1c3f8876f1b8e4a2c7264dc7843a088c9c092811b5e06a403380b10df6396c6fb8289018e036406a80d10cc2103c9db83571c8d05960b481651b8e072437d8dc70d3e) (q (ReplayFast.packedGroup 6 0x6d401280930162019c330828b018e1b1c3f8876f285e0f447438e0907fe105417f8d25115250de07a80daa86b149474f542f80ce031c36287ef0d5e01f40039236a83b50bca0e5433813a0914a18c2b901b550be00b81b50126019c1459236a85b4fe41ff8df7082a059c687542b80ce002403e54298d063a0aa13c6610cbe5094341844318c550967418e0507fe059c20a8d208a271a0c2895421804a024c03386610c26182c32f838b08560ee49f688dd0b12509472a8dd51cb606dc2b680c7195e1b243ef87610a0a5082a12c38b27da2374215809300ce06d4a1280c69d4b37c42b38ea4a84b0e2c9f686c90fbe1d8436387f10dca1b143f786af036a508c1dc842b27724eac2b6941ca847149475053b9804a024c0338009002a4ee403d542187160e541cd8349069e50449728e8aa83f343c0b38df6881b00d4206541d8a4a37a2a0dc6610a3500967368024a833031c36286c90fde1f7c357876100f600241ca54178c26182c32f827b1cdd50561a4834f282239faa09c0f528115046330923aa81f0a0c1468dd2a81b2e845d2940b8b7e2e7aa04c0730526036a68ecd1d02ce38029f6c6130c16197c9f641ed8dca1c343b781eca80f0a849e4526f80ce49ba9d7c0670cbe4eba0f6c2ff050e06d404981eca7db0a5c73753db8d921f7c3818e0b013a4d446f8831311ba019c9ed81e3043d4f5e1c58431243637fa9d1c2810516374a9c7c667053a487c2f44e6d8cc2197c058851a804b4bc401245119d4239b414484390126019c0f3856d246d0096073802482db37a475086130c1639d42c4856d1791059e148938e804b00940b68ea11d0610d40b38e55274638142ce85111cdb4f5c6f44511804a05b475093a31c0a024c0b0865f1cda387c58b930d0a222aa2736c0b10cbe0a547368332a747024c033809d26a20a6c6f48249051a078410f87070f421b340d580c682cf00940b68ea1086a024c03381b5051e031c36387f10dca1c343b7816727024e8c70253cf847e004c0b74167804a05b47508435012606d4033828f018e1b1c3f8870d1bd2059c702859d05fe079c11f416782da37a40128ea1086a024c0da8067051e031c0b38e1f013a0a3c1fbc0c70d921f7c38192e30496091c0f0821e82cf027436387f10d3a1b143f786bb02da024c0338291271e09141248d210496078401e92b1014a0fdc0b38018a72b027c33080fd272a103a9e0c09f1ccd396e34f8e5a82db4bc40b653bd8a7e0852958c03d0151399e1248037081905b626b8025276206dc0498e8b02da4ac46ff93bd1c9a0a7c14a80e71ccd4ef626b92b11bfe05b413d80251d164ec40db809300ce0bfc34193bd0526385c07493c0a77b009426b8e8b0d064ac46ff82ff02da09ec0db8de103ce019c19187490fbe1c0c10f53338d060bfc0db93bca56300949d88093036e05b413d806709ae0a4470b80e901a64d446f08e8b0536393434192b10aca3a1a958c0c70d9a1e843e885cc917f37fc32f82ff0d0622fc45d80db01fa4ac20b6c02509ae3a2c9998dff05124ec40db809300ce05b46e1c0e7018d05b601284d71d164ccc6ff8289036e019c36487df0db61c0c6e18e4d02ca05b46f04dc38d961f3c3a58dc31d152f3674586130c16197c5e65333804a135c74593b1036e024c1d180e901be385c9c78d189ccf37849868e16979b16249728bcc9b870a240db93ec8747019c04e935104923784014803703c207cc1468dc3018e010436292370fde157c1d192e482cb019c91740258cc24bbc0124163a5fe1c3a012c165004a024c0338e8302c64f3c13d829705420a8c14e8e1f1bd2395470280e903ce06d4a038e751cce0fec9994e6780ce031c91b86c50abe1fbc8cd86af1cce4ca474f5407886248dc2b38e9ea79f058c0b28e83004a024c05885dd1c3e487c74f8e05035609f4074865f0bae157c0338e5f1cea4f246f481e7255a48dc38183fb0fbe1c3c11f4e5f81d210c495d416382ca3a0c04980671d2203ac214816304f60a84151829d1bd2395470281b524d5058e0b28e831d2210a40b18e050356197c2eb855f02ca3a0c21480eb0126019ca018e551cbe27f473a93c91bd20a149e749fd8852019c1a789fca807197c2eb855f085203ac0498067050e031c36386c90fe21f7c372870d0ec21c0c1fe93ab1cea4f249568de8a757019c4fec3b9072d058e0b28e9101d6009404980b100ce19ac333809d26a209141248de9049600a40f980db0572387c13c827f25c602b40b189fc9bdb37b49174e6d867638f272fce83085203ac04980670ec21d8c3ef87cf0d921b7406382851bd205b61738d57251505960b6816501a6135c0db80930cc2102c14e82a1052e09ec0338dff1c2e378407481e70ba63a1c3948e6d2336397c02183cb00fa1abc3f786ff043d1ca607484370ace4aea0b6c1650546034c26b866127560594150827b01a6135c0db80930cc205b420587289b5f36bc063472980ce39fc6f080eb085a49aa0b6c165053a135c0db816c82cb135c0db80930162019c32f81652806175c2ee855f243e4bc47268dff1c2e0ccc074827d066a0ab439287290fbe1e8438186cd255a031c6f08437279239b2a01c66125de4ff626b93fb8a4a39fa9e5c6670bd108768ed833b2499059626b80250162197c0b2843d0bae17742af921f043a4bc4444c0b10bba) (ReplayFast.packedGroup 6 0x144e1c58e051bfe356c1a7927309321b843b38394846f2374a0782368a2349d41428dd2892f052c6af421d85fe2a8a0f7c43d2796042601280b10cc2197c152810900e64e0414981ef043a144411185131cb610d424b80fd01b624cc2e1892a8a274ec4a014511843a0a4c1c58431092e4e542ee86a8892f4bc473f421d885610bc2148dc7280e4fba0f7c1ab043a0424149938100e60a94012809302c202c4033866b0cd2198432f81ef092e0ccc19a82e704461a7c2898289018e1b243ef86db0a2203f49ca80db013224ac0d1859d10aa062c68c4513816238046ad80fd02a6041c06d93610132062c683451180ce355c6b9449783de08740848293270201cc15280250162088c289941d0a22125a289ce4f1cb603f49ca8df101b5144633082ff092622a428944978cc2197c7058df71c021a0c07e893301b5124e330865f05fe1a0c5e141ef843a04249c080250162198432f81ef05aa4a9c34f84970926147c288449783de0424058829305ce08749c080250126019c6b98d5b272a0a246b880c7272237e436344938126198432f81070932325464c85c5251d07be10e810905264e0401280930162019c0f78dbb018e1b1c3f8876f092e4edc049806702124e04149821d03de36ec0638073004a02c4330865f09260bfc5e188a90d06144e06d80fd1d2907be15280670cbe175c2ee81ef0abe393ca0a8e93050e0efc95c44979bee393c72d939527223932249c6cb0f9e1e7c10e810905264e0401280b10cc2195432f93db1c021a0c2899395178632cc24b84931bfe0bf42cbc59b0b2e461a10ec1ab274a042410e82d51cda38f210ed3a51c660424058865f05260ccc012866116f6087415b892b0466223a9d2c10901624e9429293c7283a4a8c72a4df19be23932a0ed3812807009405886610cbe147c9d3c6611cea381475091c705fe4e9c74153c7a80e39b473a53a582124e0404980670a4a4e946dd80c7276f1b1c3f8876f02124e0405886610cbe147c01280931d42381497893911d054e960848293270239b472a80250cc23814a0182ff274a3a0a9d7c41511d94e96454840aa7230d3c9fc4e3382120b549db45118a2238125bdc6610cbe2dea6fac1b5036e3952491d2a31d0519f6951899e8213042414a80b10cbe0ccc19d924d004a198433e89231bc603f49ca85dd01b6378434f809d125616746e849238212009433e93910d3e0a54058865f06660cec9268661124638ac71991c701fa38bc06d809d125616746fa5391852a02c432f833306764a9e2ee8e32924719f408482950162197c199833b249a009433086130c160e2c9f6869f0b1215b47198923243b03f406d467d821202c495182950162197c199833b0a4a38f21d0c285245d042601280b10cc20e840848e4f01fa19f42ee932d0746487233ec1090162198432f867d1c07146c72a467d8742042472780fd1baa009404980b100ce198432a865f036e177446e8e5b018e1b1c3f8870d0ede0e8c7248075238e39346f880db052237dc0f3867c9be3198404e92a712550e8e72d8dd50cc2184c305838b0ada16244908923195a2ef406d82911bee0ac41198b6282130e8401280b10cc2197c084851f07450ff633092ef0d510e8e33083a327623a8421c8435274a50ea1d1c66127da471c2ee8e91086639fa084ce6d036a0e8401280930162198432f93af021237a46f18df10d0603f45e189311266036c17f9390821306d4049806707424ebc46e80c70d961f3c3cf80250cc2197c084838b238e0ff41d182ff177e4f1c5e143a38cc2471c1c58075036a024c05893f51c064c3c14883a2a7eb3a4470293f381fa3732701c075012606d49d7802501621984309860b0cbe1a0c289893327e6036c1488e011c060eac9fa4e03804a1984305865f187a0f7470191e3095632d29f9c1610cd619a407e80f51a3a068c2b5c18b27e50ff60da809300ce031c36387f10ede1c3437280250cc23a549ed8dc701fa0bfc0f383fd07fe22a40b982390146061c12580b51a51042646e802501621984309860b0cbe1624a1d81090ada24845de8caf05fe1a0ca1c8e0482131b1c3f8870d0dca06d401280930cc2195432f8ea127b60bfc0f38bbf178605d411c8bbd0d02042c08485af0ad6461a9d7c0b127da0a5c03a85dd2866378c700828b03ce4eba9dccbbf178605d42cc859f0d02042c08491869bf31fc43b74dcd813a0a4406d43a1a69e009404980670cc250844cf83a11caa375472481b700ea471c7268df911ba396c06386c50d8e1fbc3f886af0ede50b41a48dcd285537e6058865f052e175ca19855f1cb237dc1e88285285d267e330842d085234f21d0d421004a02c4a0e88dd287619848e38093036a019c06386c70fe21dbc012865f1bf20e849dc82ff178650940da8093004a1b1c3f886e505fe05d408080750162052c4cf53b98d8e1fc43b780250126509c9ed43a1875601d41a483a09bf319848e386c70fe21dbc01280930cbe4ee46fc82ff1786508ca12d3f9285137e633091c700ea1b1c3f8876f004a024c058865f27b650943418c3d0a4250e49878e0307fe0f642088df8a7731b1c3f886e50d8a1fbc35781b5277150ee330865f1cea39f43418bc312620bfc6fd9439852250caa0ec0250162198432f93ed052e175c03a91c70abe50cca0e94391bd2374417f8b7aa873))) (q (ReplayFast.packedGroup 6 0x197c28f860b046e184c1c5858911ba009405880670cc2197c289894107ea027c207803506920d5c9048d931b4a367c97083b308721a0c1cb89430ec21f7c3648dc29283182c11b86171a4a341430586130716162401280b10cbe366c6d28d851b3e347407e86830ada0274148894101b5349611b80250a26237430b860b1a0a03ac1c586a9004a36946c28d990ada07ba205c66b0cd219842054d1d804a4c8a689cddb1ab5341691582f4995b019c6bf93051aa527f69159336914b06e46bf8d710d4f16746ad467d9c1615b46e84237804a02c433586690cc20a5c45285dd052e0094058866b0cd219843538237004a02c465689fd1a2619f46824d13804a02c403994072812476c6ca82b90301341632f82970bae157c07380250162019c30b860b27da01d495194330a260bd49158d8505164f924fec5dd07164fb473689fc995b198404d8099013e33f49d78d9893fb009403980b12812476c15c81811afa367a4cfc28b1ba108de14b8025016219ac3348661046e22962058d8e846f177414b8025016219ac3348661046e1a9e6cd840b8136496c0c28027021e229406d4237804a02c433586690cc208dc205940713fa3652205c66101ce4fb48e382370cbe0a5c2eb855f0d4e0a1c04a80250162019c9518513133e031c36287ef0ef6102c6f08e8707a250ba205c0e7004a1a241fc844707a250d211bc65f052e039c2eb855f0d4e0a1c04a802500ce19842158e6d0a26031c11b86c90fbe1d847098d9f1d06026c20546a78bba0094058866b0cd2198435393811b0e27f604d925b030a043ca0488a581ea069a444c75d0d5d1a8e01280b10cc2363c6fb809b0d451a9e3538297004a02c432f93ed0bae01d41c5855f28664c3c7008dd11c12025c214828b07a24a8c289942e8d4f037c0758d1c8d474a7c0c24237804a1a241fc82368a2706e40de8d792456367a11bc0970772019c111c0c723f21b120f7c067012e1a9c4fe402581ce00920dbcdd51cb61984309860b0b1239242b68cac82131984309860b0cbe0e2c2b68589124232bc34193f4804b00940588109036e031411b82230d3e1a8c11c81ef0872355c2898dbe844708dc0db8109016219ac32f82a306660cd411192f124fa031473688a51112216c6f448a59c2e10cc70f4237836e02c4330865f046e4a847014237914a08dc08480250cd6198417f834315470cdc5be48a5821206dc0588aa3114a10cc4474aa3836e042421892f11c2d08de0db8109004a02c411b93b104720ff421c84352546125e3308d3c87fb19ac3308e5b06860cdc55b41ef836e07bc3308e95086a0ff48e38e7e84734a6c7124237836e0424111c0b1271e088c98784331cda3812111d2f127ad06de0848025044608e40db869f0d4608dc24b851380ce01dc33086130c16197c5518b05160216fc119859d26362bfa24bc109047206dc35182370d3e088c0f780250126058405880670cc2184c305865f092e355c6e88b05160216fc57f858907164c3c966927b25a5125e700829b092d06de11c8109016219ac32f82a3066649f432f8239054602c4111851304fa341419983350126019c7368de9036e4ea2682c2230a2609f4058865f047232561518333066a22260338dec8a2702c411c82a3044607bc0848067092e4bc46ab8e0911124f2417392a31bf60efc2894889844602c408481ef04720a8c24b8d570cbe175c2af92f11bfe024c0b080670c26182c6e88e6d0b0a49d496992cd2509125e058865f06660cd40338e01013a4d4410d82491bc6092c0f0827f247d08e664a81ab0126019c1118109092e4e0494180c70d8e1fc438686e50cbe0a8468282390bae501c2af8e492576396211cc2a100e6042401280930162198432f82ff115205d40098239049e4f2c97885d701b622242af80f71a4a501c72f8d129a0b0a849c0865f0bae501c2af8dfb2576382224bc497192b04249744497835604240498067092e32549e980c70d8a1fbc3578da91a0a39246ea81e724de466c72393291cb134160498067018e1b1c3f8870d0dca088c012866105fe22a40ba81730026061c11c824b049e0934682806724d536a60f781ab0126019c0848c9527a6031c36487df0e0648bc6f14c95821202c464a938f1bed32560d582230126019c140859b818e1b143f787212775125e24b859b02124f4c11180250126019c33080c70d8e1fc4372870d192a375417f88a902ea05cc00981870472092c127824d1a0b341496c8da8992b1b243ef870302c9166e0f780250cc2087472744978716486ca0b8df7036a166c1df8e08844707bc08480250162198470c84970446389464a88a51aae37cc2ce8b009aaf0a6c90f4c958d46374c71286610c26182c1c5856d0b122bfa111c49703de042470c80930162019c32f82a3243e175c6f9855f192a088c6e98e6d050a4b5470f4c958546197c2eb86130c160e2c7068584892f042497481091c1e06d464a9381092d32560848e0f036a009404980b100ce198432a865f2746031c36387f10dca3254452938f1cda37cc9c193b91c3d32560848e0f036a0e2c90d8497892e37ca452c6612531223e9518e1e8f3f1a0c2b68cae892f024c033810927a6031c36387f10dca08bc01280b10cc24e0c45281750202041c24b459b8126019c06386c90fbe1c0c36287ef0d5e374403e8007043d) (q (ReplayFast.packedGroup 6 0x36c00e8689804a33ac03880828cfb17749fe85dd16f60bfc9e645c185fe102e26b8b7a87ef03bc72742b5804a03bc67142379c16184c3058dfb0b1219f49f841099bfe08dc0848d868473013c07c8071010d0426330865f0a3e382c0128ccf01f237446fb8e0509ae14940849220811b01540464237804a333c07c8071052e061606d802d029505960b28287050a37520b2c99f1bed02e62ee80b19c9e149472a402582ca0094058865f053e0b54199866b068e02e40b280250162102a05cc1650b8200960588661030a027c11c8185013e059401286610172361c14d8e66817308dc0128d891b0a19840c291c707ea059434486130c1602e434f858925c248cc54892ab244502e61fb80b901820594058865f192906160b280b10cc20ad404d818500664a7415a922b02ca1a8c36e869e8dab1f3c36a46dd87ee0094344931d0b3a4c82351c1650162198432f82a306660cd428d8661013602c40c2810124b6061c91583f71bb606c46bc42b5846e0fdc05c80c102ca009405880670cbe36146c486a3013a086c14d824904960ccc0f082b48d4700941fb80b901820594058865f1a3a32546c343f7a5e205941fb80b10cbe0a7c16a83330cd61a8c1a380b102ca102e14f840a8d4705941fb85c185aa00946c643f781ce0fda288d36d06760bc21fbc1650162198430b860b0cbe0fdc13d8333066a170404d922b24b6061417881870066040419d82490a22344a2e0c1650162197c13d8333004a361413f93351b110fde0b280b10cc20fdc04d818500664a74351823702ca0094344806700ee197c36e869f128610e421a85c10b864c3c5568233258d1b7633083f7013602c40c2802724b6059440582370546371a351c3f702ca1b7414d86a3012a025c6ff46a3804a1a2411b816507ee1b7414d82a312861a7c03380c70d8a1fbc35786a30b3a4c346f046dd8cc2026c0588185020200cc92d818724560594033865f0666092419a8d2d1a26025492e43f7846e00946c48d991b0a0fdc2198e6d1b3d0fde0128d99012e059403380c724c61b249348d86846f059401280b10c2e182c32f829506660cec90282f082cb0094058866102ca363c04d8185006a4cf4012816510f2363c330809b016206140878d3f029e040411b80e70d12025c1fb8dd5270237dc4a0859d1cb610340d683fb80ce0fec063440d8862501c72443f7804a059443c81ad046e0594707802510f2363c330809b016206140878d3f029e039c97386af0fde1b1413f809700ce197c06384331c0505969788164847310340c24165804a1a240b282392702347491588a502ca08e49c08d1d0cc2026c0588185021e0404073922b277e019c32f83f71ae235146ff814f012a0fec06393b107fb147c74143fb80ce4a221fbc16504724e0468e8661013602c40c2810f0202039c91593bf00ce197c04b83f7018e10cc21a922c87ef009434493810d4e019c03b86c90fbe1b6c1fb859d260d0fde36287ef0d5e019c6a9803f1a0908e601280b10cc2197c692823702ca23741fb8661013602c40c2810f01ce48ac6e1816511ba08dc1fb80250d121b7442d8239086a0fec1fe485ba656025c330809b01620614087810101ce48ac03380c70d921f7c36d885b195934160a7807890b7025c42d4cad80ce357c9828d388dbb1b747368cac87ef00940588da51a3a36246cc8d85012e10d469e80e9013a019c1fb46a78d4e35fa4a1ce171be61674712485b8496019c9714165846e0094058866102ca216c03993cb0542501c6ca809b24b6061406d810f1285216e6ab80b10cc2197c28f82371a0a026c91580b124b6039c3308185004e043c6e9829d2746019c69b8dd1278a356469a8de9012a053c42d92769a6f08dc0b28d05013648ac058925b01ce19840c28027021e374c14e8035274634dc6a183a91a9a36fa6a1cd6b1b52350a6a6c1e7012a019c2af926f255a10cc3838d791a9a1e840a792949ba702c46e3c66701b617a44a1c66b0cd2250a69bcd371b52356a682d3a3004a02c4330865f1b32361428f802501624e3c6c380971b1203a403385131b3e4a5c93544d589aa461a0b2c237016219ac33486611a0a026c92d8185004e043c0b293cb0542036c4a1c0f7034d0596682922b1aae08dc0738661013602c40c2810f2746250c14e81651b8737846dfcd711a8a36a60a792469aaf00940588d3d8cc2197c692c51f0a25059621880972746198404d80b1030a043c080922b00ce031c36286c90fde1f7c35786db0e061a8c0b28d591a6a4be49fb46a38cc2026c0588185021e48ac69b8d5b0d463742682c237004a197c6c48d990502025c68282a10bae157c6d181af1cbd341611b80251b1202c4330865f0a3e00946c280970502144c6cf87291b45250e1c586130c16197c7374941a7a64a0c6f946a3829e4b9a207c5251b3d08de01286890162198411b840f1b1e396c04d8185006a49fc20786a3052237da207c2370162198420793810526102c9778d1c881f009405886611282250c04f91c7081e365401a81849287250411b86170c1634144a146dd8cc2026c0588185021e040491580250d12019c04b84350b3a34dc6ad814f0dba0502656c0250a26198404d80b1030a043c080922b00ce382c7508cad012a4ec436ec6dd0f9e1b2c6e14943804a02c46ca8d1d00ea50e24a0c0b10cc2) (ReplayFast.packedGroup 6 0x36149d18d8901da366404b81af00d6367c94b859a810b05b40848e4d25d237549a78084816301bc0298086810b06ac0128cd700de024c72a8433016203ec11c809d053a486c12483df0042021211cc02519ae03ec70780ed00d609fc06386c90fbe1c0c0378df71cb24ab4680856700a64b2c724416d82da042433586170c160d0c34082391c2e0cdc34e867f1d0508e634086170c1619fc3358109068605b411c8e250cfa387a340c66b02120d0c0b686811c2e0cdc491869d804a33840378e8b0cd619a4330865f0d06300c5c3816914764afc0d180f30a4a148c73f91a91d011a06084816d0d024a8c11cc66b02120d0c0b6823902ca0094330865f19e2467467583370d06300a11cc66b068619a40d182388d13484469742398cc2195432f83370d1219f4690818b1466287451d8239146d1a263308ea11a52135c0c58a328d0319ac1a18e25111e19f6330865f09ae1a0c2b5cc0303b627b20b6c1090cce05b404e829d0492078401480210c26182c32f938f019a175c2b5867d004a3334076806b066e46fa2b5c03700520094309860b0cce33442f491930b0905b6084856b02da37846ff81e700d6385c19b80ed237d05b62b586170c1605b433fc1c705e919f62f492cb0b0915ae084856b1bfe0bfc70b866b0cc2197c1a183370a36180e3308b7d0cbe2e1c3508e828b2f0bfc19b8b8316fa0fe45bc456b8cc2197c28f816c88171b2c063416d8cd604241a1816d02ca0fde33586690cce09d40d183f705fe102c2b584d7255e34822b5c6611545102e3308d091c3e062c26b8a2287ef19846f98d071c0a062c19b84d7146505b60128661199e33448ce82ff15450596027806f24a5042608480d101b206a40b28d8f1b32361404b806b051605b49918da526fa059c1228249086a360c67e824b0042011c1fb80e105f90fde0128cc9083210546c991951b3505b66c2828b00d6366404b81a901b2034432f85dd0bae366c2af842902da059c1248cfd03c215aa0b6cd990bba366c21480d90cbe175c2af8d85004a33240d4816d01ca103c67e416d851601ac9f24165821206a406c80d1004a184c305809302da102c66b8dd500d64cec0b288dd1cb64cb41fb8df7283e092401b85811cb2465c2b28e4f0ad7039491b43f78816059472d81091c9a05b430b860b0b3a0bd406681c705f505962058e4d004a335c0b68109019a036406a80d10c06184c33385dd1c9e39640b2822f26fa0924a0f8db70aae008420a808715b60f6c2a28e4682cb102c72685dd1c9e10a408480d90cbe175c2af8dd5267601ac04981a902ca0fdc91b44d980a6472a207c04f2395102e30b860b05ea102c0b68109038e3a0c0128ce127f610f4988440b8c2e182c17a840b02da0e2c08480cd01b203440e3840f092e0f7c96084d90042013c124849289b3033406a80868927198426c82ff0ad64e9c249869e8ad7135c92c8d210b3a062c51444d99c16341c2b58e04892f0094335866919e246746758493199e059c0d1856b1985103e08481c7081605b411b80cd01aa184c3058083004616041d4440b8212185c30585dd08160bd473f81c70a4a3a0a205c6170c160bd408480d90bba033406a80d1038e102c9be8167049200840418093004a33346618ceb19c60ad4665806b051610cc20a84d8881704240e385dd081e06dc17f8237009e102c0e380cd0d11103e0e385dd0cd219ac0d181b705fe102c6908e910316105450f4237804a33ac2928ce2836f38042928e0482db024c08481a925664fb435488dd02da39346ea8e5b1c924cec1a782371aca041c0db859d1bee507c9be8db7008e006434e87f10d8e038406341b78c1637549f68e5b1c9215b40128cd70c2616243358669036e2f240b48a77268a068211bcdd527da396c724856d0c16184c2c4866b0cd2198409e8b4309ae06dc2ce8df7283e059c0c581a314d905b630581090c2e05b417a93ed1d164b9430586130b1219ac33486610cbe071c7418683179a32bc17f81691bfe29e40b381a282db182c30b82f502124fb406c80d1038e103c0b68497046e381226cc0472589125e24b824889ab114c8c6449781f20ff2207c60b0c26162401286610cbe33346788cdd233a1e7c6754109821202741488249005250ca1fec0290747008404142fda58602a2084c10905fa34f46c742fda54637d217dc02519ae0e2c03a86610df602c41ef808700a2013c95f8d2f14dd08e617e84d90cfe165a084c6170c16042417a41ed8d020bec26a41098212103c99183a325460e2c33e80f902ca19840f68e4d0df6396c2ce80b107be4b0411c8a6f0316343a0f6d2a307164c8c94083fd03da378424b806b27624fec99983df018e08e40708d1883db0bfc9518661086a16744578bbf09ae07b43f886c7018e03840778d2125b60f7c11c43fd85fe4a8c1c580f90cc249641fe83df258208e434fca23031634a21fec6a31d410e8e30586130b1219f407c807107fa39346ea8e491cb60e8c2b6859d179205a453b92bf01050ff6330865f05fe1a7c7458bcd0d060ff234fc6610cbe147c0b6c2ff0cbe1a7c2ce8bd10d0605b234fc60b0c26162473e8ea109ae1a7a351c5251d291a7e33082ff09263a945de467d804a198466b8ce119e20bfc2ce8bbf25464672207c5dd0cfa366c951840e8cfb0a5c0848071004a4a8c33e8ceb01f2))))) (q (q (q (ReplayFast.packedGroup 6 0x170604a86f90dea1f3c3f887110dca4f3a044c5c102aa4374041c09300de020c04480fb07ce0f8486d90d721b2107c024842b258917060da85c10dee077a301c721055117060da806b26e9167e08381b301261abc3f786d70e164aa411d8251231245a2059c099049602ca288c0930a210e461a483910b37157c87683a980ea0ea2288c175092f08fc249d35f0dd1103694a84058f421d32084c28b00d606d49f48109245d0d46375870682cf0a2c0da82ff245e0c8c084c7030fbe1d2205cc0850c2e182c05c922b0a2102e604282950c2e182c32f80b905e207141998de702ce02e4084924d04390426042860b0c2e02e417881c5254604246cf93230bba35f2084c08502ce0a5432f860b0c2e02e417881c5066649341a8866b0cd2068c07c86610212135c3448854821338140848d2086a71d3c3b94351810a059c305861701720bc40e2924d052a07b607c80da82cf02e42cb410983160adc42b88468173021414a80970cbe0cec16b8333263e034406a80cd039204240b38085052a197c19d8333019a035405c9241010a0a5432f833b066603340f682bc817302e404282950cbe0cec19981c9004a46743308b008173042404282950cbe0cec19981c9019a035406882d7263e025c05c8167a6fa059c10d9363049600840418025199246746658cc3020e011c0c580e1014a05c435d82278fde1b8a05cc085052a197c19d8333019a0b5c98f80d101720af406a924103db19ac33384d904ed02e60128ccd199e0a142ce80b919e1042604282950cbe0cec19981c9019a0b5c98f83f7054a025c18986610caa35646aa93a11af24a2c21982bd049607b46ad8109050a2ffc11d8cb3177e1c3c389830106721f7c3d087530e061dc43fb8227080a1f64317835106a617fa0f6c08505ae0a5432f833b066607246aa928b054a0c4c33586690cc219540b381a319f2062c5198a4f08364642084c0970cbe356c35382850bba175c6b9855f01de48da063c0190d4a1c1a042c085004a166c04280250926042424b9381128219ac1a18085081a025c915802519a203b4663806903720cdc0f68cc50206053406381c319d610cc94840c7804a48ac6638069012e198432f925b030e077c37c87cf0d96031c219851f19d507b60128ccf19a219ac33086550cbe199c992810f198609d4904824f26722ccc0e18b3b163616642cf81ed19d5166e2068cd689273384206c59b092601bc33586690106494c066840c8b37043c9a29208856b040c0a681408213125c0428109004a335c24980732391042624b8073010a042407c84930105060601a83868213125c149938100e6021491580250cbe33846638ccf012e06bc0348287021233c421a859d056a170467586830b360604608824b0b961f343e887d30fbe1e843a786db0d9a1c54063823b03ae004c0a0459b8b3a10d414380252456331c03481af012e197c2cd89f7018e05340708cc5264a330a2e0c09b0386487215ac0252702333c2ce8435050e48ac6638069035e025c1498ce3056a031c36387f10e1a1dbc2cd8181049608ec00b81e50802332c20a93531985166e36587cf0e960a1c01281af066a0c843418ceb03864a8a084c1af012e0a4c9c0865f280e17749ef81088b2f009466a449793fa0212249c051013619ac3348661269110360d3925a87ef01a40358d588173025c0358025052e177467182b50852031c36487df0e0602e411381e103ce092466740b9852e197c9ef4085810a02e41fb8d8f1b120cdc3358343004a332490c8d892702361c33586671b0609c41268a8287ef02e46cc808527024c8ca038d95069e10c41508d8f1b0e0a1c94085dd1b36368c1db806d0cbe06bc07780c70d921f7c3b093df072d06de01b8386817302149c09281017206dc72692e91c1e03b40d5802519ae4e044a0865f0542501c2068e4900da0d3c06386c90fbe1d849e585d70abe39641cb83b12416391a0dbc66b01720d0c0429381036e385c6ff833705fe4d3c30143a383e2085a17dc1f1042908de066851e836f021405c866b068608dc17d934f01f619ac1a19381036e0fda17dc0b9279508de9c080250cc2333c2cb8cd08173197c9e880b8843b03e49204109804a333c15a8ce319ba33bc143842900da0d3c1db92b8817302149c0928100e600943308df50212335c7268df71caa03e421984d70172396c6dd859d124a0bec72493910ede1fc436380c701c249046874109810a0a4c9c081091d06087474593fb117e38bc16d81ca843b3a0c2ee93fa82130214084849701f20a4c9c080730cd619a4309860b043a068c249838b0afe0e8c116421d81f206de039924082db4c5411f4109810a4e0494085dd046e501c2cd8109052603e415e824b270206dc0b68df5043a031c36286c70fde1fc43bd86e50e1a17047488e0109ae0bfc9b9801302e917066fa93810a4a381474f8e7505fe4dcc1db823d0026111c1fc817482134e042ee81b70b36501c0b6821d021106de14381b68b370a4c2188e22843b4e040778e910b8238020b6c06d1ad1042607c85dd1bea4e049408661056e04247488e0109ae0872084c0c70d961f3c3a5852505264e0470282ff27fd02160428d8500d6366404b81091b1e4e8c6c481af01da05b433e8da5086a166a33ec0ed1b1e0cdc6c2806b25e64a8a11cc09d230905b608480851b1e) (q (ReplayFast.packedGroup 6 0x38c0da8dfd04fe022477a803d0fe21dcc35382a720363f540af824b00e20b7c169810d00ba4374098813709f211d40d191ad0c3e0c34469821881133e0c19b90490316038c049827f0d3a022480d8a330d11250613f8940946704349a2814a9283038c0238259054d02260c5827f0126038c19b869d00d60222382c23d03ce09fc2208705047625041278f6894471de43fa4a1d821a052a4fec7d7133f477499748d38a6a234c01c4943821a4f624a0c23f04760bfc1278f9c888308f422090e92096431c492c28705fe079c11f87058e1e4c2410f46f982a61dba220c165047a110482490d51dea024c0da83370ee63f543f8901b021a015c86a833701d237f413f809900d6021437c815f21ba43349cb90df0e0a087c0f081e320e6250486c84372452092c3ea4705866e1c1490b93ad231e142419046f98fe2406c86a833704fe1be410f800703c6249435346f98fe2406c86a833701d21c1490b86f90d6e077c6d98925830e249483946a18756133a220c23d04fe0594035809503ce1a84782905501d21fc40d586a90742409c7f48701242e4b3c35b918f04760934848810d00ae392c04c80850882057c8969397225e10dc89490f91283043403882df05a604dc23a861f235a0d8401c444181d202cc03f80f7088244aa350c1e7012a09fc03583a10e021c1490b92cf275a08fc17f8ed901d21a8419b87f1035e3f141909009231e0434284939720c92496086805902611d1e02c92ea85e7041424b42eb85d6184417945c1a56a0e5a11ed047215a429485382ff050e17047bd824f047a1c449d683370f3d170682390ad036a429414382ff214e059477780e9066e0c742e087471fa24b3c02b823f047a004c125938d030e02da491c43b276517060d585c08cab0a1c32a42a781220a9a17ec09105f923760359236917f01ac8df48af80d64b4a452c65725bd223e07092c48e5309fc39441ef886207ba34dc06d0d3521e60d69278892f0a1c24b416780d6059a42dc2812775215e04b93f890ab025c9c8484780da4c2a401c43325491ffe32b92dc8ffb02449bc47fb8cae45da15ac1ad05691fe603a921c8fef06b495447f1835a4f823f7c42b27551f9e04892b08fbf0a1496847dd8cba4bda3edc02523391f5602e82108fa70f3c8db407d80ce01f203cc06700f101ee033807a80ff019c03f45a78cb2169a2d2c6590b49168e32c85a28b4319642d044df8cb6137a26dc65b09b505be049816e843f01ac10f40a9812202a211dc095047505c6049817082eb024c0ba439980da0e621cbc06d072d029604880a48803025c200439580da0e521cec06d07390e6e036839a82e7024c0b9422180d60882112c06b0449051e0348146828701a40a1414580d205120a0c06902810ffe04b83fe8807025c20140a78122029a11fc095047d1a1632b86848607197418144e18cb6138226ec65b09b90c2632e8308860f197418343058cba0c12343c6570d0d1a2e32b868a847b025411e47d180e248423e7c7e70fb51e463f387908f631f9c3d847cb8fee1f723bac7f70ee91c663fb87188ddb1fdc37647bd8fbe1ef237ec7df0df91eae3f78e7880331fbc00c476d8fde1f2a3acc7ef0ed91d5e3ac87568e871d643a147378eb21cda378c7590de11ea63d587a88f271eac3c9478b8f561e2a3bcc7ab0ef11dae3d5876a8ddf1eac37747c98faa1f223dcc7d50f711dde3ea87768ed31f543b447b38faa1eca34cc8030d311f0e40187c28e9f1d3c3e947c18e9e1f023c0c74f0f011e863d087d08f7f1e843df46f98f9e1be23adc7f10eb519963ff86648feb1ff433247dd8fea19923ecc7fb0cc91f5e3fc86648bff1f742ff46998fae17fa00cc69900311a9e07380670d4d1e7e17f81b5050e0c723b9c067035603a40ac803f03121a9a1d0c06b07411dbe083806924051d8632d936e8e9b195c998474b8cbe48023a4c09d23a9090604e82408ca31884328471d80ea464a05bc099016d155e31185568813027c204422d80e608b2124c09d0491090e04e8242848b02741224247813a091a34bc65f0d2d1a4e32f86928d23197c34846958cbe1a52242c625090913be33084ee89e3198427844f38cc213ca276c66109d9022e037808a815f026405740b5813202d20a5c0710295155631185548abb188c2ae45598c4615622adc6230ab5122e312848a890f189424344838c4a120a244c6250911021e03780868c9f1884327417f813605fa0bec09b02f9060e04d8182874b01d41d243a780ea0e9a05cc3f50171144e0da85128e27009497e470d8c6e478a385c35d23551c1e029919e8e07009467846ff804a33aa37dc02519d11bde0128ce28deb009467046eb804a3372374c02519b51b960128cd08dc7009466746dd804a333236dc02519951b5e0128cc68d9b009466246cb804a330a364c02519911b1e0128cd68d8b009467746b38546036a354c0ed04fe01ac0ac92e70d5e1fbc37f922e8d4f4c0403c46a5a426435a351c7d50e391a86074828102b24b9c35987df0e4a4eea2e0c159031217040ef469f81d24b9a0cfc30b04e106760cf867703391a7601d805320e60964153468980d63e0c7ea9049031603b404190dd02b625ac4a8830d03391a06080810d092e19f60c581891e8d195604a82ff047e1c4c3d086c1092e00140524497812a06d417f849702dd) (ReplayFast.packedGroup 6 0x3bec00c815902a63f7c80f80b3838a287200cc01901ee444c6019118803302cc3548fde800302241c68019214e412c8638f8f012606ac07080011dee33bc01e82d7203a041c1c840019f1e429c142904b031603840239081012601ac029816305ae40748d0921501f643bc000815521e20f9c1f090eb21da01240b7400180a6468407d90ef242a03840c581ab04a2077c02490eb07ce0f6c878800121d9077e05280a70496107c108821321d600cc1bc813682c73e3c85382852096062c07080472102014c049806b1fb201140b1815b2342485487880fb07ce0f8487790eb21da05be20f842b111d058e85382850356079c082816f06020c4c0ef927105ae050480e404784a6011a041c03d01be2a8a00cc38d011208c400c827f20923da40f3824f04761c3c98483a08033020c00c8b3a818f0b04181401984fe079c00c803d0b35006616b827f01da024c0d58f5b020e00640218fa11a2e1aa47a3815302c63dcc6668fab0496031c0c3822700fe0eac1df93571f45031e02e8131027600cc23f82191f520de41e989b88033054c0f3806b00f21abc93886d90f5600643fb92c906920e4c665408381da09fc03580c71f063bd44bd8441029a05547ea90dd00a2020a063c97b018e2dec66740c7818e00ec0f381ab012603b413f806b029a05543ef8eb31d7a3c7c127804904763c24967847f270a04dc016803507060f8c07f8ce31e391f7e0aa803b0fbe2dee1278ce88fbf3ea40f381ab012603b413f91a1242a3eac07d83e11f4e2dec7d140c783ce09fc2cd8eb3199e09fc0f3859b029a3d1c02881551f52041c049806b242a3eac1f383e11f42031c7d1459b81da062c1278aa288830b5c80d4231a08e08c4852438d8112059422090a72096431c77b8cef0b360e3487741df8de6077c163872f0ea60ce21c6ccef01ce06ac0498bcd01ee0a140f3806b0076010c87592eb049608ec3ef870f259e157c97f9385233601fc1c690ec87230a140f3806b00f21abc36c87ab00320e449644cef82a633ba2cdc0e70356166c677c2d72039166e08380930b36010c8758cef0d5e01fc1e890f299df0a1403586d90f564b24215855f19a243b22cdc28503ce01ac03c86af0db21eac00c92c908560d242cd4cd5a49208825e6c285179a01e2220c165011211048528ef516770b5c3f8901a94db066433c476f87a2438234fc0f70336493a220c44101ee1a7a220c69f19de059404484411db2418416b900902a6300c83344418d3e33bc0b286f50112335406e81e71676015c16b897b02be054c6b69033206a11048088a6d04961dbc0cc819b1a0e40a4021903901ba09f41e88bcd00f9341e23f8137006608642a98678999300dc1c24b3b967633240ac815305ae3ec2680c7ab0d9e1abc3b38d00999306ac06e806b04fa02544b7843f08864892601c0dd04fa0f4403f8bcd98061aba59dc6a91ff11a7e67781e702ca022418980ed179a3b6434f8fc500ae2cea34fc1e704fa056434f4bcd99de022466a8cc900ae016416b8bcd1a0b05640a98fb09a0301f4004839499fb188433c4cf98cea17a234fc1630d3e1abc98987dd047d33c613f856523820882677c231208d33ae24c814699d303b45364cd58462022466a80cd01e603dc78e80ed0356079c035827d012a48e4216842f1e422c047924cd5811208c466a80b381da015c0594ce3885a10ac2178f211e263c940e480750d6533861ee851923560d7c2794cdd9ff210b42178ffd1ffe336e0e486b299af10b4792868f1e4133564bd81651d7a053416b8eca99a30d541d44ccf85ae3d6a601c1e7180533360748a6c9997157c1d48fa2999303a4059c0b314d9331e1809186998b157c1d444938d1e147a0b7c16f092608fa661c059249d32be8d68218995b4bfc03e416381d209f41268162979b079c13e8bcd049a3f3434f8c958d5e300e36c821e979b03a40f3827d02c608ec7e6870f25fe1a7a063c5670696031c9644b7b8ace10ac46e4b438ace09ce1a5839684df09cc33a826e967702cc301444184fa09342204b018d1e1472556d1b10a9d29b60f3860384fa1102280c79509b5094608381ab0d7e4a340a0423181da02243018eef04623dec127818b007a029435f90a925fe01e40a98a6c846342a41288fd105ae40540a9805701da377c280824b0ede061c113807f046242cc2cfc0f725d508c61e890b8844f041c0d5827d0d5e089c0b8816f0462167a3b7c057016d140613e81ab01da054c3b7416383ca010411d816300f1094603380ed0356377c13e809503120564082803f00f21abc35886b7044e1eac369928702e204ac228850109b61e543f982510551180e0d581651ef6062c854827d01da3dec127804720da014c04a808905ae468490a901501f601a4859897b02aa42d41f090af0c0610ac3d54047808e0794551c0a526aa08ea536c2d72029180e0718602949f0d6c1ac861e8edf4a543b7939f236608ec35a800700f1234e03c92450edd1bf613e824d03ca1106933823a847b1bf43874089847a01ac220808921d2412c8638e151f1e0a1c17f81b50126079c11f870f0e224b3c984926d275a0884191862f031603840b98655270a143c12b85c70ee71ab4342470580a2468234ec18d05e50226220823d010a1c1486a808921991a263fa82a78f5214a2044cf83066e41240c5894120e6))) (q (ReplayFast.packedGroup 6 0x54c81a8b7b0a3a1a3c81d8439205a33841ee847d099105b6000897b199a011c08581df004a0a140358095035605cc0b681cb02be0c7c89690f9225e49ac725843b086e44c489483dd074e46ac16f82d30ae234b218fc31f021505b650e816c863f0a140f382ff047e1c449d6879f03a20c8a0b6c1ab03ce01ac34e816d02a61f7a0b9c00112f63334023810b03be05cc0e3869d02a6071c0af903503ce0a1417f823f0e1e4c2481c92c90abe159c68b902c82e728740d5828503ce1a7417f823f0e2249b49d6851d0cf60c7c0e8817305b3134c28c410b850a079c035809502160a5424b80cd035207140e48153203e0b648c7833b0e09125e0ef8497143a054c8198525206d125e0ef939b02160a54142806b012a06ac24b918f0f42054c80f833b066619ec34785cb2075125e14a8153203e1b0419d868f0665042e0ef810b092e071c492912b0a4a44ba2bbc577085a10dc8a34577a2b610ac8a4449783560a140f3806b0d3a0bfc0b6823f0e1e4bfc9848153206610ac81692c9092e157c02183a906aa40a224bc285259201f42af83ab074d095e2b885770c3d042e50e81ab03ce01ac34e816d0216054c16c410b83ce0a1434e82ff047e1c4493681ab00d605b427e868102a607448198d6f0d82125c0b9842b052e042c269902d0a3e1a3455180f51eb6195412b918a954701d406d80310e960ea234ec153204d1a0614281e705fe08fc38893ad063e177e33d851c83bf341460185df05ae341414281e700d6077c0e3815903ce0a1455182ff047e1c3c984806b0d3a057c7fd92c907ba14462af83a683bf05640d58aa305fe34140af8ffb0a221a741ee81de8a234e5c28c810109a614422efc06b03ce0a146018d0505ae34140d58aa302da1a040e381590bbd1a060ac8d0500e23fe42ef842f1ffe4e5c14b802d286e1a02601c1591fbd177e2ef8ff8954705647f447dfa06e171e21d850f8bba40ea191c5dd050a079c03582ff036a05b411f870f0e224c2493693ad044205cc191850f0b8e457a382d39f15451b06819842f20751a767f48ffd1fe206d421b816c8bbf10b47fe459b8cea178216cd033085a40da023cccd03ce25ec000869d1db20bcc77d8ed905b203f414281e7008e3c1414a833b1e460af42ee824b1e4a08ec2b2870f26120882135c26b0cf1011e16c80fd050a1c140d58cdf0dea079c03582ff02da166c11f8ecb0e1e1c440869309275a1b043ef8eb30316011c32a8ee70496250c15e8137067a177c59dc4f90cf11f7e0f382850d8201c407e809901b6071c790843b0fbd1b0614b8f250442171c19142d99df63c743608f05052a0a1438281ab19be1bd40f3806b012a0cec16b8ecb02aa3c7c59d80cd01ea3acc0c580471dce0ccc17c82d9059e3c8c66e8c03231e485c110855f0ace0e9c7894cdd898a04dc01980350226085c30f85330aa22f361d483ec96770cec14a82850e0a06ac66f86f503ce01ac04a8b3b1d66062c0238ee7057a092c2dc8267047619e4967847d270a04dc0168ce296770cec14a828503ce01ac04a809919c62cea382c05700ba3acc66e8ee68d8306ac0f3806b02da10b4790859b27363b2a2cdc1e7050a0bfc11f8711275a041c24b81d10f3d0bce75e859b029a2f34179469d999a0a144bd80010d3a1c149ac86c08e0b03e438282851a5134de7ef815b222934a626c80f900de0874045867d033a0fa469484ad14cd34a67d4804721391a76000897b199a4d6434e4cdd8316011a34ec2850d3a1b0626c8fc5208a103c7b4818f008d1a7626c828503ce01ac34e81650cfa34da34ec4d901f201bc04a821d234219f400e803b0d3a34a414a833b05ae0af40d5824b04764b3c9cf93850d823374052814d1eb534de7ca8047210d34a67ce804721211a7624b869d020a011c7a34ccd92f600046ee90471bc234a4777806701ce05640af815321523f4485a9015021a0b5c9cb90ad216e33342168437216642bc69ac3dd23560b4c16f8d2f86c234b61af861e999b06ac0b6801303ca34b4836818725ae3332696c095050e497a694c00126b234a20b6c095050e0bfc0b64d29800225ec26c906d03ca411c7e88105029a06248549015092e0b5c8564d25a4860882690ca4f0705347676c840f01c23da268cc13709f2068a68bc3dd074d09b613692ea9a2703840778fa69a1f03847ca4d099a12041424b80e11f3934260708f4685e73c141798ebc9a0f114426d4c9583c632546d94cef8faa33a6019813099af0cf433c4ccf80f64ddc0534ccd8cfa33340c58f5a999b061c4a1818b1ee51a767b9869d1f99332e02b92ea980710bc66b4bcd9d960b5c77d4b3b96764e12551caa305792dee14281e7012a495a59dc2bd259e2a8e125823a93730a5c15e47df8bba3c92369c2ff13351aa61ef80868b37062475e44418bbe19e21c9c0fd08950e4600d924e871b01c40e280da85c703d402c820a84a30c3c2dc8276847b0a540e4921c841709a4975401983ca08ec11e820a8003000400c90e2846301841c14227838a01c435941df829600d48d5401980020064866416f8eee10820b1c2e905c6187a044c27f0aca1722041c6d302550066000904d0462079c13f8019049e08ec9cf80e3012a01ac00081ab0316166c8c780830076012477d91012416444c215910907b6485200cc0011f2a08c4000808902ca) (q (ReplayFast.packedGroup 6 0x21ca0c2c07103093a963f187af0a913a8631a91e29d3f174431d86909d2b18ac3224e938b6a1082748c3a907dd3a2e02892149d0f14bc2a44e838bde17c47004e818c7a0ca434a4e7f8b4248f43424e7d8c521912233c5f908ce153a665c6750ce6068c66581a09cf314cc2aa4d3d8aae15540308d3c9ceb16d405184278fb21ddc2134e6f86ea0df401c4181803e0602736c05b016d0b2e09082ca9ccf1f5c8ee82c69a4b349403e4e5f8cb222ca3a5c63b0e95396e12c8f7e9c0b16b47024e599cb23d742088f589cb3105420c902a9cab18d43274e4f8c6e193a499c4ff0a0a24ca726c3f922d1392e28c869691eb16d447a4e498b7a0c4c34948939f7e062c79f488d91262232723c2c91c671cdc3f68648912716b44494e258132007404e802f042e09da711c099013a09d413785bb1bd9387e3d987329bef0c2c04c809d056e37da6a9cd530cc93866397932e9c2f14bc2a54e15846637ce6f9818b1be6026404e81891e7523c625a87f50fae1e2c47848f58b5e23d2709c3f90b41383e1fc84da9c1b12dc228846c9c17027c04d8dfd89ea37f2414ce0b024604a44144e0b9022049c4274e09889e129c2364e058a5e08cc701c3f90b4938062368dff85921e3639b878c9a330264016801d013634640ce4dfd88b213ca6fdc20b04ed37de2dc82749beb1f643d985489be7026404e809b1ec2063c7de4df184ee37b600e802f042d1c3e38785a29bd319743e54de78cba36da3e7c5310f9d378e16091ae9bc300f403d93770fcd377e25a89069bb71aac2364aa395461f5a6eacd3708d5374e3e585f30a9506367f0904f031a3e5a6e8c29903f208b26e3d3c31b8749140a04dbf852636a26ddcae915aa0dac5624db78b5e08cc3f992f5060507fe0ff82010c3d36a60f8822c9b47167c187924e9b3f025c21987aa9b370a2c0de92bc9b2f055c0a2475584964ef2022cf9b008a3f923a9c7530eaa1cbc3f2916c900320043f04d93a302191a6c7c52f0a9d362620a84111e8505ce0b983949b073d2c0ab8f3284d710ac1dc826b07351aee01e8415014d100e02e813682d70a5415e400b886a167414480e5082a029c35d93130eb21004201800b002e0c8c0b5823e9aff16742e54d7d813a0a6c06d4d798206041c79a4d738b724baa6b8c061007135be29c8d6d8c7e187a6b5c4390ac60e5a6b4c1ad252605126b2c0f525d50d0618983409abf113c251846c9ab7113c251874d08da1e1c4034d598c72193a09dc10f02f904d609d801f0269345e2d88d169aaf11642414d5586ba0e926a9c6f1032135363d887c69a8b16dc2f44d438b6e19e269fc621061e16e433c43898cae1f621c0c38100460e2269ec357070534e632b8d378f161fd269ac12908e134b627a8459090934a62d584e09a3b1e143d785490bf211aa68bc36f0849344e22c84889a1f0c5c1834d098fb21f242d243598c32155c2aa806106b20e0a682c7c30e2d338e39e91dd268133862fe82c899bf024c04a865499bb1e942944ccd86f24742601c50309bd125e0498097092e11443cc8aa38f0e11b2536c6290c9124f614d8332924b0dc43ad877c91e31f9423685ef0c9122b60978488911f14dc29a8038911311642764803856250c23efc5d501b51e7e09481908edf12942e3470f8f921f62382c705127a16b44784705927a19640498097012a19943f987430f8616942fd830911591b0633285eb0c911a9632e87f305824bd4184469da6961912340c7770f351956160830889c3025c04a84e08b8f4d2c32445778ec21e64287c7e50c91138629785a4892f1144270440f80d61d9495b9217257a003c1104323812e10d43d5431f803e0842179c35507b246aa169c05b249d09b61cb826b911201f210ec0690932200c8da81468417188c10b41df808603a41e5807c83af0a0419b93dc82e7222403d416d837e04540be410b8ac61722057c337035e1a9a054c1b9028101260728049083e02a2012c17d24aa04742764001800225ec01290a5015e3bd40ac815f02a643347ea90dd203604349cb90df05ae435414580e7209206ac049806b1bfe37f40b68f83007a042c86d8d3521b210dc3d586af00fa0efc870410b821a4e5c86f842d021505b6086939721be0b5c86a828b01ce41240d5809300d637fc6fe816d21b634d486c84370f561abc0b9807d00820b8c839417380ae0ecc352416d80ae03d4086939721be039c21687ab0d5e1dbc03e8041041641ca085c7ab0d5e1dbc03e40e180b64baa057d049219a136483980f900de024c0359359043a3f548d0808b1f06056c0a6804b003e015486e901b05ae4e5c86b83e907c243542bb90db0516107c4474025804a039c01280011a3a0094666897b0002042c0b680dd26b20384759805704da1a7c9ac8cdf0dea29b4136826b015d05b60f382f302da05cc1f48d3682e70374043804f1a1d05b6037821d0cfa0674684833b03ae28da085c0250002344c20780ef1e3902ce1f4808a808f176c33c4025999a0a14035809512f6000402380250166365c0ac815f02a641347e290632012043416b939720aa41940d7810b20c234d482d8437231e485c14288470bba41a2085c1591f8a054c804810d272e149483240b3808e33344bd800103be042c0b6817301660a140f380950356054c81b90390b8e23742b2850e82e74e6c0e481ab02be) (ReplayFast.packedGroup 6 0xe274dc6291d361a123a4c1f90e91013602683c30a8a0dc2884c4eb0a3527ee4fd82091415438e2dc82bca07b0a4c1164faba42a3e0e01191aa9d4b16c42a448378c5614b4752864683d715b47c1408380e201bc0f580830756032c7d5883708963b3241bc1eb106d3eae03883b9077e438c81e486788a211aa0f5cfab0756133c0f5814d0106219c416510188a2417287cc68522ea1922879c2110ab543c631290d98c42131a82ec78508d54156231861e9ed7063c0c48f6aa05f20b441e4fab81060eac7d590d89f4b449488b859d21a11a860dd85218932050a1c8d055078a0f2c8a840838d420e44871852103d601c403a902f02060564073803f075600ac00d9151079644cc03c83830d6211940414391a1c607ac06a8075004e061c0c4839102fa41721c8c1eb030e14841e8818f00ea0e447d250ef862e4302350c5250d4140ae30c84888a4301bc03a83ab20563c5c267882d1f56149478a41eb8756032c22581eb0a4201d403790f121de3c1a878d0a71e220eb479550ef9e2a0f0c78d50a7876e429a856c4fd01aa01c4037802b004e198436b9411241212643ed890e8a4342b41e583c50a420eac03a8fab22a142b629081eb00ea438c82ad13307a244da7ffc5b71cf1219e24c882a8a430efc1dc83b303d60eac065844b228107ae29083ab019600ac00d8fff070611fc0f5806f075600ac00d838308fe032c43390ac85fb0a3417e4fff80ea01bc8718fff1fe6415475d4fff9ffe1482876c7370599161e31686488a43161c87190ed21b201d40378f150a423c5a876d0d500ea4192875d1fd0c8d43a61dd83c71e0d438e1d58faaa1b301d403790d5238643641da8f2aa1bb437489a83d3226d43761e483cb22a939761de8e71079239721dec3b3077e0ef48a150d980ea01bc8e18f2ea1af079c46e50d5877a0efc1dc9160a19b0a1496450c784ce1f52860c801268542e678d83af1e2142de013801b0c4a04da05cc0b90de942d678e84191d6942ce40d8e339c664d027ffc47f1ffd42be2f882c8a0cb41941e783d122a941968a683d322a141561e88ff683d70ee483241e983d607a434c45878756032c03786a10b0e4154856c44b1d7d42a63b192b723664af40068142a0ab161c35083ab00ea01bc82a8fab1e29429e1d88f0aa14b14bc2d5854aa13b14cc2ab50558756032c2c3844b0d4220b4037909d20aa3c9a84ec06f0d420eac41694011e160ec4795506d8cf20cf417c506986461aba833cdf90e01418e14592468b0f161c35083ab019601d4833906307a60f2c834882d00ea50047d59132a0d3112c8a65063875620b482a9062a0cf0eac41683b3077e0ef483384cf2285419e1de83bf0b0e1a841d5882d0196500422591608b0f1a841d580cb0b0e41961df844b20053fd639782cc8b0f20b406a80751fea3fdc2c388771f7e14722c3c58f10f9160e2c3860d0b053d9e0d68f328723032c1c84e4d831e06247b346a19c9a0f441e786a10756418e4168075099e4552830d2710281350e3118d42a0b718a43424e4d905a393482ac4bd09522462726c0750d4201bc7268f168d4320b403783b707720ed43508f2e9f7f18ec7df504d80561022822c7e31f6f1cbc1634eb7a6b6192a754cea91d4e062c75b4ea9831e06247544e4d875620b4267486780ea01bc76283b71d7509b600b800704d920b68fb8867105920de03a807100de3b4c1db8ec8905b3edc822901f23ee12847db843d0c4201d4037881f104213141f6882b104e0d9c227846b0f061e540ea880f00ea01bc21e83ed087a035c065807500e600ac00d8823070e16dc2f485e1057a4fb4187867909ee20b47268836a09716dc2aa504986e21d6c358504786160adc1a350458886208a80ec07100de407281dc5a90cf140e61dc83b71e6140de2dd8678a06b049c2384e1f9c3e0b1a816d3e7055140ae81584ad097e2382815c821095220aa813c07500e201bc7968ed109223c627dbcfb7203f18e48f14fd99dfe05547634fb781aa3f6428e8fb6a03b405475c807100de406e0a68ec6a02b054c0ac8faea02308849248146a0133b340a68ebe9fff009c00d81369f6f20547db806f1ffe3eac7944fff82a601d4038904320620efc4364fb7902a3f6426280d50a3a009c00d81371d8701c40378fb71da205347614fb780e2054c0ac8fb69ffb3fec85f90b10ac643027fdcffb22ae15948ac4ffb8ace15b48b34ff1854e47b27f4c5bf106d0a9e1538808918320840ed88c09f67054c0ac8fb29fbf19e427c83829fb3395440a82f710cd3f5627b86789fa3049c7d3878d2681219e0ed88669f7f01d403985d10b0d3ef629985849f6301cc038832905d53eae065844a9f4f049c6af4fa3a3ce18d419d864e9bf719c46fd4fa18d6a1d8c1dc8395001201ea34dc69b0441080e30c861d04053e760df814a9f2b13dc0d34f8f83c63e0e14682209eff32b43bf4efb809e3bea7bdc05524693d86067868f0bad3d7631e869289d313a49034771880217243d087709eb306cc08381469e4b0d9430f4f21804204c278fc4eb238d3c1602f8385070e11fc1f84efb81e6021a77bc59d0e2b079c1108ef70e1108ee11d87151def1d3c2e4413b832a04ea77ac36508113bbe3ec87c90b413b663e4879a9d971f0c3964ebd82960bd252ccebd12ba049c52c4ebd824604a44e948738412)))) (q (q (ReplayFast.packedGroup 6 0x34b41ab805f07094a6e2db929aa263171c3eb85f1226141961029064a5bf28e40ed8962a25718fc89552dd89ea116496dc06100ba1222879c5b721e54b662db85e0a5af140c91e4d938b56364c743528588a631fa91ed285247a4b0a96ac5b30f954b4e2278c96a5a3082454151b1a3623a1a966c7a10ec94b2e093846ca593049c92051e98d0a47a429452c78e6e45aa962c62b0b8d4b0e2df862f0d094b062288dd4a57f0dbc68e52bb8b5a3f3295cc12724314ad624c8f4c88e337fc23852b18f7e1d92957c5050d094ab62508ea08adf14c42df856ea5574e642f452a98c7e0bc2953c2050aad4a9631c84c923c54a8e050825ea54337fc7d3529f859a0b242fe85f108de1514323529d8c6a1a42777c5bd1ddd4a6e8798408a4d318ac93452998b7a4a5e15285e6a5271024792c3631e4943b68768664a5171f643e49284a513081484e4b518b562d42879c037004643ca942c5310b7e1682212c0a308494a0e2cd85e305262da607e82bc96ab2da42d985b116a92da65b485b518cd2d462d785ad16a143ce1b2835721e54a060949218a4ff12ac63e4423887a108a93ec129096a486293dc58b1d2948667419218a4f3128c62d52738b5a16ac63451e98b7a47a2937c5ad0b5629428d4d1a9081149ae1ab8408a4d3162c32352678e6a1cdc3c586650bea11ba41bc5b1106d498e31e869499c33384237525f83aa296a8fcc5ad23f1497660381d514e934de69b84709547113c551525b8b62171a92cc35d0811495e1f5805507e1494e2d587ca992711442278c92a49b196429785ab1ddd490e2c78b06a4834194324523f8c621434452471f813e00e4098871ea47312f426089b4a46f1414649523582d2195272fc62d1cbd48ce01a923aa45f03649e0522d806a008c09b41a58806481c0d2522582420b2263cc4ab18f1326e2518c9aa4430be46d8521f8cb214c43158dd7241147ae8f580c6a43719746f151a986ca0d5c2aa4201840207cc2ab518b8b7a462a403d1a9100d486632490798fc61cbc3c29078a42717f42365045a08a192a908c657221148263f18646a40b1f8c32550af8f961f5c3f191dd215e191a901cd3708dd31de281850518ed4806094812712c947e62988d08a0cb3fd43f147d3a0ca1f4a4aac129024e25528eac503218147460308216a393008c10b51c38c0219e28e0c65523d64cba400c8010c9115be1c7856ea37f14c42df85a6a36f14148f78d5e9fcf1cdc1644fe3841e156a7eecfdd1fce1a0c7f151a98fca4d0a898d1dd059144263e587e3268535a60348d68a1bf159c74d4d098cb2342273ec6570f961f8c73e50dd8fc61912287c62d0a1d436e1ee8582a15b18d434a50a7896612d42518c34a12312ac4e74ee78a4e3b9a83ac6590b5641d283ccce108d941d62978d089aa704a46a94fcd8cae3e8631485c69f3b4d2c3254f6d8c5a171a773c5251d2d397e25585c68ee310d43b848378b1620da6fdc66d1bf536960758fa09b4703c41564d9b80d6366a135c0eb04d508760dd821c9b330a1c9da410b8872042a0f7c0eb03dd363e2d58d8e9b2b10f48984d87877e429a1dec3bd21b935ce07b8d7290b703b442d4d85886a215a42ac43110a9211e14488468ffb00f43fe49298386442248bc1151f39241607b8da2856b01a415a47e781be1f9a479c0930cc2025c6cc91c71b2a02546c393811b0a4f546d286130c1646fa445c661030600d492a923b0382021242fc0d500de01d437586610cbe42b428f86fe89d3070c274469f8cba397a270c0570d3d02be05784e10122025c2dc85b72392084c7b94839a5de102422c871f86ae1222270c4e1015e024404a85b90b6e084c8e18f6c89c316e43a4871f12520a74204835d0cb216a404b80950b06470438242198ada09b2057c4e1043202bc07b85b9012e025442f90df0a4a436a057c71f0b72222c2d485b70cb2025c0488095015e437c29288f2815f4bac02b8059009e008405a824305360a448e18187012e42047738fcd015e424210cc4e1120a03dc2048037004616e468285b7043220e2482c5b925d6238e0118408907302542db91c320f2149483a471f911619cc2d48097012202548db85b7126a082412e871b0e2e1c7c3f287950ef210941b3836f06d624144718839090611648d44839898a251c48b9171107134160678929848600dc20444e1911619cc2d48093012e024404a84fd09c246dc2db89350412097438d87170e3e47743ca877909be1094494836706de241422c8d04a39316dc2dc91c290bf033c12244e18b7216dc2d48091012a21d442f84e1238721d4104885ea38314c468451bf8ada162438251b78b7222428d4c097122e45a4494519f894611aa8cec65d0fb14656104825c9a0b122409082cc91e71f643bb8422911716dc47785b90b52024404a888b041223cc270c25d1a0a13828c9c3291eb9462e1898f5ca31300cc00f8216a30b5064001801102e545de31f82f122db186c2c2516782a6418a8afc61d05e102be0ac803f015d456e1a583988d3703dc05a426d84da1a6a249c1c90925456602e8138a2934464893859d21a5363e1b78d8ea28f18cc3168631197d44c61dc8390a1ab18fc299857ea0cb41948e147d3a0ca3cac3e98f2ea0cb43548324d5b8252356a897c36f06da2b0a274c11d09d144b622c84eea257187c52791298a76) (q (ReplayFast.packedGroup 6 0x3c5aa14c2f92241509e6b2933ca5a713dc9695425a1f6447c3419122a5a711840bc8ed9881213ca74dced925a6320a0bbc17709dd2a1674d8a84a84709a487b542195a2110c57051eb846647aaa0fc63f1cfe187a627c505177131266268c490cb216bc9628c4ea83b4cbc9fa541588b24f329fdc4bd17154f1e17893c58232187a9cfcb0310ce2bba73ec0cf019a0cca2f2d4190bc909569a190c10fc64fec39782c704aa39f2877ccc104662f4a7efc64b0fd61ea4294844315c5359602d8fdf1aca43ba74dce9b15294c068ab903922c53be61db83d11df100660208018a1df3f7c2cf8d449d37163c5484b4b96962dd25b7cb6f21f139fe16194149c4f01cc06b93c48b3f016c2cf4b6f9cfe43bc592cb250b7e2c9a5b6d04f27c2433c71390fa96572cac5b78e7f21822dc42df8b6c9cff4e7c59b4b6f8cae3a6c5b88b5716da1a2c99485310c5e4f1c73f4b2b96562dd45b78b590cba4c02a0cc0cf0bad505e2818b66a817145c22c940aa82b0b1401c4fdf9fbe09a405685b721ef112c2f450bf9e62410c87b87f1217d21b6041886ca81f0a8411651758c5245d2a05c51709ee13cc0bb851c9def0a3477b4c0b8a3a2f2e06c85d68d171a14345862f17960c5c60550f98c5243e2398d32f0b5a1cc29e3c8090f5245cc29484130fe52e1e5c393c718253f7e02d8fdea80f05e427953fda7fa4fe440382c117094fe616093f8970f304c5c38beb182219742d685c6a807071419950c1a6863a6c3f587a9218214a2a00c5ad17a14ffe22585e4a7fb195c9fd8c0f18162fa496185ad0d594fee9a18e9b0fc61cec18493f9970616fc5c050c18cae18a486083170d3a4fdc22185ad17254fdea058ba0a7eb2f3c2df8bcaa69316b49a44fdf861e16dc31185570c2614d47ef53f187c6407a9f7c93109fe24729f6d207080606729f4c4f922de00e40968484a7cf2ec45d1836917294f969978bb2a7a7187417653c9a7a64f229f0d0fb066e43929efc31706054f764f693db89fe27928c2c06d23094f6602f81368927124c0e382eaa7af2ec45e08ba309662e529e9c50318014f465d3850d1751044e08881130c3d4f3e16282eca79b13dc27651eba65e0c5c8f553c997d230045f884b317b94f1e3158c0ca78b01c406a833305d54f0623084eea66b0be499a4ca18c563282403c80720b549fe0568274898712d493f44b98972130c4e753bf896a30ac2578c7c96bf2d7c253898ea77b0fc492b91a0993f18bc64f53b985f20baa847c2f905e1421e837908f0b3a421a2d0c52f0b4134363188d0ca76f2d447e6532b8c7e1602647c6570cb2323a942c36f250947be8f787f2a50b0db460f4ed988a24a12704ce0922e131e625a8c7889bf168476c84de93531964995454b9352152a894c539225134363c7917308a6143424e91ed027a34329dac5fd09b94e8e2d993a29c131f8c3f087850f1e38229d9c78523d120063148800a74708249d187d6a6a313f49a853a38f62477416682c7024217ec9d184889c2f16ac70b4577895615da4f5cc0103b627aa9d8c5b30b562dc29d7c2090d8146062e88e9f0bc608f42f04e178c8a460470b46818f1e1f82210c6810841140628087aca757146485653a989923a829d3c209152d1ed60b081a08ed71dac3da53a5896e049c909c7d7235e1e1c90953a386ce153a9d0c5030a0a27729cfc5bf16694e6e29785a2a36319648d853998cb619646544f259e4a48ea9caced90b414e4603a80da96ab08247334b5196a22d529c1c5e909b20fb29bccd2f07514dde0d081a326eb015c09b5373939a4d244de536f8aaa4db60308210a2eb19248ba86868aef18b42bb53638b7a13f494e4e099c12053424e51e98f4a20148f451ef8f2a1372259c369088612cc8f78866a3d318c428291e89c1b196c32c8c609bff049c6ff8e0ca6c339bc2aa520d80c248341c1535f806600dc23152a1824e4a829adc44d09e54d5632b865919814d462de86908edf18b43b7534f8b6e42729a4c45107f212cc1b4844308d610843bb8788a67b16dc2ae52898b6e4a225add1d30c912d365a685b50b5a2d6a5a6cc550b5e2d325a5cb4b0b1e2dba996c45122f14c9601080370705440688093249adb188c2998d6ca61b196498646c18d821cdc99682c6a64b4c942d685af169d4cee575858f15892cce2818b32a67314dc10853378982276a853d0a7136227642568c7ea66b052c1755333899e120a4d8c4c1095612f44d853318cb6196465846c18fda1b02996c5f70be2171a995c7f30f2a45e2749c6291c8d288e5118e9296b34cac2d685af16b14cae5b985b518e530de25584bd186d4ca699485ad0b5e2d5a994cb710b6a31c288bd117220a10647cc532596ca16d46305225889a17f4912523d87f248f2991c2bf058d4c862db8cfca63f183c23991e2a63b163c908531b84524c568d58584a62304847235225a44a1222987d1ad04214c3632b865b19654b0632d92c0a617141429453078a661562982c49b0f331e443cc5131a26217ac2fb8e46a60318ac34e4e1fa3061f8c2fd8fb6935317c470f4961935228dc0ed8960935307540e989a8a5fb16dc8d44a7d9822075453e52378a0648da97cc2930bc54bde31f853b0c3d4bce07a85e4a5e3082454a52e9888614a2973c591155d4b961e683c7077644ca4fcc1d313f14b8627a84590906) (ReplayFast.packedGroup 6 0x16120b7c45908ba481a015cd65034a05bc187802b165e0be4592820d041e13e468c8e2728592cbe0d28b2f05f2389a597c16f061e00ac68c85b71aca13e41bb8b2d06fe00e409681a6965b14dc1068556846b4e040f785808403080412441ef8ba60922015c16f0b6e2cbc84e820d041e14cc7ff81a51aca34f4187921505f213441c18355005600c42af8b65165a429c15c88030896433c88a8f972236443477f81a90fa610540f78c1d046a2e22597c16f1aca2cd4106830f0b6e2cb415c82b1165d2cd61878b3496cb4df412480cf053a2d925b7d2ef01092d9622585e6966b16dc4c78b338a6e144a597c44b0bae1782596c2750492033c14e93fe964b16dc13b82790ab60ac429b8248950b451c650498f84ee09e415882488d97141434442df85be187a12dc23304b51a2e8468f9b04a6434a0b7c16f0d1630dc58c468b834a1b2c34546e3819a1c0c87b46cb936205ba259d01520363ae215ec6e50dc61b2a12ac2c1164905be12a816f0b6e42741028b1916b21b0212ac16f09660af42db825516322d644c78459091215542ae812f267109560b784b316322d644c7926b04a9288e32e865917a1263e98685c70c562c4a363c65d13f905e632d865d178505be25981a50b6e05e47ff909d06ce0814935816f04ab502ca0a416f8cae1b1c55f8cb104aa4ca45a48b7116ae2ca48ce844307f205ba363c65714da18a43f1872f0d8e4cbc2e3886d8b6a16bc5d046c794da1f8c397932f164e4aec58e4179834a05e4345ca95157e1a2c555417982f212cc0d282bd0b6e47ac53687e30e5e1b1c597855d0e73081499746c7950a2cb45998b6e82f3195c25981a506ce05e454a9329157e1ce43458b951746110c4c783f50f961b1ca0a47398cae095612a868b85821a2a12acbcf17462f041fc898e82f312cc1bf837706ce195c0d282bd0b6e29b43f0917310da49ac5118e0b08b2505427984fd02c205e487c91ff007214dc12a90c1062e2a149fb85b51f41095653687e90ed21f8c397873904aa2ddc953932e944729b43f687570fc61cec3978a23165a2cbc18b833916634cbc12680c6965f2aa45538a9b0b5e4c72596ca8516de50c418b91750a062d92511ca6d0fd21da439c942b1f991ce65428738931f2e545d184430b6a288a479c22f018d1ce65978b2d166a0f5459846c789fa3372345caab162a0c5c6f344b38d8e2c643639355034a4ca43eb91dd0f9620144c785b725360d64479855d040a12cc9e684fd283a1a2a259d3c90e7232c418b84b291e716dc1ac929b034a1b1c99493550f9620144c782bd1aca0d9c90685570a6a0e0c02f8f77279a13f434585bd11e60e4c2cd81a69eef4d5499487d70f0e4e7a7b9cf732102093c8394e5ba186396c8374c49813e50e2363c98f0d8e2eb62db88f296972d2c8648f9104a6420a5c3cbad0b7e2eba5a5cb4b049a09647c34b4b9eee093c83b4b25862e0c12478c05324291b1e0d28703057a35942db8393131e4a6c3638b8706b2166c0d181a7021e048490393cd09fa23c45928b4b18922cae2c78b12964b2cac7ef8c4891e3195c5368629218243e43f0933b22e647b418b93f7164a16d44784b87834a263c363929b07261c0c15e8d650b6e0d642cd8b8714da1f8c39781a3034e05840878121240e4f3427e93f926822dda7dac17927813b3e28e84f0860708cc181498f8b6e3ffc906909c8e27015490a42bd857a13e42db8713241a3ffc479d0f72832178a389c2bd0e251ce69948bb127ce4b045e047138b6e4274767941921ed1c0e06c924a857b1c0c18f84f9034a13dc6b282bd019a4fb215ec4f909ee0c7c15e80d927d91c0e0d285b7213a3b3c363d4191371144e2db8556834b0c3419a8d650b6e188c0d284f90cf2198439c824b056e36dc9118275041e0834042938104924f54919921507ea471c91792b304f61c0c90386e50d8e1c4c28d843911e64c0c28992288e7316dc27c898e8dc7086c39c824f0dc5263e311830d0cf2184c40592510ab506961868d650b6e188c7da898f0cf2198492882b7244609d4042922f24660692928c30d0346069c92887d483eb186c0fa936e931f3ed41868d650b6e263c15b820d282e09d24c7d0a7131d27d606793fe933b0704903498f9f6a0c7c2018fb5063e13dc1028d65033a058490380cd037e02c422584d11d82263ca1e8b5913ee276c9b989ec931f26744fa898f238308cc8e0543d8b6e17842de93a121f10c7e019831ea87701842aa480b90be068c0d3809b24a2043c405805f010a50e61ab8038a86f12d499d53fb896a4fea9ebd23b0a6a0d5c2ad4fb59d9e16dc84e941921ee0acc2eb4ecf8b6e17841c985e29d8332ec76081531f6936de15b8278997705340ac8ece89674ca4259850327ae22942f8862f1b6e32eaa1ac3830a6a155aa19c2b704e2505e1a18b6785360922259cb5716ce2d74a0b84b2a8632c945918503100d494601b803324a25046a088084a73b4e74178533389f24ccaa16d16f2665509e30a8678a3d711649994cb196ce2f048f58cb0896712cc5a44b6596ca16fc5b14c9fa28e327aa11c29f04593596a118d650b6e509c02c82110a6e15529fec2a30bad4fe659593fd04aa303c1198b8484ab43e49fc8254964314145904b779702163c5bb50efa1de2dd2a15c5b51561508e0568d650b6e508c2ae4f178762))) (q (ReplayFast.packedGroup 6 0x1f8c1bc872f265e21cc421830d0cf216e442e412b81ae3a0406b812b102a0c5425684ff010601c4037852503a6076c460884d119a13dc44b8fd1118e131446b862d063a07640ac814d07c63b3218ac3151d0204e218ac4ad00e201bc18a8e81197604fc18ec62d1c650c5603291e2856b0b0432e84ab0c5a161c71987e302421cbc3c28d2d265e209c102844f0ede473c6eb85a90a8e0d9c295855b1061077632e8083104220f4265862d1cbe07641bc88230b6220c20ecc4a10c8238cc26581211a2504ae04180d700e201bc416831d107a12ac31685871d021f8c3f087ed103e206c397878f0eae0774719932f03aa076402583150996119409586d10daa49c435a807b056a3b4218ac07300e2409c85d903f0fe2325418a8338863b20b406b831d1d0204fa18ec4ad0c5a3a0476181211c6604e60ed889681af125403280d702720c7425085870fc245cc03a807300e22204282874d21f20c4c2de82f50c36162443b456986f216ec73c449580ca035c09c831d01aa147444084a10b0e1f848b9862d00ea01cc03886570a0a1d3487c83130b7a0bd415f8ffb00ea01cc03890b1202e15a424a8698863b04e406b84a1063a048448e86291c66228218ec0d70272035428e831d1d8620aa18ec08311c2247431486570c82128448784cb08b213d4244837911d6496c489413981ae04e448c882d063a4a44013801b098a04da18ec139105604e448c901d05ee07a60ed88c8827307a409c80d50a3a0c749198ec2863b20b4282831d03b6236a18ec2f7203907a606b8027003604dc0f49233098a4a420f4c12100ca01d40398071105a252c31888b526821cb48b9874d0d0a0c4c2de82f50c36162449f92c3128904fe0ed88d6827320f4928882c81af035c06a851d00ea01cc03881390cae04fc314831d14da1f848b985770a0a1d348139153217640fc8d1828b092a437c08181b9029e05040f48cd48aef0c7406b807100de3b04415431da07604fe09c813f063a1414256902e863b019418e413f8272035c06a851d00ca04fc18ed1e3123104fe03a80710a0a20b4813903f2346053c41e413981ae2474038806f108212b476040d780ca048406b891d027204fc8f1894a827f24743168e33117504e6256884081af035428e80d7027e409c4168071063a04e481f815310790c768138631095601c481f812102a642ca09fc82d02422464450903b05823a4a06bc12100ca04fc28288a105823a4c06b413fa076035e8f1923280cb18e4032903b01ad04e6256883c80cb019409c831d105a04fc0ed883c863b18e409c863d246504fe46b882d0c6a236c28288c8827304fc09c863d121d04e6320807100de009c00d831d09ea13dc09c857709963b022bbc80f24fa209a18ec13f0c1e13f477841d98206115c24e41cfa046054c780413f827e0354032864100e6009c4008313266904fe032863d11b6076c42040658c4e4134438863d121a3824032891d1262210422991710fc61f84397878f093a053495940659c122434438904d066a189c032813f101a20ac324880121f21f8c3f5828f0e5e1ea40e9852910a2073c0ec842f061a102c9d68f87063904fe41a863f100243e414783350c4e04fc49085bf124d04fe8b881d30fc21e3c3f1872f08a615dc24e813f029a4d049c648358c7e20d47f490f89c1340ec826490da09a40ec48680d50c7a1474818490d81aa18f428e8871209a243431f864100ea01cc038806f004e006c09b84cb217640fc7969153200a053c86f8834921b189c48e890d089e3824420530396a2171a975c08311c20d9c1bc8837122540ee25584c110553e1e313860110be19749a0812711fe171c27c903a92730b0418248fb89823e1a473c5b11cbd21c6826860f0c7a243c43885050106239c92884ab0b0e1f8c3c2872f1f4e243427a92b3024212241bc88fb127222ec2d8865d1cbd4ace9a088baa55716c490850318c1e40c286fc56d21bd4a9e1d99140921f4fbc2828503121d4a4604188e6a4a32104282882aa09b18e406b503189ea3bc682684ec91cf238428288e681af40c406a807300de035c41e863d0a3a48cc0a98ef081af035c06a80750c7e18f449f851d2466175c7fd504389f2475a818c0d500ea01cc038863f0c7a24fc28e9233202e40c42b39042a4970de482552339296141448c522f8cba0b0434c4ddb9bb61912906c5b9056e178a8f5c7e30f0a473a8cec07500e601c431f81a50c360bd2815c5bb2056156a8a3c5b722030de473c50c983fe0922861c57b281d368e1418da29b3306d46cc45a18b561682860c5ab2735350e32f8d429d0f16ac7434fb589ee3ed2596c5bb1659288e32b8a229aaf13d46ab4923851e248a854c0692521075e0d781d69b4b01a485447f78ada17040f5417382a636941dc91b30fee00540028172a107014c8f850818a7246aa83bd1cd27b141ce0288086a03716dc8c0874aa02b04a49a04fdf80be0e0a7c8c2c11f0f048c7234f77865a0cac06d4f17a5561782713cfe11dfe053c81042af84f209dc15782489acb016c02f819c99bb026c04c81a29963026c04f84f299430ef47868f171e5d327e04d8099033930de3078611023d2f4607992ea978714d41bb855496ef31242794b71a86a15725b2c61b0c1a0bba59ad2650d612cbe3148c9e8af315e430f4b258fc644045a641a58c7e) (q (ReplayFast.packedGroup 6 0x33b266cc3ab0c4618941c083ab1cd20f444298cd89bbf189409a82f902b234ea6bfc2891afd0e5600a83949a7b07d410949ff81ee112a4d4c9a903b6074c4ff49a992d607544a849338a363b3c06d4911823605f2483d2d1157123d69f1851c91d316c459e48c98b621f2a43dc3b9075a3c42435c0f9011921861e1914c90a703e4045484f9a7a0e02422d31f0991017e02f810d026d20ee79483bf229d20ce00e802f11e920a62d689a8904b14cc2e8863b1dc215fa211c4230bcd143e28787a6903b24cc4884811889e1294236467d8132026c0ce884510c2385443d44b19ed62322237c02d003a11bc70584b1030e04c433e881103a612c2408c82f104a0fe441d467d813e026404d867d120e063c7b444b190d6026404d88290962067472681210d3e204440e82c1111a46ba408c86b098220a2258c8110962214a414c099013621140ce8e4d024221ac446913088df21ac04c802d003a026c09b819d105211bc408884f09764862237c01d005a04dc237809901360674414886b1be6241c47488331bbe19642cc87cb0fea46bc3eb87e30f160b048ee929f113d23a604d8099003a00b409b819d105223244358641099511be474886b003a00b409b8099013606744148ddf08de204425d884e88df241c6f985b70cb216643fa91af0fae1e2c2fe82c123ba0b34102855d06ce11bc44f4907813e026404d867d1f8923a604c809b003a00b409b819d105221ac7dd890711d216b48984fbba43221aa481c123226120ce41984bb1205094604c809d04a123d6108934e911b23d44464fb987f216b49ca84da9dc33ffc2db82b50bc13b3e068809f01363b3a757c253049e3f2a756c6110c3615fa43fc99f21590e461df839090d721ac43f499f81a21c6e705851884b716bc12d899f0e35137622984dc9c9b0c3c68c48c39c9a230a755cead1dc23aac1268eae9dc3093c1298ee09f6f0c3c13a4fb18b6e178a7c3c61122d93dce79b85451e853d9687185e09ec7041c10e4ef3a56e0e5a76fc0d10a393ab67568edf04b23bca435d1f710d6076c40c4f5f89f20c346a14f2d8cb2364e2d687ca8f6f3a1c6c987b70be23f9a778c5bb06fe3f8a2fdc0f5249d15363d78fb70bf61532768c5b10a95273e2fd82c682b7056c31089e30c4a12d44e74ecda69649a2638c5b318e13b0e35780789d2714b46fa4e1f8b5646c24eac4c113a929760938a5c9c1f11242f44e098ba6178a6ebc66f0c0e36be65885189a3b4e849ee485d81e22172675c63f05e9137e2d683f909bd33562db92d912b6178a667c0ad04f12cee312830f16753326198814a86c70d8c273923a99770bb417881c5278e052a638c2090a95312668e90dc97a3008466447dd82d21f7259ac5bb0aad28d633986750345257e312866109ea19e24add29d047a479a4a5c6730cee09d23b7c4f90edd25160278bd0927f50441ab8084926318a46c9450188a214bc1b78ea507f21402493c05f090524862298e0e923b13e424449198ce219bc0d048bb831e22ea48ac18f03123d7a489c28b0449243e30793d2843310e410c490d80860d3420c904911ff037c03e48eb853a0922470c36b1d49236e0c4818f1ec9230e4618f449183230479c48d78252227a467d1ab119b008c04348c99e96062c7e348c783163f02461c18b1f8523060c58fba8fef3d0c79c8f450872078c1a583af0fed22ee0c48f62916b010403d48a19fb2057c0a99020912f08b416e81fa9103044c098487d861a068a121c1ff048521de0a98fb890e7134c0bf48718ace09b2431c34f08620e5a01ec03d00f5214600f885090bf4a1c42d485d8506489c6d14851806a0e12059c0fb0165213602982170422210e2dd85549083257c0ed8a34907b014409b483586ba0ea2418c5651f1e1c243e08592905b103c1cb882b8022005c46e482783aa256a411c823135a074c51d482383b607544b248218b5e172240fd2cd0b91173e21d85ce833f16e40cf454b8a96387c323481b81d240b403e480f8852111a406c533269e3ffc9078061262a08a4108454b8bda152a342c62b0b7e1a123c6c6191dea13ca0eec66103b91dbe8b784828dab0c2c9f546d180c2312234cc22f04a63dca2c4c4a523d629b22bbccb70b6231c20b8c0671b5d041601f81050312039c0b88b3500f50136208804c892b03ec03781c901b50c7604e829901b50c56218834f07290ad61eb935683d30f2420c8cce825706cc0a140d7837633aa06ac4f522590196095882b03d201947d880d680cb04ac41582b51232130406b806501aa01cc038831d092a0ca434a851905ea467415f89150c56391c47d812710a223fc27b8314892b04ac41582b51232130442f8027003604c409b90b7061a13e433c85a9024244c218ec2b505f10c56039807105ea467430e891509124bac47542b5825620ac06b882d09fa076c74088c883bb13dc67e41d9a68204fe3c68d5e827303a403e412b827e0354095851909fa20b418a8139099613d426781db11ae225c316865d03b20de446188e7119d04fe06a812b0a3213f441683150272132c27a81dd103504e615a807100de12b465d813f095a0c7409c4315825613f406a8519062a20b443182b510fa12b4038806f19760c7215ac83d056a206a18ac81510c60354095851909fa20b426584cf10fa0b0427a862510be45c431688fb03b2) (ReplayFast.packedGroup 6 0x1c243a781c908720bea174c2e91e764334384874f0b92167478f8f4685d307240378cf719e60a6c6be84e9035a3ccc918816d09ca0ba447f8242848315941208095001e3cec678829b04960912120c27f00d6237497181e103ce092c1208f3a8f7b15942ef8d608e9306f40da8f4d09d63cd2285cf490abe09fc2ef846f00ee0a9467b8cf3285e10ac217842d1e8a3d447a6807501fe336c7a087f11e66071c285870a8bbf000c0078d248ae3025c214942e8a170e7c23785710abe01d448986d90d5e01f401d814b0232507a283cf331b06491a17dc56d0bbe1732085cdd11e7503c65f88da317e2158c1db828301e210ac0368cf505520bec1cb8765256e1efc3d085930b2a042c2e6882125aa1fcc40287c31a524af418c850b23fd0bee14180f117e20aa42b183b7085601b400882fb07361d9495b87bf0f424af42ca85cd10420c6428587fe85f7004414180f117e20aa42b1842b00da0bec3e692bd0b9a208428386310632229217dc34b1e86005c004828301e22fc4154824b0ac60edc97f93090f7a01f411085931d4e3ce429f805505f63cdc12687491e752fc61db8725256e35ac1a4834f08123d1a5b6cce3127123fe18780ad034d22ee32c88fe912722ec4494b0795e20c5c54f4aeb81ce4bea50cc1950cf1276e4ed8253049a3d5a4edcf53049e40324c4cbf1025228e248cd20113b524364868123024e2862486c9890252254a0bbc4f702ed23fe32d865d177d22d66c48fec901f203c7fc84191e91203e20f84111e8d1ff65a58b6c8fa303ac7bf81e88d7f054c0a2440181da1bf2027c03703fa144c1c3401b80360adc66984010fa20adc35f801b0ce20ae415885b91be60084027822d04ee07bc2f047d180a61f4235fc6bf00360ae415b87fd1be60f747c147fd8bba100400d86050c020ae415882b70afe08b40108df28d7f22d415b86bf0c4a20f43fe47d18c460e8a3bed0c30af600dc1d4440180360adc6698401116a0ae415b87d10efa1ff631082f91a7637bc71a477da72e1df40598e3b0a4a38c23bec62105f11cc60d6849102891afe00d82b719a5170601183a48803180430482f10c420adc17c42fd820642a200dc621056e0be400d88b50c4a0adc9ba8d3b1bde041671a80a58c421894265401b856e041466c801b056e092c3fe81870c4a100200dc2fd01d6336400d8041056e092c08285c1014a32b435f45c18c42061c6ef4401826a063c69d42fd99b2006c02086210c4a0adc12582fd05f2041471880df11fe1ac435e80a5030e04d469d8e2902ba38d217eccd90c42189415b824b05f204143fe818705fa04d469d42fd9a16063c3fe41b781be3782082c62105f2342a024c41103d216743be8df90801006e0738cd9003622d431282b70496041402482fd1a2206dc3fe8187031e45646a042fd84c237ec311862504c701841c3401b8036041615b826900931884910401b856e006c02188b50cde19c431280491a3633fc1e28261036e37ec03d86b90f02149468f81e91a2a48ec26984eb19f6068c0d5810522b233ca0f4c411101d012645a82b7049633643109221008618940db807b0ffa1ac40c3818f0d7a45640248d46836f18940ac84031a75006e0db8cd90bba22d4302860105620adc2dc824b0036157c2c0857f00e6246417e839f07ba07a46dc8e6326a607c4105815f1a2201743fe818f1a8107a60d48067008607a413182691b56372c6e2828924b2057c6e0906900f507a631085c103e2082c02e840905f234ec71a8e2d1a160564021818f03d11706068807300ee19c4312824b1b8a09dc67f815f03f21ff401c8187026a018a17ec623235600dc01182171b7209246e586230c4a36ac14492591b820d342ce8c4118560dbc3b8401b80ce0ac400d80731b7e08b46e8803703c236ac2ee8dcb051202541258409123237040d4859d086a4c5a00dc1b719b2177415882b715d64d4c1308dfb0b820bf4014801b041517061d287311cd23a8c6f58e071cee0d2c21c88470ada1702398cdd915990bf62ee8cd9036e2bac13082b705624d4c6fd80670496102448c81a90e6239a47518d231d0a37ac0218419086a0bf2398c621160e39ac6938e89121a1064398858b15c12c1e39880671bb215941ee8de51a06373c6ee815f007a0a248344731961e2b7455386590e612bae31186251b92372c6d38db90aca2c1c575836f15b906de66c85dd0c461814300862505620e041eb857f036e08b48e88dcb1b7a369c1468218836f188c3128021036d3586146942e9233188c33882b90b72200c6e680991be122d631082b705f2385448c810d1ac2054c48c810d1ac2043c6c58623231236c470a80e7116a1abc73dd2710df122d666c88b49233009c01686010c12188430382b905620adc17c8919023e45ec06d49199cf6188415b82f91a7604546c589190312254273dce15056e056469d4e29856e188417c8cd91c7e0564311897712da15141f18e289a77188417c8d3a9cc325c409489509bdf37bc0ad4e15803e0ae415b8df29bdf188431284a309562bba6eccdd90aca159c73d4dd99bde158c6ec4df3a342334a361c6c3088d336670a8df319b20eac31186250702398270ac3ab0572112a6f9c621056e0be46f983cb1c7d37ce15b8df319a7188417c8cd29bf700dc0118dfa9be70eac4294cd9875633641e183c510a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d02273c0c500523ce42b3822487fb20d47a34321835207140e081c91e6635e42908f4c82e70a0c15640bb838a07043d08f32805332b401480bb1ea203347a783211e8a158c4698172864302ec799806901b233c411683710c7e15d479e8f3f1ea20a0c07681a919ee33cc16a82d11e82187c19b885b0e421d1419183211e8e1a0c7a684e7238d05ce05d8f511e6605cc1b88f3d01da1ac46f94173819a0ff2014c0bb1ea23ccc0d48ea710f2039c0148f4b1ad2365c8d986b500fe0f4c7a740bb9e66033406c8173045a02ec861855f1e8a234c5f8c1531d4d234e7a78f332342022c0298055075605547a18f731e9602cc1a58f4908562fc20b9c0cd004246847538f3302a600a46888f4a80533a9c073815311a63d4405d81f11e6e010403c86af24e205cc0d481c1005235e40a148d39d4e054c07381a911ba234c0018005008242a479b828305123cf49be8f3a91a7054c07381a911a601e40068dc291a721e403381a901ce234c93b8f35051e07047a04d699d4e3d2c491848f1e9a35a47a74e29819a0f8446746bf8dc21d9c1cd40bb81b208b47a790c31e8a157c0d480cd017638a475383bf1ad23d3421b8cad1e66126435f91b5028935a60e381c91ad138a67a791a11ef6014c9838f7312ed02ee8618f4501b208b47a78f4b0776157c0668e291c5a3d340e38f330176124439891a10dc201543b3915b1e8538b68618f45091a25ca714cf4b038a07247998f4d091e25ca688cea7035207c479b80411a223d040e281c103923ccc6bc8f4d01ce123c03c9245028534460fc8f3b050e0c4c75381f1012a3cdc02080670352039c93b8d111e9a3d3c0e38d6981763cca688c4370efa3d12491c15f1e9521e67a7815f1e7e3d2c46e88791e72054c68848dd887210bc21a8f451e923d1c1ee870a90f30a340d480e70f7a0eac1df83cb1e8a4d5c7a146bf89320e6a358c1a9051e10e435884991e9a070c79a8d79012642a2358cda51ad202540088f3b073a157c6e841739e9e02ee05d8f511d4e039c0d481731e6e010446980791e6a1abc35881c324e21d6c7a686bf0282126424780151e8a3d2c2bd83a705e620d41ee8f431e8e01347a4417381763d4475380e71e8238a47a283bf02e601fc7a686af038649c43d0c6f91e6902ee75380e71e8206a405d88dd1e6a070c7a686830f42103479e47a19d4e039c46e8f35038602ec7a08f4d0d0610ec2de80e703524a543d089230abe1a5c6df888310f23cda206c0e7066e10341904e2981b215ec6d4417381ce06a41df8499086e46140b9828f05023d247a88e158bba3cf246ec0bb1d4e38547a2843911b9385608380bb1d4e237421784351e923d1c1ae81a91d4e371c7a183d723552376083809303520fea05dcea701760a2414782831e763d0479e81c503823ccc79a815326fa3cdc02088d28d67019c146856511ba1eac0038ec2811301d423780db1afa09ec14f82951e763ce479e81e70d660884384874f0112338e2ce826ba4b23d1a014c1f91e7607c479b802f005238542bd826b19c63d1270ac03707523d1424c8f4d1c0f07245804df392263d026f8c2811e7a342e07e940886e303e4149822d23423ccc7a780230076014c02a8f731be23d0c7a78f49078603e40458df307c23d14215834b1a161d7c3ad83710812203a6fdc5251e9937ce6b08f489be301547a1855f01f23d3c0598f4b078e055404583df1e8a124439891b522b537be1ef88cd232d37861ef844a90633cdc7b988309bbf0eac1e583a506aa3d0a359c46f0aca1acc7a84ddd837201a400792bd251e4c240098220801f003400790109bb308849248f589b7b10d477b4db9835a36e2135c0950af63d1403680dd019a033c064826b1d4e03ec0f68f491e7a10ac13e824d1a064b8a135c57b1e8a3d3c06e8041077e01f435786b704d64a1c79e8cd984fa334a135c0fd1e9209ac215842f1e8a15ec7a8426b81fa3d2406e80cd0082157c04a8cd91e8a09ac6de828705123d047a882e71e6612646e7cb011e99372e08b93c49b7b019c43c87ab1b733ccc0d782e71e81336607e8f4900823d3c1e88cd90abe081435b87bf1e9e0f442c985271ee636c61798f4a9b4f3d1c41a8f449b470a9421e80ff1b1703ec6b8cf491ad70f846b0c5271e95351e7c780b11e6d07b603781ec9a83061c0be4d3b835e0a043d54d27812a0a1c95e4d2584fe0a1479e93f31e75348e1ae871c9a3f293c6b84d1b80e633dc6798db300f23cdc01d81f1008600e45278f429a2b3cfc688c2db1e65342e1cb8d6b0abe159c7a88f3907fa503a681c1ad03563ccc67fc9171e6933ee2b38f4e99e307c479b81fd07f9156679d8f371e7a09bc1268a8e83fb07f40fc8f3b040a03e479e826f049a33c41ed8f4f0ab23dcc5474cf1806e46aa671ccdb2569125621b84951e993366075807c97e32fc41cb4cd3849a0aa2656c2db1e7d2fc6958859284770a2411d491385aa3cfa47fc70b1e8920861a7834d1e8a3d0c1ed808c8fff025486b42fb81f60bec1d580b085f703b414684390ada1ffc3e685cd0e4a03ec03782a5105a0ab40d483191e8235f417d47ff8ada10e495b9309072e005c0f542fb9e7a3cec14281e70ada088498487251e9e0bec2e4c85b1e810bee21c82fb1e9a139607681b104811256218842b1e8e3d2404f849485f709f40f385670442) (ReplayFast.packedGroup 6 0x3cf41498f3905223cec0f3874503d63d123a2c03507511ace08a8f350bae164c79e82951e820a4479d82ff05263ce40f387ef050a040401a92cf24ca08fc0ba859d0eb5164e2c98cad1e7117263a28f4e8b2703b41428035003e00cc2e4842f087210d43598f491e8a3d1c2af91ab056a348c1d58f431d4e3d3c0ef88310d6e4a1c3df82a90eaa164a2e4c06b01da1fbc2eb81151e6a024c142918f250e485c2e480cf05363cec0f381eb0f823d123f7c11503563cd23e0c01301123d3a393cf470abe20d22ebc5d70d633d0416b8f3e8baf1c9c93686b10e3a045479a8cad1e72046408b803319ee33cc2eb855f04ae3d1438887bd836a0a14080803505fe1ffc3d0c17508621d6e269923b1e8d175e35881151e6a1c9c9d680330492175c79d867b1b311cc61d48f448e4f1ac438e81151e6a06d46568f3900d6024c08c8117050a33dc679840b0e4e10ac2148f451e8e095c41a4727850a1c74016802700261c9c7a4921d27763cf238ec027005a004c38e46b1804e00b400986b10e3b037406d471184923cea370c5651e9d1ace21c84351b4d1ac67a881151e6a06d46568f3900d60a1401982491e76079c17f86b1047e16747a3803508111ac6049828502021c44967926d270a05d421c843509a63d148e38f468afb15d42be861e862b3d2407d8ea702a60efc03f4287806608b20a3c147236a0c52142c28504f600cc1248f3b050e37ca354c22d0af315cc2bc42859e720a1479d827b00660922353c0131a49103614684990ada37621f2c42f087210d47a48f451e8e027c3fc40778cf606b40648f3d002601dc0a980ff1e7e0b547a08df1081900160a981ad020200146bc8d410d4d00560dc92ff00d203bc6938f3b0d5e1d7409e800d002a1eac14582811e723cf41f28ea71ba2157c2bd87ef1e890f960fc8370821706e403480ef02a6002435486af25fe1d749388141001a00541f28f510efa3d1421587ef1a4e157c08546a981de148603d84e787a23d3a004c1b900d203bc0018009000a01040a08f370dc24a346df87670abe1fbc7a2857b1ea20f96217828f25790e667a081b91e6606d467f43218026052a16fcf431e8a0d2c215806d013e0eac077801305be3d44190806f01f207b4a048dcd052a3ce479d8f410ada06bc7798d26864310f41f642df887a004c14b828383da0fb2135c2c502320b7a095c013052e11bc0f6404d84fe078c11087010eb61c2c17991ab1e8e3d0c1a4804d1e9d02fe07d808a81773d3c8d5835d06aa3d0c05d8f49101e0f0c4d740bba35603ec4664029802609ec14181ed1e79004e0958ea700260eac1cc8f45019a233a009c3211e92004c1cc8f45085209aa009c3211e92139c1908f4901de02ec0958ea707ca00a479c806b06423d2407780bf03520a2c95e930907323d1411080131c5242a4111c1551e9502fe1908f4901de0e647a280291e72025c04980bf1e8e3cd41ae81bf0382070c7998f411e9a377424791ab07c23d2a095c3211e9203bc2908dfa8177157c1cc8f4506423d2405d8ea71ad60e641d38f448177157c1cc8f4506423d240148f3900d606a405d812b074a35541aa8f47012e362411140bb80523ce41458f410f7a21e405d412b8abe1aa47a589231e9e04ac00187a08d530e647a281a907b23d0c0218171012e0ff21ccc3211e920e641f2cf33038e37ea1ccc3211e9210ac0148f3900d606a41cc8f4b01de0f9424c8f4d0392070c7a08f351af20a2c04992bd21524adc0a98ea70d660eac1f38f4f16863d0a1f2c3211e920f94273cf41039237ea1f2c3211e9210ac07780291e720a2c67d8ddc87330c842938f4886430e6479e83211d4e00a479c80cd07ca1c747a584e70dc21f0479986a90e623d141ef8d470d611cc60aa87308d533d3c1908ea700523ce4066856719e23d1401186a88f830e6479e83211d4e0f947a780291e7203340e284d91e823cdc8d0828b03c6008c67882208e3b0e6479e83211d4e0fa442943e587323cf41908ea70e121d9c1f2885289cf1d9c1f28f4f06423a9c0148f39019a482c04384e7004633c2273c3211d4e0e6479e876707ca1c1c3e08f4f1e863dcc1e3859287cb3d3c1908ea700523ce41d583e907be0f947a58f451e86159c8ad848d0922234c7a643999e9e0c8475380291e7206a413f80ed0e3a0eac1f483df07ca3d2c7a28f430ace0d2c41684e7086e1c247a68767038e0e642488f3299e3157c2b391971e891c767a783211d4e0334905808701623d0c7b98023267a2b2c1d8871d1e89234e0e38f328d67033404543219e9e039c19046b18bba3d42190c6b100523ce40d486b31e8a159c1df882d05163d043de832110f3491403f46b380523ce435881a910f23d1c04b88d30d661ef47a0828b0a2222ba3dec1c502a63cca359c8791e8e025c0148f390a423d3435881a90d663d440958f4b0f7a4f0c1798f428f7b00a479c806b03521abc3de8d9e825700a479c85211e9a0f4c09548d390f23d1c04b80291e7214847a686b107560f747a58923025701fc35792ff24e2366c7a081c503823ccc79a848f1af204aa43cc0291e721ac40d4870b07560f741eb8f4300861d147a887a10f7b09fc70a47a1924600a479c806b035249dc0498f35037e141a3a2c28d0f791ac605e85211e9a10dc219826b1e8914860148f390352071c0e48f3322ce)) (q (ReplayFast.packedGroup 6 0x88a112d0cd0e024b3c0f3831719c608fa084c00700260424111cf35240e134c2758f47086a208442b421f90b61ac20f5c0070a4a4e5c7a641d788560eb41394155875205547a583cf01de00dc1a4835506ba3d0c7a384291ba2503c79d80491ea1055617984e71e8620d402187d11e8d04e60098139281100160aa8db91e7a03b4003801312263d0419b81d71e7e0b6c16e82d11e66346c0028dc283af3d0479d809b1e6a0bfc432415582a6345209cc0fd1e92042e79f82db05aa3ccc0858f40822f09fc97f93090271035e21e827f01da157c2b8850b1e8d02ee79981b90a0d01de0738ea680d3001c1904027802601cc18e8f3b0d6e4a1c357876d00ce11bc06d940905420a7c79e8f511e8203b421a832302e60c646bf400f9d4e009c0078e14804f11bc0098027052e4872007c073001d009e7538f3d004e004c06d87f11e7201dc009851c804f0a84007c7f11e71001e01a80071e8a02ec79a800f086e10c406b8f4c801f009c79c800f1e9a001c7a2801300d203b438e8f3d052e0a4428c8f511e7615b4866906703ad01a608b8f33035a001c7a280271e7201a40f58cfb050a009c4578f3880d3003c7a680bb1e6a00d40aa80271e72045c7998069050a4af4984821f06a23d4210fc0071e8a0a142b68224804f003c7a6802705323cec1508f51012a0a141498f3d01da045c7998069053e3d040dc86cf06a6075c009851883af02ec79a80071e8a134c27588551e8d00ce5808f40804f009c08b8f33043e00cc7a881d717e100ce05d8f35023a046c0198cf719e61aa210fc71d022e3ccc1428101035a07ac85441d7800e3d1408b80331e9e0dc40788f3c82ab025c06bcf4709d648ea013c00f1e9a1c7405d8f35022e3ccc1428101004e00b40098f4901b606b407d8ea702a614642758f47012e0fea007c00f1e72035c14f81171e6606ec0038f4509320a14080871d251e02540aa40d7801e3ce406b80ed1e7a0a4c38e40d79e82001c7a28101022e3ccc06b928d001e3ce40dd849900d20a149478d271e760a640f5400f83ae3cf40038f45043e3d442b68223022e3ccc0dd8499050a040438e800f251d088e0038f45022e3ccc08082911e761acc06b421f83ae3cf408b8f330376001c7a28499050a040414b871d251e07ae01980950e2105d62b6817483af03b408b8f330376001c7a28499050a33ec0bac40f10560e7205dc17503ae02ec08b8161186e001c7a281eb08623d1c77a858483d7024c05d8f39022e3ccc0d981751e7a03b40eb855f050a22ba0bac1751ea2045c79981b30126001c7a282850202009c0168013052e1c7406d81ed01fa3a9c7a48153085642a20ebcf3d03d602ec79c80071e8a045c79981d71e82088c24a821e84473cf40eb8f4101da05d47a881171e6606cc04980071e8a0a140808027005a4a3c24c8f4d1ec2336a0ebc1eb01da02ec79c80330446075c3884223800e3d1408b8f33004e00b4009842b01b63d2407d821f8fe23a9a0f5c0ed02ea3d4405d8f39022e3ccc0d980071e8a0a14080803505460a747a08f3b05fe07ac3d081d682eb05d479e80ed044505d610f80071e8a02ec79c81171e6606cc080801305220a5479d8f4103ce0bfc20688471e9a1c0493282d902e9088e0038f450872045c79981b3050a024c05d8f390ada22ba10fc0071e8a10e405d8f390ada045c79981b301260a1438e88ae817700cc05d821f01da40f479e421f82c2087c1118299053e0a4c79d8f4103ae3cf2111c0bb050d087e0038f45022e3ccc013802d002610e421b842b1ea23d347a482a1243a036c16280fb023e3a9c2308077046d02ee48980bb1e9d075e08b8f33012601a417f81d681773d040b080071e8a045c7998027005a004c05d82a10e3a087c21580db1e920c5407d86af1cf63a9a10fc117000e058405d82a10e3a15cc79981b301263d140348285020200d400f8027005a004c67b8cf3231e102c20291b301ae3d3410f867b0a3e1184a0f421f9b3205569c08f3a817730dc756857f0c32047a003c035000e46aa054c1550175001e08b83ab044646cc35a821f1d4e001c79c80a91e7a0f946c183d904af095c7a143e581da01fa05ec3dd07ae360c7a793c31e8502a6019801301520a4c1f24007843e3a9c11191b30d6a1b7c90b83ab050a04e40038f3d017a02a210fc3df1ae1001e1d58285000e01f209cc139000f001c10f4223822e3ccc0d681171e6604040a0822317e114862ef88ae84470f8411140a9822e3ccc0348285020200d4290829705260a541488f511e723d0479d81b9012a164c95e80ef1e9246ac1ee8f4f0aca433490b83df0dbe3a9c6c180a88d6749248664521822e3ccc1428101004e00b400980db0ff207b406e8f491d4e054c0d68141215246cc00186b50a410f961f28f510af608b22ebc153248d164e9848cc521990e86753825783be3d3a0f5c6e72612079c10f4117806a045c39885d703d63d441508f3904ae0d4614e83a11e75095e2eb81eb1ea20a8479c806b022a3cd41518f41053a3cec17f82971e7a03b43f78093050a040401a8701261249943d092bc822f175c0f58f5105423ce414e8f3b03ce0a5c79e80ed05463d0408a8f350232045c1428cf719e6157c12b8f450f7a0d4411041eb8bae164c79e829105263cec79c86b30e0207ac2af90cc83d71acc38085d70b26) (q (ReplayFast.packedGroup 6 0x9c7a2807508de336a019c029002e3ce413f80ed00223a9c034800f01763d040138f4500ea004c21d84331ea23d1c1518d32801f009c7a28075002623747a8800f1e9a10b42198f491e8e0f7469985d31aa9003e46e8f5100d23ccc0138f4500220bcc7a18033001e3d22019c0111d4e030c0138f450052005c79c8429078a3d1c06b8834804f001c00980330186009a019c0171e7233ec0088ea7005209fc07680331e9d009e0a580271e9200a400b8f3904fe004475380ed1e6601ac2af80831ea23d3c01984370091020e035855f00223a9c01480171e723ccc13f80ed0026086421c817501061ffc24c8f3b1e9a14746be874a80d700a400b8f3904fe03b40358f510ada10e438288ae80d73ccc0138f490052005c79c80111d4e3d3c2b387050e5201260078f4c804f00a400b8f3904fe004475380ed077210ac67d826c802f01241508029252e0124014802704f60a847a882991e760a7c7a0806b0152005c390885a802f025407680111d4e019c00993130eb21db43d585cb037a06d433d831b1e9a3cd428d823f1252134c00b8d851e8d02a61508f51053e3d040088ea708723d141eb8f4f1e8601de0ef807190be1ada035c0111d4e03b41d5809500ce16747a3926b1e86010c03e86af1e7e0b6c79981b90f5610e492c8f44804f012414c8f3b05423d4401480ed00223a9c7a780271e6e1bf466c859d0e4a3d1c97f926b03be3d0a013c02900923d3c0088ea704f601cc076800703e2009c3688f4303be1adc94382a90496483c204402783e200a40088ea700920a6479d82a11ea209ec0698073000e3d1c2ce802703be3d0c030803906aa3d141df8ace809301cc009846f01b500a679e8f4f00223a9c237806b005211bc00985650ace3d447a28297272100a601480711e6600447538153102900a60148f5108de00447538013009202a479c8583051a373406d8f3b00ee0a548668f410db21abc059807f00d23ccc6c181b911ba1482059c0111d4e0f2c1e98db11e8502a623780132811012623780111d4e0124035c1391e7101360fd822c809300a47a880111d4e004c1468dcd1e7601dc86686d90d5e01247a28439006501260088ea71bbe0044753807f00fa010c0348f431b060d541ec83a480670efc136402988de004c8d34011802601bc23780291ea20044054801100523d44237806f002601ac15080da802303ec7a4801103d63cca008c04d00523d4407d8f4901f23cf406e855f00923d147a7801319ea14947a68011050200ca008c1ad076e10ac03680b30eba1eac0088396816706b41db842b0e421dec3dd82ad0552111c2ca81db0b6a397c6d2839a809b01247a28f4f009a3ce42b380b301ba03e407d8f3d1e9209fc21583b703d63d9c41640b3809a00a47a8846f00de004c03580a9a34e3cf2035cf3908de01bc00980db1e9e01247a2856700523d4414e82a31e763d0403590cc810f01548d0404d80523d441508dd1281e36a46dc8f3b00423cdc8d0809500923d1403680dd01f203ec79e8f4904fa093421592e2809301340248d8b074d01367a780291ea204ac79e804901f63d24076846f00de001c2af857b1e7209fc02687250e564c243c0822103c2078c79b805300720d541ae8f431e8e0f0c0f4404d810e3cec0148f5102563cf42bd8f3904fe157c02480fb1e9203b4154824b1b4602a479b804d1ac102a60299386810f00a47a8812b1e7a15ec79c827f0abe012407690cd26121c946698f3700a6362c90a404980523d440958f3d08de01bc00980db04f60a8414e82a31e723cec7a081e70092157c110806ba6121c9442d404980523d441518f41035e0a7479d809502563cf41508f3900d609ec07680a91e92216c39087ab08520ff2014cf4f08de01bc00380290abe15942b18f391e8a374479d80a91e9203bc21780b31e6e014c0f88da90072033c1a4835506ba021c7a18f4707560122059cf4f0052158c7a285651e72157c05980cf03fa08b2059cf4f0052157c2b18f4501523d246b580878b82021a054c0fb1bdd00a601480a91e92482c0598f4b01e204243fb8f36821302a47a480291e8a10e47a7920b1e860ec41a583970eca485c0788f3901f601bc00982fb1e7a37348668f3a81e303c438280291e8a10e47a780a91e92482c7a183b106960e5c3b380fb00da11bc0098dd11e760a246dc86cf01da502479e40f1805216f4237806f000e160c078805303e200e429c863f0afd03c62de80290b0602a47a4920b01f601bc0099307063a3d3c0548f4924163dcc07d846f002650242ac40a980523d147a780f11e7a214c2938f4b00523d147a780f11e7a0edc07783e71e86075c95b877f05be07a47a3402988de004c0148f3901523cf407c940881534a6407d8de0805311bc01480a91e9a06c40848f41043e3cf4076816710b5087e0548f4d02123d0434181b1087611bc014806f002603e46e68f3b219a1ffc38480ef0e9e3d242e7859d1a463d1a084c43b1e9e11bc00984e51e7a0a540f640a988de00a405480c3035e06ac7a082e91e6902a67a7846f0052042479e80ed02ce216c10f8f411e66090421788dd1e923d2c1ef80a882cf01ac237806f000e1c943909309064608847c78f4703c23cdc1ae805300710426237802900de004c07c8dcd03da3cec14a8f41219a1c046fc80f9000e004c084822502ce) (ReplayFast.packedGroup 6 0x3efc8c0439d8c522a121cdc30b1b6d0e6616192f6872f1644921435f86aa0d7c2444371985e141461e436580ba47c21aec60f22bd059e306861b0c26059a1a9c12f025a44a21a8c36f096a31221a5c58b18890d263b583d4867f14147f843238b722cea190c50f0a510c761168dbf0a6e155a18cc2bb062b16dc70742fb8ba2464a174c5b9056e088c6db42df87e633441f842dd86f6121a16cc45323e90ab60b491ee855304843da4125824a376a14fc623206d0a7696e8cae80930c2c02442998c3a0b0c0be8b76852f49a46f487e2852316ac2d98b3684bf028c8bf825e851b18f41768cc905e10a1e475826e850b12bc25c41d783ae276c7aa427b85de0bc414f804c84e74e24536426d801e160212bc4ab0b0d09062518014847f0c5c3a6423782de0672112d1db000d088e10982170b724e4a110c44f0c5a376a10fc68f27f9086630d82c5058639bc82541fd8246049c51841fb816614f48ec8f2083d747fc402873b0f2e4ed418241e782fa060c0e184ec83c33c2c20a8f0882e73964814415582aa05cc56d41d78142276c8058259203106c6050824f1cb505d669791aa82e736ec0aa8369159505568978dba82a3068c02b81a082731f5c2f98548825716c42d68cb880270c2c0094117822e284c0e989e4822f284c08b812b142604e44fc84c503a626f209cc139142613d40a881d302a9059e69783a482ab12844f68d1d13e6114c490879923e9054609c8a1308f613d433981d3088639e44f68d1d13e20dac02041398272284a095ca13025604e60e989f6825713d4509812b022e34744f684d513c904ae08b85ad0942240a08bc1d31399042e2da85b116c1042625a869c81e316e466540dd8a2e035e0e4874a81970d9491d40c58b6216ac63040c38b720adc2f440c18be6460a05ec5b90bd102ee3168af2816700d401181308107130404140a9896a2752002c0051f263de41268f88811319d419f4083895a12dc63f407380e6276425189e280f3039c6e340759c4e01d47d7815d1d8d01d60ab81511d7101ce25a909080d726fc25a89ca80d3183c30e82ee80930adc19f40418b5a0fe42108920805301cc01440338b76156a013c4a50029005e27c848507c6247200ac44f06de11aa009c5b912bd004690584d90bd1003e30d860d05d9003607a8746801301bc1f393e8800f0c341a14005800a432c1299084800b0964127907a800700140038f391be6003c07e8f49000e3ce40348f3300223a9c0a98003018a030406e828f00123d4403c86af002a4182003c00f00060a2c7a0828d1ea2032c3538f49002614946e740059e7a000c1408f4104fe244c79c40038006030c0348f33001e03740088ea7000a175c79c4005801e004475380071e9203f49c08004800f001c7a280111d4e10bc7a8857b02a9001e0348f33002210ac21c84371e9201247a84003800e3ce44898002800f01a479980111d4e054c0348f33001e03740088ea7035a491a001c0691e663d040dc800f01ba032c0088ea7000e005c79c8027012a025c0068f3b1e8e07e40018f430da23cdc0a98141248a36ca001c027001a000c0348f330372003c06e80111d4e00cc79e80fd1e920f140a98dc300f500ce01380971e8e025479d800f01ba00cc35b92870552092c682403380220e82013c0691e6606e400780dd00223a9c03387ab257a1abc379928d0082009c01982571e7901060348f330372003c0088ea7000e004c7a480fd1e7a1be419b8f351a822baa019c0691e6606e40088ea7001e037406580c9000e33dc6798f3f05a20b740148f370082139c0b8402983e2347a013c01102163a9a00bc0691e663d040dc800f01ba0044753906300d23ccc0088bf0801f340c0198f49001e009c7a28029002e3ce413f80111d4e03b40358f4300860f140b885df012e1c9a035c0831e76027400780271e8a01d401480171e7209fc0088ea701da019c009835500d64af404b8f4701b60a747a880890abe177c1d5870a8113005c79c86e10e0901ae0138f4500d646aa041c00f0052005c79c80ed16f501ae0088ea70052005c79c83ab022d00ce00780271e8a01d401480171e7209fc0088ea701da019c00980331e9e11bc06d829d1e76025403592bd0ffe4bfc2af81df23363d0a035c033004e3d1403a801308de036c1518398806701ac0138f450a2200cc7a38f51004e3d14009807500d602240418d7d1e76167400b8f39001e00a413f8714811300cc7a380970112009c7a2806b0a2102260078029002e3ce413f80ed115d020e7a08013037a3d341d3874b0a3901ae7a880271e8a003c01480171e7209fc0088ea701da004c1d581170b923d3c39287cd0aca02240b985cd06323d02019c017004e3d140148f5100663d040078f3900223a9c076806b075617243a491c680d7009c47f4033804e3d143e0800f804e3d1403a8029002e3ce413f80111d4e03b40098069001e02ec6c18f411afa3cec0198f4900d6020c7a8919b1e86010c03c86af1e9e1b642b290cc806700cc7a68029002e3ce413f80ed00223a9c034800f01763d040138f4500ea10bc2148f511e8e027c66d40838026009c7a2807500d63d4421a8f470052005c79c827f01da00447538069001e02ec7a08d7d1e76157c866870b0db21abc05e406b80663d3401480171e7209fc07680111d4e01a400780bb1e82)))) (q (q (ReplayFast.packedGroup 6 0x245c0d0410384122d22041c1bb0206020a355cfa70d56095a3fcc62d26991c0607a80b480cb019438046cf80ca1b3a35fc0650d7d1446032851086cb01941b2455980ca15622a4c0650a91141e032850686a701941a9429980ca0a6210cc06504311fde0329128844b019411247f180ca347a3f7c065283d1f9e032888e8fbf019449947d180ca406a3e6c06512b51f060328cd48edf01943b747bd80ca3dda3d6c0650fbd1e8603293e88f37019473f477f80ca44aa38fc0650e3d1dee0328e6e8dc30194401423d80ca08f234dc0652439190e03291da81b7019406d403980ca00e2313c06522dd17fe2dc83a08b8316b46204027a752009a2a0c4a31ba9076609481d88a034ebc5a04027804e309c60a85b1185a1dac72f8c2288371a6c97980b4804f2a6c013841b214e14042a085b1183e49f451e45418ed61f5c6ea87870bde171c2a044678b6216ac60e40279536170401390a70a02119a013c0271536170427b865f0b720c3c33c8381214e131c2808e628b831dac6218c19188216b472f8c3088cf17042d9876b0fae375469b87b10412119a2e0c76b16922cf44738b408a03429c3b5877f06de305c16085011cbd158601284f08a83307c1208c34886310c486e45018a8e15048224451849223ac14d8692869716cc47440279586009c2288c25184e30ac1a585c107f217fc94e4451804e1144564836f0b621e8226dc0f50345114661c845109b63a7c27e918d1881136e61c8451187e310429884db0b824a7226dc3f90b5a1dac7774027804e2b0a1a5c45318450c062c58acc804f1dac1808c39184a30ec2d887d70f0e009c61743018ef61ef42d883011856237c61683f90a5e34241198b3f0f8216e41d08c2886030c0474f84fd08a20dbc2d8876b06960fe432184db11ca1e6c1d087c90b7238145a4434b98964efc960430188a21dac280834b1896311c29783f90b6234249268829060215848c345ff8b7a49321a5c5b10ed6190c1a5450188a20dbc2d8876b0f9a0fe429785011d0e1b8427e87ad0f6616f434887950f86189c99685a5060217fa3e6c76b1d263112370c3f90dc11f063b58ecc8f7b1dec3b58c271886114462085ad07f220a48c684fd1d3e30fc3158531198e47e23ddc0650c7a3d7411e86908ef72e445ca8b8f17160dbc2d8877b258116861fc836f08a23a8425088670f121e0c3e487950b424d8c26d46438a5e0fe4228836f1baa387c41490750c86331a3dac43124091e8695692c08f3318ac9a64781a28a44ec26b90588eff30b49428c428c0b082452145df8c0a177a3bdcb8d094a2e2a3b6c4cf1a591dae32e865917251d96114932a8ec3372c0a541e183c23ac23adc5eb0bea376a393c5b10e4d1d660938e328eab16b470941b7a22e06dc7cc474fa1161494844474d89764a023a4c32905e91d1e27a8d128e8b16ec59d4731834224140ce472b861e09c2394c5ad26991c9e32d87d686a316c41a8472588fe4f6221cc4ff08711c765688b0b0b1a2c42214c4291e564a9c8a847159882379c5a244299b2a10a478d4711a4ce0b242fb85fd2405122e27c848a8e13183430784c519991c06312811308f20d9237ec53703e2155a379c1c901bd1b9e20a87e68dc33a1c6a685a08dbf10bc42e418f831e3e6a36cd1e50bc51b461268f6e89230ec443043ada28645541d691608873114c1564145892210e40a241479f32062c82840838932051a039c08300e50bfe17f8b848d9f198430f86bf88c2117c01c46b580a6085c299884c8a23186428841739cb205cc3678f5a8747014c8d080cf1b520e8c0f886b50ae6213235ac6bf00a6468406786b51b511b3e20f90328d7f014c8d080cf1b520e8c0f8857510990e8e1d1855300211ad60f890d5042d10e621c86be8747014c1d1405980b2085a0a1c15710f2050a359c0e9205a077a358d3890c891aa627f84530ec212740b0813d03951a9e9cb82f48d3b3abc00146818d020672341c19d034e13dc4ce46819f2a102a302c9b1095a26ea2acc5bb0ab22cb473745df9362278c25f8c348baf184430d85808b9f4ec45b585af196d173620685cb881202cc41c45c98b1a14b447045c189fa46322c9c30b061e4b7a0f5c50303d515ee20282868ae3026413745598ab215522b6d2011232048c52f4565a5ce2ae22acc88f041e15722a4cb2d26c107ae0b481ea8a4f28ac0948bb28a37146c0918a5c8a37276409489628a23047c894450f8cba3e720bec91123be05f2285c1291bc5141e30d82c526c113ae9408a1e89cf2f7c9408a2e89cb28a40948bae84f70be413d44d583b628b220dca4324fa310a00cc6110c12185c30e90c8800316d42d885ad0002106c2098f851f3e3ad47be8f750516006211ac61b0c22185c30e81ff046912e630d86110b020b8434944af83ce13ca24dc11b03051256229850d0935111e316845309fe1914340849a8877114c9828920808313fc2218040886316c495f411789f2045a216c631255d10a61db887a87430e843a541678c0a059a15ed2230579037e04c9412807b037c01e419f856e067a210c0d11bad103e33d8b2e873b19041ce439b8b720e6a206c4f51111102e0df9230880b03dc16943fd8c26182c2bf86670bc20f7c32f86610a2e1bfc1ee85230df501be037908287f716e4a1942af86160aba1f3c66b10150f962d991948743) (q (ReplayFast.packedGroup 6 0x51e32082f904da08a4115815500163a7c1d5863f08de10f43bf815d1d5a15fc17786190a72245c0a4840901aa092401c837b10f6051c41184bd037216762828b5a828f11bc0a48039122e0354250814700a30144243415d9d3e19040aa846f05f209b4115877f0452002c1d5863f073e0f7c1ee83d71aae471c9c087b10b3a051c177849b0395051e2378917029200e442381471fba06dc8688f0121fa3e94828815d0da506de2608d1c828f211c986812100ae051c12584c11a3a06dc780414796a21f5c8ee82cd13f6051c26093a08f631ec4245426d8c7e09b2469c0cd1ec91dfe22480da8de71dfc2f342898a0a43e20dcc85515e5062e0958c6a80f312ac572403b86722b02005c28909fa055431f864108de234c03984cb0016186c17282d105c240843a5851d019a070c8278093020e00ec88d93bd05a203bc17090fb05ca40840dc839f0efa1e6c891842f051e42a4450814d00a23f8201dd0fb204206e43a5803b0afe16f42ee90f927c22b0201dd02107be0f5c77f88a100f2440a005c641099601cc469828902aa237429282290c7e11bc17c8e351c72446c30f88df23e607242e885190bce448c27483630de61b3c9c0904f222a3e5c01d90cf0316002a46fc63f0e96222246ec64111a608ac14481550c7e11bc22488af01b6071c9b848d3851218fc320846f119e47cc0e485d1074212e428c85810ce61e3448b908e919f1d2c28e81c7277122be8f981c9115b0cbc06d488f8dc20a1a40fcf0507d9202e57e8ab522ea0c5c55045258aea15cc1f892572396179a144c64109960be414480732236149488f480394464c0a3b8c6750bc51676a1288228a43041c03c42899d3e12f432080730c921f8c3c284cb05f2447c0aa8449075618fc23788030a4208ac114938101b6433c14485d90bba1df4872910d0b3a0b94170902121f6126419b8ab48b3b190403984cb05f238e471a911f0c3e11348be904f0b3a117c20484f10cee13dc02c93b71045167671c8e351e4a347488a92cb09ae105e63b8c84851338dc2af91230afe0a2492c83d7222a440c2ce834d0ee2105c2e3452188920eac31f855f08de16040d290ab0ba617741ef925901b6439477f9115035203a413f84330a41200e2af861b0a72102488a843310064e042ba8573219e443489182890b3a207c43148038c7e157c17682f121560714113893d224636f4867477fa79615e42b2c66d0bd112f6314862d15f90dc611e85e082ab05542b285bd0ba2219c3bf861d06e213f428b851d21f213d40e184a1090649ac27943718efe0afc2b285d110ce18a42de8155097a128487c8371081a13d4723812110711dfe2b285d110ce16f43bf84fd136243e225ec5650ba216f40aa88670cae200c1b8905b21f2201425e880b0f9515960aa86250aca223c30e85d71d5a0b84168870b0e9608d44578517115a233628e81c309e522be433840d06e243f47d283171551223e0aa863f0c82133c312864108de0be44d889a91c72223c0ba857e911f13e430c835309091dfe74f81550c4a190423782f9099e26c444789a91c720dc427c8fb508b2355c42e877e915b11bc33984190bc24f8c685488f8c820be426789b1223d222617c82ef038e506c3b0437190ce0dc42c89236899b160c840858080b309c402c827482ab190485384cd02a921ee27c812f0912016c0d38675061e4a0a433c86715a521e600d870290cf164458648619d16165a0aac3810c820be40aa910290bb249c242485796a21f2a42ac6290a062d6a426c3650911211e25584c113c90a7622c829c9063072406d482d89f218743cd837b115920ae09683648ac7143431691730f1e416c2b1849484bf16d412f47b1825e1e823acc22903491d4e312866108b20e6448e837b06e64b4c01c429d8c4a198414e473d8ea60ce238bc6570cb232e238ac6591789181619380da88cf141425590f8824b12ec092443986261b5220cc6730bc50dc62818370861312ec3ac4027804e47dc184434b85ea225c17740dd9d3e037428c4309955e0c160ed896c82073a7c4cf83a0804f0c141a58a4908722d245ca8c43004e307c0818c4b0582028c2d9852f0466097420c871706121f0c0b081690b4a30ec1fa8dfc86971c541a544198a5e16cc39e873f0f621a8c3e4854f07ca10642d24439860a2e54621834b004e197c3b58013064630ec5248c1f0b6210e461a4305860a119c182834b0ed60ca43a587150c0a1f2c3f185df03a649ec4db460586961704194874b148e285452286050b1618ac4168e168e2b464c19480270c4a197c27c830d008e001a2e0c3290da90c162e083048d4b1894821430597220d2c1828a43136a20ac4814305860a2d1416080270ed613e46208c1904661a9438a816106261d2c61f862b23f214c41fa83f9230e4d6c61c43058582009c32f876b00260c2c15b83231872290c0b487f325ea0c1418983429017119c2e0c5c1183114063b58e5f18650d2e4b681d30695135611990c08697135432f8027064614041a58847168914062ef8027109a197c191876b0f961f8c418850110162f72280d1710a0121360ed8bd8908f16d460c48318ed62e547b68b8c905b29242608956905748e4621482189d220820f0c1e1216a104420f8eb290431a54206899c902b0d9c245480b8ed627f40ed82091309200e970840c8fff) (ReplayFast.packedGroup 6 0x48541aa81330df63ef486a8d6d0b7a0b441728823221a445477f8fe1204243e41df808280933ffc9a780610a6618fc2af85b708de01245e193150f3608a41d180510a7200e428b8407127e1bd408086ff23560b9c375821d0dad01267ff934f00c218fc2db838306b2131c85383551f7a0e8c37d8d6d05c20b4402481f48603476408942e9862e48fa16ec5ad07f24a2a15ec5bd1eb90a262d885ab18d908561b987a08017002c5528b090cba2b6c2d681b79cbe2bd2005c00b0b162a9c587865d0b5606da0fdc037004608520f7c65d0e2906de72f81b6839f07ec44041b78b162bda0aac39706020e5c56540898112178a005c00b02aa07bc9f181b7039d0a1e22c84f5037312bc08784f282ab002c0f781b902aa2d4417d8867144626c47d0426d857617a20f7c00b0186002c0e7cb5105f6288c25e80b90b8d072e23786431c12036a0dcc46f00d211bc3bf86430ba61b620dbc46f035301a436a4177819a14720aac155056e0c2c2dc802105d203dc87b415d86160ba20aac2b7241a0c2c2dc81ef00b1051e32084ce81bf17741a140b9898212ac4b94069864e0c943bf406386620cbc3bf40518c4a198422c861e807702e415e401782d220a2005c03b0ba2005c28e81c9001600ec2e8864102aa005c28e8517038e13f42de82f90c7e01441758b6505de01a43be8617028e128487c882308de20b43a98373268a0fb2028c0170c820554005803b0ba212f42e982f90c7e11bc3bf8517038e070c22c84f505de13cc15f926b107205746ab40178c820554005803b0ba2174c2de82f90c4a11bc00b831300c6014406f822905c20ccc0e081770c4e0dec92b83ed094211d40b29175033a208a0bbc46f0de615e4381859702ca13649b240df80a2190401d85d3002e174417c940322ed0146237863f02aa002c320803b0ba6018c00b83130ba216f417c839f0efa39f41c682f106ba20b43cd8051094245d44114063802e0c4c3208155001600ec2e884bd0ba60be4312863f0abe11bc21e84490bba1dfc1c681a90382035497785d722ee08a42b982e100c6187c313837b01be12841f48475096634745ad40df944612f42de83ef02ca1ad41438b510fe6171c8b98687108d018e7178e3d1c5636347b18d62802f00ec00586250c7e018c114857301be198422c840d09ea187c162801702ee238c38f401782aa002c01d85d10c7e018c2b9877d002e037c22c8661028e1284312861f057e035423784bd12224c443a940df88de055400586410076005c17c80630efa08a42e885bd01be189c034837b24ae245c1f684a108ea0594405819d0512208a06fc63f02aa002c320803b002e018c17c877d0ae6174425e85bd01be0bbc30b81470942192440587e30fc21e5c3c78289036e1aa458241b7900602f623786e10179051e312846f07d6495c1b987ee81bf189417285790cd224fc2cb8a330911005e01d85d300160554237877f002e116427a81770b99005e23781550076174c3bf85d90c7e190400582f925de021406f82ef00d2072c312849b09f2286400b40df8076055497780850bba018c114800b03de1df42e884bd0b7a1894237813d122e0b942bc844d0c4e037c250864910161f843c7849d051234740a2c1db1581037e1bd8a230b7a190417c83ef02ca014c14387fd16a2211c3f99173036e416a031c64102aa002c01d85d1097a16f417c86250c7e11bc17682eb121e0afc7c38235027a288c1c5839f0f360dec03180510942192440587e30fc21cbc3c7849f0512045c912405186f601441f9406386f617741ee885d090e13844a5812116a246ba01dc64105f20554005863f08de00ec03185e7054a037c18981c9052a05142c1857f05ce14942508147074219cc87180f90a320fb43c6847f02c21d4c25981b90b0e209c55a41b98fc61fb439d8757067224e44c9414783924daa0a2c3fd0c4a18fc1cf851d0a32116427a84b9081215f4279891705e1037e32082f9007618fc3a580df1d5a0bbc0e3851c81bf190417c826d04520554005874b097a00ec1fe86250c7e11bc1cf85750a7222241bd861d057e145c27a8d5702ba1222031c63f08de1124457874b119e145c28e822908b213d40e38b6505de15fc162839f07ba217401c403b8c8205540058e9f097a0be431f8147062606e40a285e7054a018c2bf8525094219243f687570076200428283391569018e320846f0bce055400582f903720b84114822b07fa18941cf85750afa14e4469837b08de07b437080df07e6084c23a8062828b051c0aa800b0c820be474f81b905c20b9c1158313097a18fc237877f0352070406a85d70afe18640a284a107d20f8c16e81210a22408c780910520a2073c2904511a61a490471985c70a8648dc5e342dd894212cc2448d1d1002045a0a2c0d503520eac2af82dd268a228468e9023221e44940a2911e85bb186416e85108baf0f7c1ee83d7114234748118f01220a148482841b98c7e16042c185d70c320bc40e2814b021a06e49b585e68373436c1eb8486828f19040aa8e9f097a0be431f826d028e06e42bf8525144612842e385a90bc106e632082f904da08ac0a385e711a606e229cc6250c4e1fba0dcc46f0c7e0554005864105f20ff41368147073e15d474f822b0bce12f431281ed0dc2037c3b0821305de0afc3cd837b07e6018c0aec4a12621))) (q (ReplayFast.packedGroup 6 0xd7403185e90662036c07c800b001a11bc3e8864103510e36157863d06320ca4740867f01b50d7617c838c8643002c006846f0fa24cf4a1b85b70c822dc48e6805b06ba3324237800d00161f4428985370c7a3d7434a84fd038e0c8456184170b6a16b44478b468643163c270832115ed105e3b592c50a010d762db846f0fa2144c29b85730c361864311827a865f50ac54385ad166d09ee31e865f0e9209ea157c32f0baa3d72065c377019509ce356842c839716ec2a441a989960b7a08ac5330c7e11bc2ab93070cce0dfc1bb931b0a71032e299837f0a7102265e1862308de155430c86130c1a2132034cb2d0af61572024c46f0ef61f9c2aa400d8092002c2db862308de0224065800d06f2492c5e186190c261834415891c801b003406582050112002c0248069073a01e432086490fc61cbc26582f91c6e11bc08a8559006a4b4c28b81cb223e4f949648d1c822b04545ac85c680d30224024846f0352030c15b8069000d06a6005804906321904265800d073a01e40658205241e09cc21e81a884e70ea49de4115822a3f345a68273024e21b44c041cb80f20e7432487eb0f524c340e586490fc61e1439787e104e6171c16385fd055e10745cd8b990ac62e7a157c46b170e14420e5c52910aa14141398bb48353288c2e38b5904e62d6c4368b20822b18a492040cb81120034320800b009211bc10c85b70c4615742ab837906ea1864309860d0a424b4c06580790a2e06a413d82f90996043408a8fe1209e447c88a8d1d09ae049c20b41a98b6e14842ab85370c1a11bc10c857308de3c5c03482f502920892044c00d0092002c2db864108de06a41bc924b17864cf430c86130c1a14dc0e5835d090e122425081170ae6022417c800f062607148ba814b0b7a0c7c2f0841905621dfa044c1a90092002c1bc924b0c3216dc320800d17864cf4309860d03960d742438489022e12843a38205011212f436a8f17087a3f34139885510da2c8a0e5c46f0432188c226827a8353002c02489a906320abc66181a9122e19042658079026a12c45038a050d5625420d4c9a9009211bc0e581a90185072e00689a9055e002c0248079241e1134306904b06ce072a157c00b0b6e01242ae83671666003403c831905a60abc0e54573845a503c97c45218b6e11bc2ae8b330ef5113623782190b6e0b9c04180690676351203cc4b500f10e3629b822d001d072e1ce86490fc61e1451185c716b22d3469a8589140d022618c846f043216dc2aa860d0a6e0b9404483250719003600580490b6e39e431f934f07b60df4299914708de08643118641089a003417c85971ada32ec2658073045200a436781130232145c03a8d1d223d00362db8e7906fa4d3c8a3846f04320c6418681cb064e001c36a800d04220c7c20186fd0d0233aa226c00b009216dc73c863f269e0f6c1be8533228e11bc10c86230c8204d422682f90b2e32ec26580730452208c1cb86cf0a2e4e8488f444d801601242db91470c8211bc10c831903960c9c36a80730b6e39e41ba94111ada0c641699147026a0df49a7863f04221bf47de8ceb07b205b4258844d12ca297c3558a6a889b11348a385b71cf20d9c290454389562e9a115c63f0ba608ac2c043db87b60e8c7de4525896a2d32290ca6d1f9a1f8c82e8b4c8a2329b487c87e320ba31da178c1d5108108c62db8147a09608c42ab413388e6187a024c0490c82002c0158133028e26c41788aaf03aa280225cc39706bb0434098805d09350bc6314858f09c2167457b41eb998609d20a3c04902661904005802b0b6e051c1ae81eb05e20b5c36a85110c3205b425c89430aa2121a25cc6290016157424d83671cda04344d88d2d0c9212c424f87e1147e29142b18a4085e3002c2db838b0706188c6bb84b90c32186c3068537136212f417844b9801616dc1c5904b0aae0dfc4d884bd1d821b5467741eb8016190401580490706051c1ae8521208e04cc288861b0c1a14dc04483130972043469681ea8973002c29b860d0c36184c2db862308de126c3f884b88a2316dc2ab831f0a22052a290c5b7071622821aec147001616dc1c58049070604cc320802b214e0d7425e81351d821b54288814b003e0c7c5b84511a7c63c5a1aed04706ba4c949b6835d239a4c940058641005601241c181470a2216dc2ab861b0c1a0224193814a86bb002c320802b00920e0c0a385110b6e155499e861b0c1a14dc0448327208e0d72288c5b7071604d403a44e18b1e110c56e42e788de0b9c82580610f360ccc17a42e78b6e186c17344bd86260cec99f91748973002c2db846f0936411c0fa85550a6e1f9c04492dd062607ae0f584b885cb186c17244b98cae2b0c5668acf05ba2b2224fc58f161e2bdc57f804115b907ae2c78aa7141a07ac57f449b88de15742ab837f0fcd087630d821c87e7188c23787e70fe2412a1cbceff02b23f821c5c8f10e2615721c1c96d0b1e25e2044c2ed045a503c159808886bb0c7c0a543338b6e1bf4a07920d04210bc617a8897281e0acc2f142e78a6e0bd4a078dbf0bc50b963068082843b07d42ab408385e2020c177413396562b4a041c6fd28450126320800b0b6e11bc31f8fff269e14cc03084cf136201245e1931504520e8c37d85388093190400585b700563ffc9a789b1099e012403085330c7e213c1c18359239a) (q (ReplayFast.packedGroup 6 0x19645e7421b8472086c3494801a4aa07040e186948d6b1ad45cd47fd8d3a3f223fbca4f20a9127e265849e8f7716c433247b583b6124a3d8c10b18bd124e4d581d3147107869c0849282e71c7c0f0814f02e51d4e0eb814f1d551c563a98962879b0f3438a8ec48ee705ec08f4765a7ea2f4a248c6611fa90f060118037013e1b3c97743b58cae1dca1d7c83b07a240e478c43ad875a4b941d79141076a44da1d6c3ad092244f41db9134875f0f041d7915086d31d94644836906da31a23b2c36b06da315a3a9c1d513551d2627f8caa8df713fc62e46f3a19209ba364d1990fa506b63308b6e835706ac0d686c924561b5a226d007089a3cba1e7c4d71e450f360ac8876878f0f3c37d83d3078e0f3478543bd99420ef487486f2886325dc218897c8e7b230c75483b311b6231c001471f901e22d47f543cf8df60f3c1e483c11e550f3e78883cf22811c767ce8a948df71bec38e83c3078a3cba38ecf270796458238ac14d1da51c3e2db85370ab5177e2ef89b1097d1bee8a1913d07a23c32214c00b2241014602884288de70ef485c400d801a1bca25fc4bf0952278a379cf03223a0ee488846d993c6074c534429f8cc213dc14f46d388ba208235ac4ff173115be5ea856f17c91ab622c858706ae13ca355cd6f0fee1fba173c62b0c520b9a20fc411083e3ea212ac2550d5306249a0469986ce109a09cc6470fc61f943d7813884ef027404c82768d2f16e4712425184a21b8466780da8d0f156408a46498b5a2e722ebc5ad163917362d68f9c8b3b3cb45f145898cb2494a2c3c4591db1160e28292e88b0316bc2d68986886325c4218896e8aff3bec74581a683fb25540fe89a28af704bc09687e68af3197c19145758b5a285a2b3c86d164d158e25a87b482ab055438e44958c621252223c4ab088d08d63048234818317ac060404f83e2013a2a4c53b0ec9150e01a92d287cf19a41f345398cd6199c4c7452180da3402156c65d0559015632c870e8013015400443fb86160fea18ec3bf10e10a4e149831c8183198c06041b1854a06c2288c0ed1a75013e010804e8a03028434c44e18a86129425d8996897b45148ab83b31e6112e62048286893f01cc890449b801622ec7ce449391d6160a231c61f149e11e47ef444d829e410221dca231f3910762659120824b002c32e85eb0bea19645148baf024a266a20bc4ff08750fce090874687230de499e43838b72178a1aec5b908de1b843d685e2865b033419680f1000e070c2ed869684db112413643559186159c48a88c08667197432c8aa8864312d464742e7896a322a146c5b70c46475a13dc4b5266d07d61b78bea83d71dfc2f3418d83d609c20b1c7bd27f904566a1802a80df01bc87b40bd850e34b2041c083167a16b45a340838b5e16d460e406f81ee09d2028c3911b0e3c1c1e18f14801b3be477e83bf2215002e037800d0016020c02840b781b21462041c37908de16dc3e88219267a2f0c1d4938300c6058a028c06f001a18f432f800b0c46190423780b700a216ec596820f178602243cd80390c4e187c19185730aa209ec086874701050226299846f1786155498a82290195014605b800d001616dc037863d0c820c7c0fa8051010616dc31e865f0c4611bc7af84f905f20224014828c810711bc006800b0fa20e0c03785b7178623c431e8641099e26c405e82f90972020a05ec46f0fa218f41948e8123760b9a05bc06f001a197c00586230c8211bc08a85b70a260c8424d86190c3614dca0780b7064609ec0a480bd0dc201a205bc00b00de04542db849b0c82188c00685130c36186429b8321281e09ec0a4810d122e4cf41bf8367178611bc26789b11a5a1e8424f8519016e280474082f9031904ce31185510265014627a80510aa20222197c65d0cb22c9a14cc2050d810a0e18f920f0422118c8d642318c7a1a9c74041a98a663ef41aa931482c711bc3e8863d0cbe188c9bc82af0d2a0a6419981c7030a1dfc141831480df003400585b7055e11bc3e881a9040a01bc030816304620ccc189833100c617a405e82a503da0b7c250873d065e1b02199c6230cbe18f42a8846f0432187c15787d10d2a0a6408c9396853336a417a423188de08643e883330719058e0d4806f00c2002c2a8800d0b6e0c8423787d10c7a197c311864106b24c94690821104621a541988163059e1eb405e80fb098e22841c14231801a18f4037800b0c46197c0d4806108de1f441188d21264a08442db8573239a0d741578019064211bc3d680bd0dc2146407b894b1f6e0a621aec00d001616dc19086410a2a0be4249406f801a002c2db82af08de1f4431e865f0c461904825861b0a6e4de42b9806f071a0d741988063050617a21aec35d209501be005800d035216dc190823100de1a3c20e432188de17843dd85e280df00340d4846f00161f4499d9437046216dc1ac841d066218f434887ad055e080482581670c82131c037831f017a1b8407d80f7194209d41879281140101be237800d00161f4482581670a6a186c32f86230c7a46b41f9806f041e32845618321082d1076237800d00161f4482582af0c820d72190c5ad0b6a2a4a118c46f0fa216dc31e865f0c460ca47408359235a15cc19082310daa483a190c61b0d4e1b5418f41a9801a1904005846f0fa20abc28985b70a6e15cc190861b071a) (ReplayFast.packedGroup 6 0x3c00585131666186430d80e30032128428985b706fa15cc237861b055e1f9c43b80db062a03e443340e38c46150c27b8cb10f31017e054837d06ce003c00585131666186c30680e300be0062071c6230a8613dc7678798815326c4320800105f2002c17540198c962c9424d400f8152006400780010016091a007c0a9001e00661c889b0801f16a4071863d0cbe02a400086230c820e4415784cf024a043417c800f27ae44542cc90cf003209246e885371975091e32588c712c104962d6896081c702a41c889b101520e44000800b0c820e7412380e305560d9c173934d056631bc610838f088e049463142e7824a4c32159c5ad14f90aae1ce864501c61fa43b482ab17d6075452b42ab91c232f41ea8c4c848f002c1ce86450fd61ea43f0878f22e61fa43dc87e30e761cbc054839100020acc29a921105560d142d68367115a091c1738321071e125419e84b90e8d0ace000800b073a19143f091730fc61fa43dc873b0e5e02a41c8835724220aae08682b3055608fca06842c821b04345f343578b6e156c1b3800100160e7432280a9072248441a2c7eb0f521fa43b487e30e761cbc2d688ad048e0b9c1ea8320848f160c123433d83aa29ba155c2ab04aa2932190c7e30e761cbc53b825517910b9e533825505550ace2d6856f048d04962678d56821b075452940e397f6075453540a981520614005810d024a038a0c2c65d0cb22eba092c4ab18a216b463e410d80160434071865d0cb213943ad410d81520004005810c815312d400580a9024a18b432287e30f0a20447ce865d0cb21392092c50f024902a605485bb0016061432587e30fc21e14159862d089e473c1b3855b0a5648ba086c10d24be16b40ea8a4a85670acc2d6927d14990ace46e8a6685572e642d68bb6848f2fe42d68be084732ebc2d68b968443113c9174185824a088427285ad09d5049646e8a20821b139c2d68a3711ba2fba054c00b0c82132c039810d015204d432c89d71a9504365a6810d257223744ac410d8b5a16d495c898c81c74d34316862b14ca234c63d405f85ce1494190934c80034d3c000839100bd02f630c857b1239017e15580bd061a000402f80e30676346418685b706324cf4599824701c21dec086868080bf02f4000830d0b6e144c18c933d166615cc30d860d01c20bd402f868081c702f40c38001001619042658073066a16dc18c933d166615cc87a90bd214203844a08fac817b00041c880e3024a0cec1928001001616dc46f82b7040202f2092c0e300020c9419385b70bd211bc3bf40e380020e4403c80e3213a16a409288da81c700040718e810c7a16dc289831916660abc30d857305ea071c0c240e38002002c46f839b056502f609a868b121a3f92000c9b10001003e05e8d2d1aae0d5c25c40018c82003c18688e300020adc00780e3000218f4194830d0b6e4d3c59982bb0ae64cf428980e120ee186c34082f481c7003c320802a801f4d3c00082b701c6000431185b7057608e432f83290c7a3a0499e851305260dfc30d800f05ea335c8e281c70cfa1062159c2b3087508e6005800101c608e432082eb899e4482159cb590c520baa11cc5b7067a257c98683450c52223a071c001056e4cf499280e30472002c1fd42398652464ca07823881c7473499280010676002c159822d01c60fee511839d068b3e74175c2eb096108e6007851281c7220430d851280034d3c0004007919e1d1a000c641000e2394000830b0aea16ec185827907f60084387924f080a1792000c00108360ca41a24001800e002c31186410b6e4a6c11c841b0cbe0abc194863d1d02160445d8801099e14648de93e3038e02d40458b4b0002038c44b822d08f21c3a2bac329068500065a5871d00022a1a20dc5b70472002c320841b0ae908e6122823913e9160626780bc8aeb133c1ce8b4b14464d34258c5750ace3e442c042eb8b5e16d456f40e389623b044a9400781c619040158329000d038e15580e285cb4f3c9cb82ea85572ccc1fd424785ca155a071c5b70c82134419a8b33048e038c736855c81c704d40058b4b121a000c7e78fd71fb6079413e80e305561c8c9678eb726d1239618688e28da7183c369403389f200cc2bd902a91c713e41c8811491c3196439448df86320b4c99e48dd82523a0c83c864491b7002c7ce45758aea286a469c129215d233e05984b8918f1f8c461c6590f9523063b58ce71ce60ee474748b58386036a457c2d7010922b652381d517b5106e05a94190835223e5ac8f9c90db2c1c55945818b0226322ebc6290cae4d0c9a687e3111e4b542d88a868acf159c43685d6911f2a3c2da8ada90ef18f443b486580a20fb401340a981523e723ccc7e70d9d19f633e886481531e64054488997460fe45e048818c7a1a9c931487b866222b243bc33102920bd2438c16510e11c765a5871c90e3136413a44ad817225f42568afa90cf1dfc16f485597d2303c1fc8c00909f2ec42518bb8909b08cc6f38e4900a909462dc825090832b945768ad512422b9a2b1cab91562158c5594351953e0d4454e4577a4e615da0ffc65f03fe114241dd27918ad20b65058a050ac6280a415cc9b191120a665184a319191d6e005865d0cb21d6c5d74827a026054c77644198f5a190c20c4823871e26ea410cd5f192d203e18b8bce90173ecc80448038cba))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c05344e78abe002c2ca449f9aa2353c33c44838c7a1a9c8564479801631c213ec27d265d116e35f94070071111e17c849e886b056464a4203940a048c4b8408584061afa01dc08500760b542cb40c78cba19943a186c7040a464406382a5045e0f5208ac4f90a1e0452196c32d044910b654492a112cd0f1e36483c6854f1414153842c8823473c3c2844f0cae47a42d48dd487fb186430d811e87ab16e4395435788a6139a1a9c4fd24c50d363a9800380061ff21a2c02119d10cf6269851685df4bc458542c9899e492c265427f8cca4b1c9a6423b8e5e1e1411d427d840a017a11dc2c90bfa4b2a114c7e3040a3862111c20f041a00e20f4c63905f105260a4877283cb10dc13f419f81ce01fa0aecabf15560c5c58c4139882207a41a68924824b069c0d1810f107902b60ed890681530f6c73c405b8016002631f8008808f018402d898e801314fc023830f015a002402f82b700c2088c19181650d8900260048047015202b41b3864b0fc61ebc74381390b622f9c0ed89c8815b011c18785b9001213e43129427091102a62bc84a109160d9c42389310249011e29f8b510012011c2238659027202a47ce40478a7e2d442a5400980120c3c186864105f214fc109908d25a2076c21c4009825e189429f864102ba11e405682f9001209f41cc821724d6157c8468047046a0d5a023d127223210d4869914903ca31c411d40098c8214fc0ae8479015a0be4312812f06ce048427c85d31c820e6402390c9042e002484690d321ce3c0c12681e501d21edc3014009825e468490a80c9001102b6096812f0c4a067c2e980ac82bb13e429f864102ba120c30a822900be0c8c109422989f2120c22d8615025e189417c83d5045233743d0415d82ba13e466e415d825e0574320853f08ea067c17c827d025a189435582bf094204848fe864a84fb0ff4430419f833e017a0aec625025e04b423a853f0c82174c05682f90ba2174c23a84f90c4a14fc0ae8037067a092413e80cd1cfa094450e85d105de185c02390d3211a439c87f92d1274e093418b8a8084fb04bc27c86252342165c023933307563c0c88390d3211a439c021827d049a206a0aec47509f23374096812f0c4a0d4c3cd80390fde08a4a089403255102b602f8ded04260d1419e815d282202b4302456f8ade48dc64e4575a542269a2b8c00b22110c760e3876084ff03a413f831c872b49c43ae8499086e0e54350456fa46e1d222a3c1750779124e2ee87cc874b46f42254397819e112a155c5df099e0aac1cb87148557177c26782ab01660e9488642ab89261b640ed882305550b1616291de87ab183c1ea451f81a2197c330851f013e026c37f87db103914960aa800489770ed425d450f86f202f42aa4507a846503c8f343158a060c52275c6191de2189a273c4ff1f7113062d782c10466379c8c585a2897733048778cbf0a620152258c63f10190ebe1d793008937094c862416782ce46642aa4495846e2472234c22d26be01321a0c5050c620d04452444784122a4a001c0030d3a09647e9443b92de0dbc4b844398412259a218c0b306bd10763b091d90295106e20791ec8833146474043fb8cba19644cd43d58c32187465d434986d60d242e4439b8cae1b2a1b9c1c30a390d5e5b3938105d9027604e8570842b08543b7435187c644821a2c33d06c90cfe30591c2867b00dc8e4406b8c8201aa154d341055224e2190c53f0426017a18ac50514c1067e9068212821b017c000810d033e2f8c0ea8a50833f067c086800100160c54316934d0bee196453a88fb13dd0c56000805f021a067c18a81d514c50c560058bf70ff21964603419f8b5a000402f925d021b067c00b810d001604e4184836702421d1c706800b269a18b456b410d802e017c2d5810c833f005c005819f0cb216ac70f8f9d061211a456a419f94a649f462a418582520b342a38ce0802f06142d8800b061204e409083670e8e22ec9a685ef0c5a2be45508a07002e2bca0c2c00b0b6204e41b78185033d04e609c85ed0bd637d2184d0af0bd617dc87542f189ea1ab2175c4f50b0d0b9e32f86a485bb0b1443b42c38e1219320bec88b02f90ace32c82dc8113440404440698b7601a2155c33505e108c61948230853f18c419f42478586141a004c373001106de0d3810f1339067e03c8f9c80bf002c0cf85c100bd067e0cf800116a231c45458a930cb21fe20cfc00116a207bc0db405f8016017a054c4a11029017e02f800115c6288c09587f915f9017e0cf80a90b720adc02f832300264bbc0428313267e1fea02fc29f0c52000432092ab15aa017c123835080d71304035429f800225dc56d8b0909824aea123c3090861067e9a187e30e7602a4000819f045e091c14f8013242216c4155429fa5560a7a123d3430fc61cec12380130566289421c80c685674d0c3f1873b0e5e0acc9a0865502464dea159c1d313310aae54e8a03246a2b6214fd3430fc61cbc3148ad506a24054416424794b24d744cc8a250e9a2eaa092c4ab09822782054c1250152002c6388a96824b00040548b0c81c7002c90840a98002002c2eb405f8c8212ec0354033861a124200cc30f053d003e3308e0b08b21fba000d34f001e02a400c830f00020de468c80328003190403980010016190417c841c803302a41c8933d00be18f4054837d06ce) (q (ReplayFast.packedGroup 6 0x5a2d0ca5503aa2fa2221c8930cfa292452a84432225162e9c982788ae327bc0e98a7484c30984a0b455b91e21b12288d2db042d13163da8714895b08b46d4870e8953002c5888355142112968d782c115550d1e9a3834689171414245426384c63a4224ec01f004610242574431886246aa245c4ff14e511ce27c86890942069c24580a10d3110fe15885d50bc510e63328aad07fb1cdc4e743fb824e1c421cdc6a912710e3e254839a8713150c188429f8016191a12fc25f0b5a16ac00589c50872265212fc8c30c52002c9044203908a478a0e6d1910d8e199415282050e8623cc13841338b5615c201cc1270405005e099801712e200e44be84a512e5005e030897712de16c401c897d002e016c4bc858b242225fc2bc828f1da1005e4be806112ee005c4b74039826612844b7870d12f225cc7508061007225da099c1330c820a7c4b7806112ee25cc0e6897f0bca197c4bd825f12e2398400a85a10f1225d43d984f71b1e34fc147425f8c6a25cc03083fb12ed07364b9806112ee25bc2d888171026195c1c4895104e614144d481d5039a16f4344920d0dbe259c147825e871325cc3188657053e0484030897712de16c440b88130a0a0e2445288c90d121a8c8f4843f0ce619d42dc8511034e259c14792a2853f0a7c4b9838f07fa25f417c862d0016017c832864487fb0e3c030897712de0ff44bf863507f73a841fd8305069225e42e8874b08770b5426643fd80c225dc4b785b10736110c3508304871f01844bb896f0b6225cc1c786410bca194c1cd83fb075f110c182438f80c225dc4b785b1226225f214fc06112ee25bc2d8897108761c420d4c4a3276501864b981a912fe059c282829f0c6e25e4030897a853f059c00791e28353059c4b9800f1d41059e256813392fa04f43f1813312dd04f6005864a82673cb44bd40618b6e003c75091e312fe18349618555100a20241b387850f520184925830512de12a4974406192e2113c8cf403992f616c44bf80258b7e09ca007d1f700c2003c2db802512d62acc7e88a98804b0ccc0128af112fe2c5c57185ad27490096199829f089e076c40c896f12f625a41d085ad058225e43eb86330f9d003e2db91f70d9601848fb800f028a25fa007c061098a003c2db81330a6e15cc23d861319fa154430d847f08e60dfc1b38d590c72059c1c58305178647dc31091a903fe11bc3e0803905ba04f417a8025043e25bc4bd840d008225d209ec2d7122e0bac9d5402585ba186c309863905ea0ff410f8025081a0c8c0cb813d09fe0ebc24981db069a2a0a09ec1db156d04ce239837f1ab218e426285b702ce0e2c1828bc30c42144c09e865f02661e6c167887e827b2214589879b071e1bac30f400f860a16dc5e18fff0a66040c1b3837f15c62c5c0078041160901862db86210cf6141409e8fff269e18dc2998061093a451c5e1847308f60c141c581a90ab6180c3be85e0893b04f47ff83670a0a16dc25091e90f0a1e5c8e792a510de3ffc9a780610a6618dc2db862107b214ec12386cf108104f68fb85b7094218e435d92a523d21e1409e8367239e2acc14fc1db12e104f631885050cf616dc2ae85550b46186c29b843d0ae60a7c29483130f4e0bd43c8813d093a113c43646bba3ee16dc35d86cb8aaa11bc05e89a88d7716dc262838b02ce0c145e186390a0a19ec250862106fe11cc23d8603087a4f8c1cb851d0dfe01342ad861b24d6103415385290b7a1e8c7fe8d0d15fd180e1d784090af5156e9f1851d0dfe187c3cd80c90895100e3a285bb08064f642ad414988c20522054c0a92139039607286ba869316341a444258b6a109229dc53b0eb10d063158602811318fc04442738cae09ca007c625001d0946187825080d701ac41d4305958e2a6c4b682f71fa22b1217bcac70db21b2c27c8305155e0c342bf870915a60bdc2cb8cfd0b520d02384c305155e1b647af80268db328040e9896c8d971b2c1028ac3159e16b4568800b0ed609fa365cac315a21dac000802715962b4c36488c90fc51b2600593428d8708143ee46ad8a621d52355c2af0ab20b742ca46a78b5a380a287c5b70a1e00aa26ac3751cf10cb619682e68607135472483028d4b081408646a18c721932037c30b056e01bc061469d81a210621fdc4c512fa002c1fd8391040a128432587e30e5e4cbc4cd8f2d13290fee250864b0fc60fec4e28f2d13dd0fee250864b0d3a016c3f183fb119227244e389950b560a5a34ec64b0fc61ebc0868205214a030446489c8850718bc141468b88b20d62340c14d1d9119f653d8a7107f2295232ac8d7109518bea1d85568c4f2da42f04615a1e648ea305c889179d180e3178633194917be513938b14f110e631486470fc61cbc39c8000885f2c4457d838f15a10bf69d38b0c851f10e44bb41af9826075453f40ef8c62141422784a30cae2a8c1cd87f5076a22940d780ef0f2610bc14782fd093917964be8e5512fd05460d181511ae5175e4a2812483273bec092405780ae043c0c981308b47351426c85b720964e0c1b08bcc882b482c20a45998c32154424444c3898620a213ed3430fc61cbc13e45958efe1b846a24587952a2c5455582ef238106d60da8d268b0703440e183fd0071144642d85110e4115ee46685168a97134c20344159a8a1c1c28940f181e233f2053c41501ca) (ReplayFast.packedGroup 6 0x2e9c5cb85b51cbd02a62a187e30e5e14cc0008205265e1e142b4884306ce02e405488a3239e227a054c0b9001618fc2dd80a90d8a14cc26a8001041a053c2b4803d0c461fbc0e586bf234a09ac0058641002e132c22641718a861f8c00587cb242205e20a7c20f00010506109810c82732aac552811988f22a02077c27f0bd617dc9764013802603ba080c0130a4103ae0098e4281cb004c0b840a380261eaa03ac013245101b60a9819e807b14cc01e904a809312cc4be403d8c7e193c1ba803d08de0df43cd863f0c4614cc036853b00164d3c1ed85971ada154c024807506f2132a036c03d08de18fc311853300160f64328934f07b6165c1ba837d0f3635b403a877b0a9200a417682a32552071406d85d1063239f201ec5330a2614cc07281a52222028c1d5855f07463c0c0368fff06f20f8c1a8926b0ca2446443187670d7203ac04c891b12163e6c253803c81d7039488883ab0abe3ffc935911910c61d8c8d9837d06ea14cc0d283a31e0614ec72086230c7e1dec08087ee80db14cc07281a50746444429d83f100da0fb2072c53301ca0f6482540e59ffe0de4890865100e501d608c811300ea25f2051c1390a66000429d81a5222202e4890904b00db0e8c78183e30aa6447403691a9223101b6075842b00da0eac2af8863069e1d7c3b192b71bf21af48d980a3048e08d4170809b21a643fc0da905281470de472085330c4618fc6b681010ef61fdc04c84d31f360ffc37380a301c90406720810102320474089902520a63f940d9814f028104e61cf8283223a02e41d5853f22420f641f091071e06102402180eb02724462141c3dd05050a7e33a8557269e14dc2b9428d914225f40058283817244820facc0903ea2fca06ec74b1c9e0b5406e40d781ae3a7a129c1d303aa269206ec6350ba2133205dd0c926be0922013c4c90779005611580bb01ba009c58191f7056200542d58bfd03b6279a00ac6350c9a0ac432c91e30942005431a864d17ea26941468bec802b1f5c0ed878713ba279c4e1801513a1037612980dd17ae076c4d940dd8506037414f860d0c6a412c9258c971d364cc499483670a82320a14fc29f13d50af62d782c110990ac65ff81db13d10a7e00b864d053e076c5f6429f83b62fd4146cfd116f90a0e497892b11da18d432686590b5a20bc9d2890081bb037412c425d965a16dc10088eb0562178a12ccb2d0b6e15cc355425384b2094c12e8f5f23ee325c5e08c831fa225f212ec25d058629c40e9897c84bb18f406e825d0a5647dc5888a71192e2f046418e9b0c6604a49178783104109762db86230cbe0a0c2894259a3ee30ea12bc3290cee0d0a129c3191bee1ef436a40c580be170410940bb81762e6c06e8bbd0c56002c45d8729177d02ee062865d017608140008c5f001632a42d6934d0c56037465340bba65e1cdc3f680bb053d031600580c511522e6c6388ed1164608142ff810d177a15e441b836f17510316005865d018a02ec9a6423b8016191c3f1872f265e2efc7968b9a845708ec1158cb48477326412b87e318c63cb4659422ba3ee15aa0ecc127047506c6127825920e104fe72d81b104a641f209ec00b0a3502be52a8c5b18ae07645d140978a2a190a04ac13f0599024e9978ecb1c0902464678134811f307c61d8357189500ce201920e8027004c057800b0066192c3f1873b0c09004e00980af001602446944033817202ba009c0af0026023c04980950066252436487e30e76343c458408f815e002c04780918f8e1f94255408f815e00cc04787050cb2024449d88ef0d9216b49a540918a664d3c11580af0016025c04a926125fa4382047c097012a14c48df828d0b4900ce0498097012a180c3f1873b0f8a00cc382808f0626181429885a50b5a0c1a047c0330e0a180c3f187c50e76181415e8097012a169a019c6030fc61cec04787d107e5004e00980af0d92220c057800b002604f417d80b91d2a1c12009c13d0fc600cc2fc825d002621d43e287190122025469483e484bb1cec1f9825d0e761dd43098cdf1131184e04b80911a2d17e63f187970f8a184c0498095123e24d447791790bf21a9a309c7c50e7634a430243f399be22aa1f2c3e51121097666f889c8067188c3f187970dda024c04b809107e616dc12e830b0b8222f460188a70066257c309425d815e0004443871901220254102825d0b6a22622d3c5310b4d0fce1f987e28c27184c44e4307860e2262309c79f1091181666f88b08c0702bc2a1c00b095702e4325413d815e150c3f1813d0956232a09ec13d015d150e4628f2d11a112de25191e8892f150c34340af815e21a4212c1db002d0fce39d8cde832307243ef40afa3ee20fc0c891f7125a024c04b80af07e624240e9885905ce2534601879d0e86337c45b43f3824e12dc24b4191a3ee0642146c5ad11f90646330819110b213dc4a388b719be1cfc3e48d29051a24da0c8c603129a195c04980910c0a225430986650fea354c37887791212064421283f28c2722542da88f68c0b180c4a686570c0a004c4844605812602446a988f70b5a251a301c093012247dc45b8cdf0e7e1d043bb86ef0c0621643cf8191015e24240908747084a189427a91b9112910961b38097084a23da301c8b719be1cfc3e48603126e34a44a34603861a188c0578490864b0c9430245e59142))) (q (ReplayFast.packedGroup 6 0x3f616184fa81f3464419c80bd0ea245cc20d40ef8bc61a4c1b8869081c319642d69212819f150c3f0878f019e16b402e40cf97122e6c35a8b9f05b22e62064cbe90b5a303a05ecc750b5a3302020c63d0081029e28a9262811f2b842d68b1480df06344758021249e162a034cdf700d20c6419286d480d348340618b2d23ee170415b830b005601bc130806880df16ec037408389ee0c3c24b40658af2003202ec00b01dd01263f18542808b036c3d685e3052a1a4a014c00d0b6e0abc01492a5011e0874237805d0efe01146a280f900c2076c006802923ee4a9475084a1011e18f431180490cbe16dc10e9379055e11bc02e877f07da0d9c559812708e20b0454c405d86620b742414029810600a2022c2af01b500a631e85b7011e08740148041866219fc931402988de16dc15780db005207b499340298b6e0174053800d008a483c0a3805d014e011410285b7043a18f425883a7001a429c32f86230aa2151c0208ac7001618b401440458b6e0174237863d09620034853855d0a2600041b38ef510064ca40228e9b1baa0192053c5b7055e11bc06d84b1074e003419482bb083208941c591a906b20c141a183bd0cee4734257405d811e11bc02e85b7048e0e3202ec0a72652003431e846f0fa22c4440182af0b6e02d402e884f0986019429882bd16bd02d631385e280bb029c994846f0fa2200c157805d13722da407c82de814f002c05c85430fc61cbc000820522d600a2047c5b70dfa01242b94083801a132a032c7d90f961f243f1854316ba2c446468bb10a62130202ec5b70bd210f403183530d11012641987d0808b003426390a7008a002ca1440458b6e1b8c00690a7098e0d643e883a72652011434986950baa13f402e8d45009207b446087d3185a2b1c60f844f0d12107c6ea405d887a1a5427e9329214e200c3444045a6521b8c85384c706260114067805d0bc6087c9e684c480bb0a945b481ed11821f4c8c88bdc808b05ac87b4041877a2b42014c1a50cc61b02006c5b70c7a003402283910bc61754925861b22020104014831f1b520be49ce4045808200a42db8bc30812011427a845912be13cc267845909ea21742428389032a04c2022c00d0b6e178c2e885bd008201140008b11011e12fc58881b30c662bea022c5b7001a17a487b80f7019a18f4014865f0c4634f4022837f0aa2118c0da823708ee0c446a140458b6e00342f185d10baa36a418f80410c7a17a41d290f701f603dc06680c90b7a2f0c8d586230aaa186405e805d02fe019439e84a9008a12f453484ff14e1011645d80b9033e3e72006c63d0b6e2f0c006910106f20e441d493830bba03f4349869103920a5438d8830801b16dc5e18409008200342c0800d008a16dc1c985e10ba216f40208065099e0f1c07c907280cb2b1c3b580831cbe023c588400d8b6e18f45e1865f001a04bc096846f0fce144c0328554801b16dc024800d0339012617180f501c21572006c0410b6e2f0c2048393016a11bc02281150eda46ac0cb840b0da60034024886b2665011601485b7008a0c444af40458b6e01045e191ab016a16dc5e1863d08120e4c380800d1002110a006c00100161c1c0069111223a3f947cd8045223210ac0c780a68207000405c8298816b00a417c80418c7a00a42db864d020646a41d391e3178602d427c811b0a26157429b837f08fe327c22d804110a6124c72a870327560b5c03082f7029f202c1e683d1076e1a0475d40418c7a478c05a85b70236157423f8c9f0a2614dc5e191a906fe13e422d83670436193487b85e901ee03ec398840b05ee01841a68a8715162a340208a92823713e46a1863d0c9a188c08d837f263e06d208dc4f90b6e155429b80bd0b32032486390f6816b00a44d440b1819243da047cac7189614c404740298c7a02c401485b705ce0ddc32f8623016a1f440a784f505d610240b681e702f6190c206811b0bc61754703834a829f0ca405883790b6e00a41bb837f0cbe188c34a91bd0a3243dc0e3886b036a144c29b8583090211fc66b85e4816b382c34e402986f216dc32f86230c321874345845d0aae1a740148230816316dc17380b109ea11643a381b921e612e202ec05d036902c619485b7232602c42ee82570aba15542cc85370fa902c67ff80b10b460e42058c14f1ffe12b42db82e7038a1a548de80b50a32071c30a869d1002197c31183a701624cf418f920f0aaa014430c8365002e05cc1e68a3d06aa306a058c5b7016215720e2c5b70c1a15520dac65f261d06ce5818b1515f62b842178416834b1ac42b38f9c833f00041028567265e47ec2a1414f81b20cac2ea8e4a8153150c3f1872f00020814163814f019602a431f8641057e14cc31185b71ffe00ac317865f1a4105e65cb88dd143d053e944819f269e0834299814f019602a42a187e30e5e4cbc9fd86230c7e1e140058641058e0b342fe82bf0caa1b3c3e88fff0a4e131c28b836722ca11ac9e840cb815212c42a187e30e5e14cc0008205265e05e4311863f041a13ac06586692646187a0bcc00b0d3e22cc44d80b90b99032e000820d040a02a42a187e30e5e002c275855b0a66188c31f80cb02f2187a0cfc0a9096105e630e82bf05961222054d147015200042a187e30e5e081499784e10a861f8c3978205058e005c2f892c9040a0b1c2fb932f163e) (q (ReplayFast.packedGroup 6 0x372467680e708690186312801b019219bc338866d0c0e002c0468135093e03e40df81c71b4213bc74e818900c10236005866f0ce218940469377037e03e66bd80f9002d023643c8623011903f60058e3e8037188431180fd00360bba07ec01b0c42188c312821300e6132c6e240f98cde19c43368153029a33b49ac849e81a70bbc69840d1862e0aa2065c0c91912032c8fb8ab28197076c4e940c98016150c3f1872f0f0a032406580d10252061418440d18106034432c8a0e81a3020c06485430fc61f2c2d585b114a5032e06485430fc6020c065858914b5032604180c9019f017401440c98a861f8c04180c924fa032e04781d51565032653a865924de1f2a062ca250d4a4cba05bc4f709b5020e04180b10002083431e82af008e1144931833108de02da05ec1ef0f95020e2a187eb0f521f8c3cb80b9017a0cc406b926309fa145445d852901061f2c0648b9d05820312064c4130b5a321c6838ca8818b002c6298c6518ce324c90f40838a861f843f187cb119216ac1448c5518b22e842968082817b02c4157825101620c3c34b82af24c202de37080b58b720c3c93f80da8163150c3f18029015f215c197847903dd02a62968531196d02660fd82628123396c09f86d11f15023e062806900520312046d18900bd021e18681b710f9003e8fb800e8023005c0a78304801f004400785b7010e0a4c37e84b11cf24d3c1be8210810f16dc0438e790a660452043c639001e16dc10e80110e0600a4043831f02960bd414a816b283202d2043c63923c6004400780290b6e021c1c98f16810f16dc2ae83e31e2d0186245831514d5004680f800f005216dc2f485e3043a00441f1855d1ffe155418f860d03ee4ff45e5814b0ae60bd2008c00f0962003c0148bac801f004430691e300d2003c0ed80608023021c2dd85570022099c421866b011a18bc3118639254a187c5e180b10f3502363078202810f16ec2ab801104ce17a49f88842802316ec3178b2d011a004431c91e3099211bc31182190d9d004604680870b7618bc42185570c72478c00892a507c603f46a28cfd080e17ec01d408d810e16ec2ab884317860b0c98f895f082a023419f8cfd23c6193c30b851f111648ec23f8223115e047a046c84308f6407a043c5bb03ba155c3178843165a004468c808717860b0c03287a10e8a13e4a0285170dfe1b343ff8d1d029a1b5a043c5bb1a3207742dd8557108600443118639254a478c1ba855904320f8c6a2923b04d200ec30f8113023a0672041c63304410176000820500ba000410285430fc61cbc0058641008e2cb42dd8087087e3a7c31e926308a211bc05c916b066246a42ca80450dc2020c07b843d12962d6c2b086b10a861f8c397916b017208ec06784ff176d021e01e8069000208142a187e122e6002c04c80cb01720e74358808d010e17bc0ea8b80811b50045d24087810e2e0c0ea8a28810f16b43428505173100f6043808f0079021e0238b2d00d216ec74f863d24c615cc23783310d56011404180fb010d00f62dd803d012202a436382050aba0e44267808c81532f4c5dc876504e5024603485bb007a024204cca230a8600043f182050e5e1f2c005932f059a139411c85ad096a05e2048ca2316220d04057809101322f3c3b28c4f0b5a0ed204cc099019216b418b8ca314f6356c64640998cca486c39b87431312095418b8593039902465118bd3017a29fc2858c90811b024404680fb0105024601e80690bbe0be4214808785f20aaa041c2b91a8900f6023806905f202a474f803d00561312023cb2d028e071c0e180d1013202dc04385bb0a2e1984041932103ba138c023820f01a6046c2ac8091023d034e31185330c6e1b3a041c09909fa16ec04180b901523c5c21e80d28107026428b814701a2020c0348b2d01b209240e481c7016e021c27e85bb02da05dc11682f50c1a155c4218205080a09d4152811b0ab205240908a23035e168487680c90b5a203c07c4177965a16ec311817682db026428b814701a22cb404385bb0c4605b40bbc5330c5e18fc367416d813216ec78b414781321472069d1d30a850266412825d016e16ec069809904ee1b84138409981a616ec21f8147013209a42f4877f13fd051e2dd825d016e09d415c80d306b904c61e6801681a72cb42dd8573010e0102023c1c7019a2cb42dd8b350aba263c29a804705a6066c2c140b78b7619dc187825d016e2cd42ae86190c1a034c0a3840504de0ae42ee813101a203ba0a3c5bb016e2cd430686770aba1864069829f010e33e415c8041026336bc02240d3a4d615ea05bc5bb04ce178c05b853318164bf42dd82670bd202dc29980d304b22cb42b980870c1a18642f18e07061e19dc1d284f302da0bd205bc5bb04ce178c33b866b010e188c421926b016e187c346857a816f16ec13380d30bc6083c3358087165a188c30786bf0fe2145c05b85190ba208b416e40d38b76099c2f18e07010e2cb40698edf0ba21a3411680d1005a3af2043c08708de1f442dd861101de087c596861b087e08b4317806902621e6c1728bc3254a0be2098cb2d0b7610fc3e8822d0d55021e76f85bb0c3618bc42180690c4605dc0438131028e0be410c879b17864a920a3c61b0c22193c164828c8263186c30886170639046e0bb844b1e2d045631b870d05e61612007c00f1569) (ReplayFast.packedGroup 6 0x315406088c88267081400585430fc615341b787af214a3fd409389c880930c84024411989da005202cc0d50029012609980490e5e150c02c8479023204f42d58b73164e0b04035932e827b012402c8a230f95046651182910f95016602481190cba232408c853f16a2032402d800b052e0162099c53f028103b60648170810f0bc43a3407580ea199c18682b704f2059403a8667061a0adc1389381066a1b9436d86dd03c603b498c88bf271d01d603a84d90cd21984186834302ca021a03ac597035a19a4330824b066a021c19d82d505ae06ac13286e507ee49d498c80ed1c0e1bfc977807508661bd2095c65b08a6137431991e08253061c2c980e78b72039a08fcaa31569047676a84d71e1100e601c8e608237014418240bb80ca143a00dc01b0175045600d81ce8227006c180410b803641b2084c01b2525041e00d82c4820b006c20e404d80360132080c01b08d103f600d81fe81f3006c1e040e980361bca073c01b0921039600d8cae81a7006c0be40bf803605d2052c01b0af9028e00d82428133006c9bc408d80360e62041c01b088101fe00d8a4e80fb006c8d6407b803619e203cc01b0c3d01de1688f8680e728740a5845d0911008e01080230a7901666388b52802b00548fb8425156d014e0d48240807f0c5c0e6401580b22c0c029822b010601942bc80150a861f9401f93990fad00560398053002a2c0c315858f0c8e1f8c3d785c900b208ac041857918e22d3a039c05900a608ac58180830af20054039859100b631c45b1407380b2014c1158b03010615e4032807717fa2d8465385430e961f8c3f683130e5e1cec3ab833916622eea029c0791606014c03d8b030a861f8c397932f040a0004039407b80f22c0c32b813280f301ec6548b030a861f8c32b807880f72c0c2a187e300020814397932f177d01de58180770a861f8c3d7800b011e08ac32b805f040a429403cc8c918c101de581808f0456002c13e8b03011e08ac005807700d218a432b805911522efc591850f0b5e04245d4407780ee2c0c047822b00a632a203bcb03011e08ac039cb03001632a49a187e318be16b46f440718b62195c55683fd0f7501b62d98b5480d71fb43ab87e30e764d9c20093de80c30db41c08fee80b3282402c8252801b00f40064059a3ee2c0c047822b0c521a9411d4053801648442d68b9a808704ac63590a518e500fe3d8810b0b662d3a00dc06d007e188c338866d0036014c109820b03e621c200dc059007e006c336804307d217a2021c115008600fc00d86230ce218843368dc505de059413c4059808600fc00d866f0c4619c431086250cda23c477d819304f2146c08e80d28087189406485bd008613f4030800b100e01642b640618016016408e866f0ce219b424f404380860166312803f0cde19c40304043807e010c08e811307d20f7c02c806b1d3a3a6473b848d02b501ae31286210279016631280791a91010e3128305050a010c8788ee71d19010e05f803f8086180402c803f0c12044c224842100d601c434980410f5901c6304806b007e0164300867f0a3901ae01f80430226108403191f280b3006c33685e3054201640fc824880b319bc01f81130086112403882a10b7a13f400d86230ce21884336805904e201ac237800b116a0bbc1a38d811b5a36ac6da833705fd01ae6e486230c42189417780c900d501c634782a3032101ae40382fc8087045402190f119c9010e021806b21e24d5c731406b8c4a188c310830506d2032401f80430cde181c033c70b0af5010e18286230c4a0e0486c8e5c807f029401f811b0c4618941c0830501fa03e201fc6210c4a132c08a806b00860eac082811b00ce006c31186251d2e386c7288e7101d20a040de843701461abc1f78e990302079403e81011bca00fc24c93d905b634aa036c01b0cda178a035c043022611241d5811b003619b423785e3044e04546ba8e971ce2054c03683950d5d010e1d5811b0226006c33683d70bc601c402182a300d6359c7328e111cc606ec237848f01d21dfc0a181c1020e3642035c313003619b42f185bd0c46188431280731d323a746bd808d00d6123c1b78c7f01921fec13d4073803619b42f182a308de1dfc0e080731c3a148c70d407383be1abc93881151aea1be46ce40438c42189402180731ca1010e08983d70c42189402180731cc5010e08d807100ee06f430086950756019c00d86230c421894021807f1d3235ec710848f02ae023403580e905020dbc03d8c810d5e1424051407f80e201dc00d86230c42189403f8d5d1c36123c046806b06de002c63f407f8236010c03b81bd0c021a5430383ab0cde188c31280e90502077c35980e50d6e092c21987bf09ce026441a8dc109da15142b740778c4a18840398e9680e3006c08983d7020a046c16b80711c3a399474e80771ca501c6089811b0892006c33685e307ae0eac00d80e7023e3844731846f02be089c03f80711c89047e00d85231c363a6423781df044e1adc42f8e50823b189409a4105822a041208dc6210c4a04542658ce4822b188431280728227006c2b240598036188c338866d03e2016410940fd87a60f2473440f99cc60f2c74c408d98f220aa030c1650249006e00d80fd00c2006c00580f90c420be419d8e570cde188c338866d05b6052c50e8deb003e462424f828b2396)))) (q (q (ReplayFast.packedGroup 6 0xe631e85e9005a00a400e80a70a2a0abc0f685e10226128402280f5012e1a3c048865f0992041401c82f5057e047c43283670272057a0b1c1db051d057e01482c70e661cd43d9878b02c6057c2f986630a9d058e06591cf206a277a0afc02916a2399a08fccd1106a047a09cc0ad051d047e00b817303b62ac2085c2130c9e06243a740a78bd20abc00e9263066207b401682a50052498c1898e81022612845a88031802e0ccc8c8811f024e2aca017c64f0272017c0c4825b0161007601680290bd2024400e803107520e1c432801d239500b62f485e1055e024432f80a7013600bc016809f045a057c27884f30d1e187448784830215057e33b84f70d2e04d6007803c814f0ae443d80a70dc1044e04882df078e0c12083c107077e0ecc84c4107a1260f2c84d40398c6a003c048865f02261c949168bcc8007084c01c80030e3e2a1a06ec0d309dd01f603e851081af2a1c5458a9106922a3a04ac209265e1ccc39687c925ea0b0418140918ba202547d8838308de024205bd0711ee2093c83f4091812a1d2c06b85d1042602dc7278189012207ac14d906f00be02c411980c8812302dc7278213012a17442f3844b072e03dc0588245012102de04a874b0c7617442f38063087502563a583130c763a7c2e882a501ba041c007870d0c9a3e8c250846f047a17fc1d0859b16a202dc32c80950072464408fc11f1565025632c867316a20a54152831326fe069c09091911566241c04a8ab4816f19cc14a831312c2438c9bf91bd016e069c0b0812116da10945c14107854a1d2c189810702d6017c32c85ad065246440ad41078e960ca406e85ff0fa205ec2e8874b1d3e08f414a863b01ae07b410981890436017c000810700be0d9c1f6925905f2421a06ec2a501ae0c1423787d10dc203740bd80010312017c09a814904b6038a09ac36b020f14bc083408787ea0fe400a8287010d04a68c880ae820f196455640c388ba041a030c07501860c14034800109a2429c0948179026a0184035412980ea030c1828129002a01ac060934900bd01d603a80df82ce074c0a040db8d8e0322061d20d01860adc2dc85e91bee11240b186d4818716e4136920d0ba637dc06180db06160c9c06f414d871e0c12025c1d5011d00fe02f805b000201d418785b90b5600fc02580eb83b6059a025c52f0b5619640af810302860534318850504e6486c16086c7114a17142e181210096461c103831b08e6115c22a844501d500fe187805f0cb2039c55a803f029d016e01e830f00b500060008b0a8253000409440a9800202a201ec001007906960008c4e833f0004262419b800216820cbc0010949064e00084ba83230004305418f8002161a0c6c001035d062e0008b1083130004177415d800205720c2c00128410606000885482ff0004401417d80021d920bdc0010b9d05e6000851a82ef00042c9417580024fd20b8c00126a905b6000932882d7000447c41658002246a0afc00111a9056e00088d882af00044a7414f80022ee20a6c0011709052e0008c56829300045ab41478002316a0a1c00117d105060008a10827f000452a413d80022c62099c001167104360008b748207000460940ed80022f4a073c0011949038e0008ba281a3000459440cf800222e2064c001155503160008a7e8183000457040bd80022bea058c001152902be0008abe811f0004534406b80022bba032c58d0609017e0008b1480bb00042bb400d80020032021c0010052173a005cfb50029002622c801480030024005806500d2150c3f1872f000208149978a230ace1f2a005c0090086002c2a187e30e5e017402f400b8012190402185430fc61cbc005806b061e016c0008739047101ae44680bb1699017e00087390acd002e23286410016111a02dcd190175010e081800980ca016c02180090ae2017c0e9825e80bf010c93780e280b700242a187e30e2e32e46c98c6a8087150c3f1806500b608143d78009008602f202dc05b00ca002402f85430fc601ac5e2808f173901ae2a187e3001201ac2ce8c06811f16b405e406b8a861f8c00487170f96062c2a187e30e761cbc187800b062e475400a84f701a1010e005800900864e2c3248bc480cb01ac0648065019d01ae06480b10a861f8c04780090af201ac057859c817321ec05380da815f00242a187e30e5e0754062406b8012023c92e405b8a8602bc3f140098012150c3f2806b00b61164393801480b7016c09085430fc61cbc00485b126820ccc72f8aa080b701ac05c805b021a150c3f187af001600242d8891d06ce3a942f685f30b8d016e00485b10016150c3f187af040a374a024c74700290026060800900d60124073805b00ea002c5f58be117ca4d0c3f091730a0a1a145f3407580ea0c8a073c00b021a08142a187e30f5e42940738ba0818300240358049011e15e40738b7880130024060800b00d601245cc85790c5a043405c82051c2e2e82004c0c100122e92060c00901ce030457140e7821a08a42a140c1809215e4035400980164d0c3f091730fc61ebc03580c10b564294102810d001237a45cc93f708cd030662c823f174101ae06080e70192150c3f2801501da1c9c2d58ae30a861f943938a9d0266150c3f1872f001614fc99782c100d6158a073c049021a0c3c073413380be03062a187e3040a002c3d790a50266) (q (ReplayFast.packedGroup 6 0xbc6b2403b804e0462018c367000e00c41f1837b07ae000c21e846f027a030432b803f00c202c473a803b028100fe23780af00ca00ee29d8214806300c401d8001018216c45e88003015e04f432b843d06ce01940388427030e13e41028189014205dc29c85b9010609e201dc03100c20624000836700c202c42d98003027a195c556852f00bd00c60039147003210142db920b24d600ec0444007800e00c4001813c8063001c01f803102aa01e403480ae80f3055400c8657087a0d9c037c0c1016239d40a040318cae001c0c5836706f20004296806f02f600c2037c03f000e0184057403f800e195c21e8367007e05540608019028239d402d80b0807f001c33d836706f20004060807100ca00fc0c44065866a067a003c06f001e47dc3508065000d01be8fb8425157501b628184ff01cd018e1db830480ab0ecc182405187720c12027c3c5060901361e88304808b0efc182404387760c12020c3c3060900f61d8830480730f2c182403789a64bba017c4d3240d00b62698182802b13c400a402b89e60052014c4f70029009e27a80148047198400a401d8cea0072010c00f0175007633981508037000c07684b1034a05f420781928033000c015400d816e00347c0824d1f1900360d8849a800700348fb8023000600348fb800f000f25dc0ed8ab88007001c00c85b90bd210f42f185bd0a5e16ac31e800d23c612848fb8003002a196c344805509fa08bc93183311352001c1578e4d0169006631e800d23ee006404a801703b62a0a00cc00d001e084c8fb80170032076c58d4019953a000c00a865b0b561fcc3e187f50ef214bc00383f90d4e4bbc92685010b7a108a006c003002a196c31e80910316017c00680010b56006c00e80d100da1fcc2fe87c300321ab49a8918c803b18f402f800d0002006c04a80b08037001c2dc85e30b7a017c048818b0a62000c00a80210626498c27e801d019a009c160801b00de05dc0b4812b09be051a00dc003002a017c048818b0a62001c2dc85e30b7a009c00680010b560abc31e865f0af2006c363820507a9009e0a7835701c5008600385b90bc616f402f800d0002493400185c100be003400085ab002a0fe40c88181018e066a00ec0030a3100360038003002a00a4023926306260034014804724c60cc415785b70402001c05a803c801b388c04e80cf0d8605da003c003002a02441528007001e00a402385c10316017c15c92630a620c4c43d815b019e059419c84530c6648bc3a840078006005431e8007001a00748fb80210196005c6ff81db05822dfa010c0210047005c0ed8abc8043005c01082c1012a37fc544402183b62a6200ec00d008500660a4809501c5003631e846f0006001c157865f012204043708041057e170400a801703b637fc5594007800e170432f83231351001e02182af0c7a024432f91f723c61a843818b69020a0e9c429801880070abc31e80910cbe000c705802d019a00740068007054a17740f68643057200bc17c91e30d4204141d38019804e2192006c00f005200640064007800618f432f8091018613d422c8007064612bc24e81151071001e001863d0cbe02440618021006e008c00340379c1613d422c832d0b9612ba011c63d00060a74705802d019a116407e80910cbe112407b80fb060a035c7558105002e054c0eb4007800611640488e0b005a13d467c802305e213cc41a886501e6068c003402399f218f400184590122382c01680cd09ea0584069802305f2478c350857f060a0e9c0288917004f11fc00840238c9e063a010c63d00060074705802d019a13d432f868f01aa10342048ef5107203e409d82cf00f61764085401d8006116431e8e0b01fa00b427a80910cbe1a4c07791930cea16e42db829d018600742f3844901ee03ec18283a7004e478c32782cf002e0424257868308fe02b40ed81071d562a0a00ec63d0006382c07785b70b7219d4349802d019a13d422c82af0122197c152869b03da03d401782cf013201e443280230f1a0d6c1c280d3103e069a001c63d003a16a4237802d019a000c0bf8021054a176c3218693062604a2010c01d0b6e11bc0168003006e00842f340378122112407d8305074e0e0426383bc804300742db80910006062c054817f08de00b42dc86750ce616a42ec8021106a0ea401a845f095e132c08980f302490086000802106ce00c60c48aac8043132c1f583ad0609000e00e846f005a03342db863d0b72086c33a86730122197c8f1864f0426000c16a82cf00421a442ec85db09920264018886500fe49ac1c38561015603fa018c0cd0102175c04280dc804318f4001831323c6128400e91f708de16a434784c900c6179c1528030800700742dc85b70c7a11bc01680cd043619d433985a9055e024432f869324c617642ed8105006e0134283877d08c20d8c2748021009e04dc43281a101e6000a01bc63d23ee0bd415f803703de032c01c8575156900e60b18e66806f00e432c8b55006d00e657c897b25422bb201bc42d151500b615780b8803b00740078029003200f2013c52501610076237801d0c7a0abc048802d24c614543bf8027008900b6048887b00c6009e07d8305074e0e04013401d855e02442f085e9005a00a400e80a70a2a07b401c940f0efa008401b838710c900e601680290072010e021818901b5) (ReplayFast.packedGroup 6 0x1448b8011002a001c0984015923a4f8c0b74011825a0042002c00d27c613e40068009003200b419e87db003a0c3c33a8015000a06742cf8073123a18642aa8213004a00fc00d90a31dd600e484b400589f200340048019005a0cf43ed801d08fe11d40978a1d0332001200ec05500f5001600c802d002a002419e87db001a10f427c84a10132068c187800b072e039405380a3004a1dc4002803f0b7a019200ac00d087a00640168009067a196c25082b5235600d41b08011003a1f6c2aa8b3b00ba2d44281868880234f8c017400d803200b427c8009067a009c0068011024211fc23a812d004200ec00a83af122e00bc0ca80d9019a01ec1d3809b0066010401890be8023003427c835f2355003600c802d007a11fc01380090052003448b8010801b0cf4006801f02b2006a013c019005a0024385854b00790026004802b0e16016c023804880130024013857b008e016c013800900ce0126935803c808f23d40158049008e02cc2044049805649ac024404780561c2c02c891700b6002401380230032026423f800b00fa0c8c012803f002d011621285bf00f10106052805e807b0fb408d40338a061bea009c6572426049c00989c0805300f40148063009a3aea014cec500a23fda006c01f0052458c022914e800b0034002402d9df63dec0458e8b019a1252014c01f00a201348a5915709ae417a00ac02d0029000601480008043011c007802100d200f4745847f08ea11f4020870b006600ac001857a8067017c0108069007a3a2c37b80a9008e11fc23a8041017e11f4046861b0222029498a84310066000c74580410e161bdc2bd802d00ae00bc0ca80d9019a01ec04d804e806700cc288404f80be1bdc054804f260e03a40124069804213240344041808201aa052c2d1014901a6007804780be02a4034803d00420e9c7458041280a01aa020c047008101ae7859141008a44ca010c04b000601740358425004246dc0304025815a0a3a010c025004102b601280ac815700940fa40a9804a07a2053c02516d102860128290813f00940fe40019a7e000204ec0251351026e01290e2813318e400040978c6e000204ac02517d5024e0128c068123009451d408f804a2aca044c0251561021e0128be4810b00945f14083804a2682040c025134d01fe01289ac80f3009455e4077804a301203ac025130501c60128c0880df00946084043804a303201ec03d0006017201ec0250002010c01e805f00d6113c0f491e3094211b43c287a52615010e0128425156900f600086a1200601bc7f98081008600f48008f7b1fd901be9ab8fed00723eac75f406d894201a2035c017004a076c5594069a3c60002030c0251569017e6ac800080bb005c012814480b71c4c745804880971a84000401f803e016c031804a80b73c6478984d71dad01560008a3501ee03c201fc03f104d013e84f8ee90072425201fc03f007200f47724047807200f478a4041a2a20154795403b8d8a1ba402086f6805b00b4018803b008e00e4025c0791db5011e89c84d720ad00ee0268041023900c6018804d00823c3a018cf29007244fa016c01f0f02013c0414025a3ee0002010cab309462ad200dc50327b5006680f8000801f1c34000400b801e000600c800100b6002a00cc0250036050c012801b0266002c55a815b000216d40018103004200b400c803a803700c40018025031a006c0188019008e05b40a6804a808f0094018801b00320ebc0cd40198016009c000924b072214d400c85988063006c0058027001200c401080008063026c034401b82da006a016c025033600b4001806d031648f402f402d800200c4005401b80360004005802d0006055c073806d0042114c15680c4805b000c076401b8002002c016814f0c6214341da8175228e006a016c65b0002002c18b82e902ca00b4010808e800303ac0128ab50006040c2828143000216c4318815d114900ee1d7814c805b19943a187d723ba0e6a012c00301be03040058075004a062400084f900be00b40b8800b00ee03240498008804b00940058075006100b60058075004a04340168031a28e12c2016c00b00ea000432b81490f761cdc0c4932f01a100960308025000605c40c5800b08de008401d8047267a412c0248205063e18642cc8487022e00b40b6800b02ce00c4876404780160d9c1bc806e8077002c2378021068a1f5499e839106ce01ba015c00900750096005800300ea05ec02f818b027a009405e4019804e0024015400b80d6002c09381668017000c0b8819702da01c402f805d0b5a05ac02381350016156400c407180fe01c4071407f80fe01c40a5407f858237fc0b3402b80fe10240154083a0d6458c26b915c81033afc80180451fe501fe087840903cd01be0c2806e80f33c7426b8f288063017c018808725ad01de9d180b080e316b402f4069813e00aa01fcee302a6403a018c123027d007e79883cf1db9001e018800f0062001c31b801f007e393c32682b50a7601dc10b81e100d2167c1c283e700fd01a61c983d4801b3aac022800c80cb2644153898a807f00c400386370c9a00c400386370006478c98f847b24d600fc0158373007500fe01f93e310a221ca01fc031000e18dc001833d241649ac3ed82b51c9e007c1c2807700fd007e018837b27c6000c28e931f24d600ec8fb89a9003e))) (q (ReplayFast.packedGroup 3 0x2ac2518012802b0014047800d0086128c20840099446001404783fb001100460408005001a01dc049808f012e01b409380e1010900360028015011e0044006800b0132000c04080710b7201b40ec8005011e12dc030401583b6002c0018015002200344ae89f113de000415989c4802b074400b40118022026400b806d024e002c5a8800680230014006800b15d10036002800d00222b5400285b1008a09cc5724011801a00140018af0801b005c04c806d00060174006836f0b6234e481a400d802e076c044400180460002004c075041210e2003d2130bea17dc70040058006012c04e8009006e003400c802d0012) (q (ReplayFast.packedGroup 2 0x5400784a1000a018404791cf0f0a47a404881d300fd000600280610022000c047800d001216e40008013002e021c0298042802f0014030808f001e12848e787830f0a1e548f49169012a0fe40374013800a01840088003011e0dbc05584a323d21e147d380828013001403080110006023c050800906de) (ReplayFast.packedGroup 1 0x2c21280050022000c047800d00c2000400480a1000e021c1b78014800f0014047800f0942027c00340098002018400185b90026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39890 : (runProg 6 (evenMask 217) (s39890,get4 s39890 0) p39890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h93 h102 h103 h107 h112 h116 h117 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,Z7163,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R (R Z4909 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5630,Z1894,Z1894⟩,⟨(R u121 Z2949 121),Z6476,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z180,(R (R Z4186 u20 20) u84 84),Z7516,Z180⟩,⟨(R u7 Z1137 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,(R Z5760 u107 107),Z2180,Z2180⟩,⟨Z3230,Z6660,Z3230,Z3230⟩⟩,⟨⟨Z387,Z4560,(R Z7742 u28 28),Z387⟩,⟨Z1464,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨(R u48 Z2403 48),Z6048,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3500,(R Z6845 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4770 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1759 u102 102),(R Z5516 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2661 u116 116),Z6238,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z6975,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4002 u76 76),(R Z7253 u28 28),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R (R Z4970 u93 93) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1945 u46 46),(R Z5662 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6526 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4386 u93 93) u107 107),(R Z7562 u116 116),Z247⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,(R Z5810 u107 107),Z2242,Z2242⟩,⟨Z3322,Z6708,Z3322,Z3322⟩⟩,⟨⟨Z440,Z4630,(R (R Z7764 u28 28) u116 116),Z440⟩,⟨(R Z1578 u27 27),(R (R Z5226 u93 93) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u48 Z2459 48),Z6092,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3545,Z6871,Z3545,Z3545⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4827 u76 76) u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z5538 u93 93) u102 102) u117 117),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2740,(R Z6286 u116 116),Z2740,Z2740⟩,⟨Z3756,Z7010,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u76 76),(R Z7288 u116 116),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),Z4994,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u48 Z2035 48),(R Z5694 u117 117),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3071,(R (R Z6564 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),Z4422,Z7631,(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5126 u20 20) u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2261 48),(R Z5871 u117 117),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3378,Z6744,Z3378,Z3378⟩⟩,⟨⟨(R Z514 u27 27),Z4706,(R Z7810 u116 116),(R Z514 u27 27)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5249 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2572,Z6138,Z2572,Z2572⟩,⟨Z3595,Z6892,Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1829,(R Z5564 u93 93),Z1829,Z1829⟩,⟨Z2837,Z6378,Z2837,Z2837⟩,⟨Z3800,Z7060,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4124 u20 20) u84 84),Z7383,(R u65 Z71 65)⟩,⟨Z1103,(R Z5021 u107 107),Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z5728 u102 102) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6610,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4478 u107 107),(R Z7676 u116 116),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u91 Z1378 91),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2320 u46 46),Z6008,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3430,Z6795,Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R Z4747 u76 76) u117 117),(R Z7844 u116 116),Z599⟩,⟨(R u65 Z1701 65),Z5286,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2618,(R Z6194 u28 28),Z2618,Z2618⟩,⟨Z3645,Z6920,Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R (R Z4872 u76 76) u107 107) u117 117),Z811,Z811⟩,⟨Z1853,(R (R Z5599 u102 102) u107 107),Z1853,Z1853⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6428,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3858,(R Z7133 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3885,Z7182,(R u1 Z7 1)⟩,⟨(R u26 Z882 26),(R (R Z4913 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z5642,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6488 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4200 u93 93),(R Z7526 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z5777,Z2187,Z2187⟩,⟨(R Z3234 u64 64),Z6670,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4583,(R Z7748 u28 28),(R u1 Z404 1)⟩,⟨(R Z1472 u30 30),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u48 Z2409 48),Z6060,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3506,Z6857,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z653 16),(R Z4774 u76 76),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1764 u102 102),(R (R Z5521 u93 93) u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2665,Z6252,Z2665,Z2665⟩,⟨Z3712,(R Z6980 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4012 u76 76),Z7266,(R u65 Z26 65)⟩,⟨(R u91 Z958 91),(R (R Z4975 u93 93) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1981 7),Z5667,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R Z6538 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z270,(R Z4392 u93 93),(R Z7591 u28 28),Z270⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u48 Z2247 48),(R Z5824 u117 117),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3328,Z6715,Z3328,Z3328⟩⟩,⟨⟨(R u26 Z459 26),(R Z4635 u117 117),Z7776,(R u26 Z459 26)⟩,⟨(R u91 Z1586 91),(R Z5233 u93 93),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6100,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3550,Z6875,Z3550,Z3550⟩⟩,⟨⟨Z705,(R (R Z4834 u76 76) u117 117),Z705,Z705⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5543 u93 93),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2772,Z6352,Z2772,Z2772⟩,⟨Z3762,Z7023,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4067 u93 93),Z7337,(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5000,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u120 Z2075 120),Z5701,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6576,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4434 u107 107),Z7639,(R u71 Z318 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5130 u20 20) u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z5968,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3385,Z6757,Z3385,Z3385⟩⟩,⟨⟨(R u91 Z531 91),(R Z4719 u117 117),Z7820,(R u91 Z531 91)⟩,⟨Z1659,Z5256,Z1659,Z1659⟩,⟨(R Z2581 u58 58),Z6154,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3609,Z6896,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1833,(R (R Z5577 u93 93) u117 117),Z1833,Z1833⟩,⟨(R Z2848 u56 56),(R Z6394 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3806,Z7083,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4139 u20 20) u84 84),Z7387,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z5027 u107 107),Z1114,Z1114⟩,⟨Z2151,(R Z5741 u102 102),Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z6622 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4516 u102 102),Z7699,(R u7 Z340 7)⟩,⟨(R u91 Z1386 91),(R (R Z5151 u20 20) u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2334,Z6016,Z2334,Z2334⟩,⟨Z3446,Z6801,Z3446,Z3446⟩⟩,⟨⟨Z609,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z609,Z609⟩,⟨Z1723,(R Z5299 u117 117),Z1723,Z1723⟩,⟨Z2625,Z6204,Z2625,Z2625⟩,⟨Z3656,Z6926,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4879 u76 76) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1862,(R Z5606 u102 102),Z1862,Z1862⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6440,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3862,Z7139,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3976 u76 76),Z7209,(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4919 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R Z5649 u117 117),Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6502,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4239 u117 117),Z7533,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z5788,Z2198,Z2198⟩,⟨(R Z3258 u128 128),Z6680,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4592 u107 107),(R (R Z7752 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5185 u20 20) u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2417,Z6070,Z2417,Z2417⟩,⟨Z3522,(R Z6861 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4783 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1777,(R Z5526 u93 93),Z1777,Z1777⟩,⟨Z2680,Z6262,Z2680,Z2680⟩,⟨Z3719,Z6988,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4026 u76 76),Z7275,(R u65 Z30 65)⟩,⟨Z1028,Z4981,Z1028,Z1028⟩,⟨(R u7 Z1990 7),(R Z5674 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6550 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4407 u93 93) u117 117),Z7615,(R Z295 u102 102)⟩,⟨(R u120 Z1212 120),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2252,(R Z5833 u117 117),Z2252,Z2252⟩,⟨Z3352,Z6723,Z3352,Z3352⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4646,Z7786,(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1598 91),(R Z5238 u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2518 57),Z6114,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3566,(R Z6881 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4840 u76 76) u107 107),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1821,(R Z5549 u93 93),Z1821,Z1821⟩,⟨(R u62 Z2789 62),(R Z6362 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3778,Z7047,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4086 u107 107),(R Z7359 u28 28),(R u65 Z63 65)⟩,⟨Z1080,(R Z5006 u102 102),Z1080,Z1080⟩,⟨(R u57 Z2089 57),(R (R Z5708 u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3121 u116 116),Z6586,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4455 u117 117),(R Z7649 u28 28),(R u71 Z324 71)⟩,⟨(R u91 Z1369 91),(R (R Z5136 u20 20) u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5988,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3412,Z6761,Z3412,Z3412⟩⟩,⟨⟨Z550,(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z7825 u116 116),Z550⟩,⟨(R u1 Z1677 1),(R Z5262 u102 102),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2596,(R Z6164 u116 116),Z2596,Z2596⟩,⟨Z3614,Z6900,Z3614,Z3614⟩⟩,⟨⟨(R u16 Z770 16),(R Z4860 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1837,(R (R Z5583 u93 93) u117 117),Z1837,Z1837⟩,⟨(R u120 Z2856 120),Z6404,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3824,Z7101,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4154 u20 20) u84 84) u107 107),Z7505,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,Z5034,Z1124,Z1124⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5748 u102 102) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6638,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4535 u102 102),Z7719,(R u7 Z344 7)⟩,⟨(R u91 Z1391 91),(R (R Z5156 u20 20) u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z6028,Z2345,Z2345⟩,⟨Z3458,Z6815,Z3458,Z3458⟩⟩,⟨⟨Z621,(R (R (R Z4758 u20 20) u76 76) u84 84),Z621,Z621⟩,⟨Z1735,(R Z5308 u117 117),Z1735,Z1735⟩,⟨Z2651,Z6212,Z2651,Z2651⟩,⟨Z3668,Z6952,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),(R Z4893 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1869 u116 116),Z5615,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2941 57),Z6448,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3868,Z7152,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7227,(R u1 Z18 1)⟩,⟨(R Z915 u90 90),Z4927,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z5657 u102 102),Z1931,Z1931⟩,⟨(R u121 Z2961 121),Z6516,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4379 u93 93) u102 102),(R Z7544 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z5795 u107 107),Z2207,Z2207⟩,⟨Z3317,(R Z6694 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R Z4614 u107 107),(R (R Z7757 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1563,(R (R Z5192 u20 20) u84 84),Z1563,Z1563⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6080,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3528,Z6866,Z3528,Z3528⟩⟩,⟨⟨Z695,(R (R Z4820 u76 76) u93 93),Z695,Z695⟩,⟨Z1789,(R (R (R Z5533 u93 93) u102 102) u107 107),Z1789,Z1789⟩,⟨Z2729,Z6272,Z2729,Z2729⟩,⟨Z3737,(R Z6998 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4035 u76 76) u117 117),(R Z7281 u116 116),(R u65 Z34 65)⟩,⟨Z1044,Z4989,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5681,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6556 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4416 u93 93),(R Z7621 u116 116),(R u7 Z304 7)⟩,⟨(R u120 Z1224 120),(R (R Z5121 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2256,(R Z5859 u117 117),Z2256,Z2256⟩,⟨Z3359,(R Z6738 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z491 u90 90),Z4690,Z7803,(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z6888,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4845 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R (R Z5557 u93 93) u107 107),Z1825,Z1825⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6370,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3789,(R Z7051 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R Z7375 u116 116),(R u65 Z67 65)⟩,⟨Z1088,Z5015,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6596 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4464,Z7667,(R u71 Z330 71)⟩,⟨(R u91 Z1374 91),(R (R (R Z5140 u20 20) u84 84) u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨Z3424,Z6773,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4740 u76 76) u102 102),Z7831,(R u16 Z557 16)⟩,⟨(R u65 Z1694 65),(R Z5267 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2610 u116 116),Z6184,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3620,Z6909,Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R Z4866 u76 76),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨Z1846,Z5592,Z1846,Z1846⟩,⟨(R u120 Z2907 120),Z6422,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3835,Z7122,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7509,(R Z162 u20 20)⟩,⟨Z1128,Z5050,Z1128,Z1128⟩,⟨Z2171,(R Z5755 u107 107),Z2171,Z2171⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6648 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4548 u102 102),(R Z7735 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2393 126),Z6036,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R Z6841 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z632,(R (R (R Z4763 u20 20) u76 76) u84 84),Z632,Z632⟩,⟨Z1752,(R (R Z5510 u93 93) u102 102),Z1752,Z1752⟩,⟨Z2657,Z6224,Z2657,Z2657⟩,⟨Z3677,(R Z6957 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R Z4903 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R (R Z5621 u107 107) u117 117),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6464,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3876,Z7158,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R Z7165 u116 116),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z4910 u20 20) u84 84) u102 102),Z859,Z859⟩,⟨Z1895,Z5631,Z1895,Z1895⟩,⟨(R u121 Z2950 121),Z6480,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4187 u20 20) u84 84),Z7518,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,Z5766,Z2183,Z2183⟩,⟨Z3231,Z6664,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4568,(R Z7744 u28 28),(R u1 Z389 1)⟩,⟨(R Z1469 u30 30),(R (R Z5170 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2404 48),Z6050,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3501,(R (R Z6846 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u93 93),(R Z4771 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1760 u102 102),(R (R Z5517 u93 93) u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2662 u116 116),Z6240,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,Z6976,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4006 u76 76) u102 102),(R Z7254 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z4971 u93 93),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1948 u46 46),(R Z5663 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6528 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z267,(R (R Z4388 u93 93) u107 107),(R Z7564 u116 116),Z267⟩,⟨(R u71 Z1175 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2243 48),(R (R Z5812 u107 107) u117 117),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3324,(R Z6710 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u26 Z452 26),Z4632,(R Z7765 u28 28),(R u26 Z452 26)⟩,⟨(R Z1579 u27 27),(R Z5227 u93 93),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z6094 u116 116),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3546,(R Z6872 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z702 u80 80),(R Z4828 u76 76),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1814 u103 103),(R (R Z5540 u93 93) u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2741,(R Z6288 u116 116),Z2741,Z2741⟩,⟨Z3758,Z7016,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4050 u20 20) u84 84),(R Z7290 u116 116),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),Z4996,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u48 Z2041 48),Z5696,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3079,(R Z6568 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z315 7),(R Z4426 u102 102),(R Z7633 u28 28),(R u7 Z315 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2262,Z5956,Z2262,Z2262⟩,⟨Z3380,Z6745,Z3380,Z3380⟩⟩,⟨⟨Z515,Z4707,(R Z7813 u116 116),Z515⟩,⟨(R (R Z1656 u80 80) u128 128),Z5250,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2573,Z6144,Z2573,Z2573⟩,⟨Z3596,Z6893,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4851 u76 76) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R Z5565 u93 93),Z1830,Z1830⟩,⟨Z2839,Z6380,Z2839,Z2839⟩,⟨Z3801,Z7061,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4134 u20 20) u84 84) u93 93),Z7384,Z87⟩,⟨Z1105,(R Z5023 u107 107),Z1105,Z1105⟩,⟨(R Z2131 u107 107),(R Z5731 u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 Z3181 62),Z6614,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4499 u117 117),(R Z7691 u28 28),(R u7 Z337 7)⟩,⟨(R u91 Z1379 91),(R (R (R Z5147 u20 20) u84 84) u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2322,Z6012,Z2322,Z2322⟩,⟨Z3441,Z6798,Z3441,Z3441⟩⟩,⟨⟨Z603,(R Z4749 u76 76),(R Z7846 u116 116),Z603⟩,⟨(R u65 Z1703 65),Z5287,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6196 u28 28),Z2619,Z2619⟩,⟨Z3647,(R Z6922 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4874 u76 76) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1855,(R Z5602 u102 102),Z1855,Z1855⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6432,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3859,(R Z7134 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3886,Z7203,(R u1 Z11 1)⟩,⟨(R Z887 u20 20),(R (R Z4915 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1921 u102 102) u103 103) u117 117),Z5645,(R (R (R Z1921 u102 102) u103 103) u117 117),(R (R (R Z1921 u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2954 121),Z6492,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4211 u102 102),(R Z7528 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2188,Z5782,Z2188,Z2188⟩,⟨(R Z3235 u64 64),Z6672,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4584,(R Z7749 u28 28),(R u1 Z405 1)⟩,⟨(R u126 Z1541 126),(R (R Z5181 u20 20) u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2411 48),(R Z6062 u28 28),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3517,Z6858,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4775 u76 76) u107 107),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1765,(R Z5522 u93 93),Z1765,Z1765⟩,⟨Z2668,(R Z6254 u28 28),Z2668,Z2668⟩,⟨Z3713,(R Z6982 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4014 u76 76) u107 107),Z7267,(R u65 Z27 65)⟩,⟨(R u91 Z961 91),(R Z4978 u93 93),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1984 7),(R Z5668 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z6544 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z284,(R Z4399 u93 93),(R Z7593 u28 28),Z284⟩,⟨(R Z1206 u56 56),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2248 48),Z5827,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,Z6717,Z3337,Z3337⟩⟩,⟨⟨Z462,(R Z4636 u117 117),Z7782,Z462⟩,⟨Z1588,(R Z5234 u93 93),Z1588,Z1588⟩,⟨Z2507,Z6102,Z2507,Z2507⟩,⟨Z3551,(R Z6876 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z4836 u76 76),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1818,(R Z5545 u93 93),Z1818,Z1818⟩,⟨(R u62 Z2777 62),Z6354,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R Z7025 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4068 u93 93),Z7347,(R u1 Z43 1)⟩,⟨Z1076,(R Z5002 u102 102),Z1076,Z1076⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5703 u117 117),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6578,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4435 u107 107),(R Z7641 u116 116),(R u71 Z319 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5132 u20 20) u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5976,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3386,Z6758,Z3386,Z3386⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4730,(R Z7821 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z5257,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2582 u58 58),Z6155,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3610,Z6897,Z3610,Z3610⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4857 u76 76) u102 102),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1834,(R Z5579 u93 93),Z1834,Z1834⟩,⟨(R Z2849 u56 56),Z6398,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3818,Z7084,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4140 u20 20) u84 84),(R Z7390 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z5028 u107 107),Z1116,Z1116⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5742 u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3199 126),Z6626,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4518 u102 102) u107 107),Z7706,(R u7 Z341 7)⟩,⟨(R u91 Z1388 91),(R (R Z5152 u20 20) u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z6020,Z2336,Z2336⟩,⟨Z3447,Z6803,Z3447,Z3447⟩⟩,⟨⟨Z615,(R (R (R Z4755 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨Z1724,Z5301,Z1724,Z1724⟩,⟨Z2629,Z6208,Z2629,Z2629⟩,⟨Z3658,Z6928,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z827 1),(R Z4881 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1865 u116 116),(R Z5607 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2938 57),(R Z6442 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3863,Z7146,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3977 u20 20) u76 76) u84 84),(R Z7213 u116 116),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4920 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1927,Z5652,Z1927,Z1927⟩,⟨(R u121 Z2958 121),Z6508,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),Z7539,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,(R Z5790 u107 107),Z2200,Z2200⟩,⟨(R Z3259 u128 128),(R Z6684 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4598 u107 107),(R Z7754 u28 28),(R u65 Z422 65)⟩,⟨Z1553,(R (R Z5186 u20 20) u84 84),Z1553,Z1553⟩,⟨Z2427,Z6076,Z2427,Z2427⟩,⟨Z3524,Z6863,Z3524,Z3524⟩⟩,⟨⟨Z683,(R (R Z4813 u76 76) u93 93),Z683,Z683⟩,⟨Z1782,(R (R Z5528 u93 93) u117 117),Z1782,Z1782⟩,⟨(R (R Z2689 u20 20) u56 56),Z6264,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3722,(R Z6990 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4028 u76 76),Z7278,(R u65 Z31 65)⟩,⟨Z1032,Z4983,Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5675 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z6552 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4408 u93 93) u117 117),Z7618,(R Z296 u102 102)⟩,⟨(R u120 Z1217 120),(R (R Z5117 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2253 48),(R Z5834 u117 117),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3353,Z6725,Z3353,Z3353⟩⟩,⟨⟨(R Z488 u76 76),Z4648,Z7798,(R Z488 u76 76)⟩,⟨(R Z1603 u93 93),Z5239,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u121 Z2535 121),Z6116,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z6884,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R Z4841 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z5550 u93 93),Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z6364 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3780,Z7048,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4088 u107 107),(R (R Z7360 u28 28) u116 116),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5008 u102 102) u117 117),Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z5711 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6590,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4456 u117 117),(R (R Z7650 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u91 Z1370 91),(R (R Z5137 u20 20) u84 84),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2295,(R Z5990 u28 28),Z2295,Z2295⟩,⟨Z3413,(R Z6762 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u16 Z551 16),(R Z4734 u76 76),Z7827,(R u16 Z551 16)⟩,⟨(R u1 Z1678 1),(R Z5263 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2605,Z6168,Z2605,Z2605⟩,⟨Z3615,Z6903,Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4862 u76 76),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1838,(R Z5586 u93 93),Z1838,Z1838⟩,⟨(R u120 Z2858 120),Z6408,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3825,Z7107,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4166 u20 20) u84 84),Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,Z5035,Z1125,Z1125⟩,⟨Z2164,(R (R Z5749 u102 102) u117 117),Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z6639,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4539 u102 102) u117 117),(R Z7721 u116 116),(R u71 Z361 71)⟩,⟨(R u91 Z1392 91),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2346,Z6030,Z2346,Z2346⟩,⟨Z3469,Z6818,Z3469,Z3469⟩⟩,⟨⟨Z623,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z623,Z623⟩,⟨Z1740,(R Z5309 u117 117),Z1740,Z1740⟩,⟨Z2652,Z6216,Z2652,Z2652⟩,⟨Z3670,Z6953,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),(R Z4897 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1870 u116 116),Z5616,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2942 57),Z6452,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3873,Z7153,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3994 u76 76) u93 93),Z7232,(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4933 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1934,(R Z5658 u102 102),Z1934,Z1934⟩,⟨(R u121 Z2962 121),Z6518,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4380 u93 93) u102 102),(R Z7550 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R Z5805 u107 107),Z2210,Z2210⟩,⟨Z3318,Z6700,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R Z4616 u107 107),(R Z7759 u28 28),(R u65 Z430 65)⟩,⟨Z1569,(R Z5222 u93 93),Z1569,Z1569⟩,⟨(R (R Z2451 u103 103) u112 112),Z6082,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3530,(R Z6867 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z696,(R (R (R Z4822 u76 76) u93 93) u117 117),Z696,Z696⟩,⟨Z1790,(R (R Z5534 u93 93) u102 102),Z1790,Z1790⟩,⟨Z2731,Z6276,Z2731,Z2731⟩,⟨Z3738,(R (R Z6999 u28 28) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4036 u76 76) u117 117),Z7282,Z35⟩,⟨Z1046,Z4990,Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5685,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3055 121),(R Z6558 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4418 u93 93),Z7627,(R u7 Z305 7)⟩,⟨(R u120 Z1228 120),(R (R Z5122 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2258,(R Z5864 u117 117),Z2258,Z2258⟩,⟨Z3372,Z6741,Z3372,Z3372⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4691,(R Z7806 u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨Z1637,Z5246,Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z6889,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R Z4847 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1826,(R Z5560 u93 93),Z1826,Z1826⟩,⟨(R u126 Z2816 126),Z6372,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3793,Z7055,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4121 u20 20) u84 84),Z7377,(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z5017 u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2117 121),(R (R Z5723 u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6600,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4466,Z7673,(R (R u71 Z333 71) u103 103)⟩,⟨(R u91 Z1375 91),(R (R (R Z5142 u20 20) u84 84) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2316 u46 46),Z6000,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3425,Z6774,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z4742 u76 76) u107 107),Z7834,(R u16 Z559 16)⟩,⟨(R u65 Z1695 65),(R Z5273 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,Z6188,Z2611,Z2611⟩,⟨Z3633,Z6911,Z3633,Z3633⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R Z4867 u76 76),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1848,(R Z5594 u117 117),Z1848,Z1848⟩,⟨(R u120 Z2908 120),Z6424,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3837,Z7124,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7510 u116 116),Z163⟩,⟨Z1129,(R Z5052 u117 117),Z1129,Z1129⟩,⟨Z2173,(R Z5756 u107 107),Z2173,Z2173⟩,⟨Z3211,Z6650,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z367 71),(R Z4550 u102 102),(R Z7737 u28 28),(R u71 Z367 71)⟩,⟨Z1458,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1458,Z1458⟩,⟨(R (R Z2396 u102 102) u112 112),Z6038,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3488,(R Z6842 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z638,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z638,Z638⟩,⟨Z1753,(R (R Z5512 u93 93) u107 107),Z1753,Z1753⟩,⟨Z2658,(R Z6226 u116 116),Z2658,Z2658⟩,⟨Z3689,Z6965,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4904 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5624 u107 107),Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6468,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3877,Z7159,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z7167,(R u1 Z5 1)⟩,⟨Z864,(R (R Z4911 u20 20) u84 84),Z864,Z864⟩,⟨Z1897,Z5638,Z1897,Z1897⟩,⟨(R u121 Z2951 121),Z6484,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4188 u20 20) u84 84),(R Z7520 u116 116),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2185,Z5767,Z2185,Z2185⟩,⟨(R Z3232 u64 64),(R Z6666 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4575 u117 117),(R Z7745 u28 28),(R u1 Z392 1)⟩,⟨(R Z1470 u30 30),(R (R Z5171 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 Z2407 48),Z6052,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3503,Z6850,Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),(R Z4772 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1761 u102 102),(R Z5519 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2663 u116 116),Z6244,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z6977,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4008 u76 76) u102 102),(R (R Z7255 u28 28) u116 116),(R u65 Z24 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z4973 u93 93),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1949 u46 46),Z5664,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6532,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z268,(R Z4390 u93 93),Z7572,Z268⟩,⟨Z1182,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨Z2245,(R Z5816 u107 107),Z2245,Z2245⟩,⟨Z3325,(R Z6712 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z453,(R Z4633 u117 117),(R Z7767 u28 28),Z453⟩,⟨(R u91 Z1584 91),(R Z5230 u93 93),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R Z6096 u116 116),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3547,Z6873,Z3547,Z3547⟩⟩,⟨⟨Z703,(R Z4830 u76 76),Z703,Z703⟩,⟨(R Z1815 u107 107),(R (R Z5541 u93 93) u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2744,Z6292,Z2744,Z2744⟩,⟨Z3759,(R Z7020 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4052 u20 20) u84 84),Z7314,(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4997,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u48 Z2045 48),(R Z5698 u117 117),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6570,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4427 u102 102),Z7636,(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5128 u20 20) u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2282,Z5960,Z2282,Z2282⟩,⟨Z3382,(R Z6746 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z518 u27 27),(R Z4714 u117 117),(R Z7815 u116 116),(R Z518 u27 27)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5252,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2576,Z6148,Z2576,Z2576⟩,⟨Z3606,Z6894,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4853 u76 76) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5573 u93 93) u117 117),Z1831,Z1831⟩,⟨Z2840,Z6386,Z2840,Z2840⟩,⟨Z3803,Z7062,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4136 u20 20) u84 84) u93 93),Z7385,Z88⟩,⟨Z1108,(R Z5024 u107 107),Z1108,Z1108⟩,⟨Z2136,(R Z5738 u102 102),Z2136,Z2136⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6618,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4508,(R Z7693 u28 28),(R u7 Z338 7)⟩,⟨(R u91 Z1381 91),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2325,Z6014,Z2325,Z2325⟩,⟨Z3443,Z6799,Z3443,Z3443⟩⟩,⟨⟨Z605,(R Z4750 u76 76),(R Z7849 u116 116),Z605⟩,⟨(R u65 Z1704 65),(R Z5288 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6200,Z2620,Z2620⟩,⟨Z3649,Z6924,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4875 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1857,(R Z5603 u102 102),Z1857,Z1857⟩,⟨(R (R u120 Z2928 120) u128 128),Z6434,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3860,(R (R Z7135 u28 28) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u107 107),Z7204,(R u1 Z12 1)⟩,⟨Z897,(R (R Z4916 u20 20) u84 84),Z897,Z897⟩,⟨(R (R Z1922 u102 102) u117 117),Z5646,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2955 121),(R Z6496 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4212 u102 102),(R (R Z7529 u28 28) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5065 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z5784 u117 117),Z2194,Z2194⟩,⟨Z3254,Z6674,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z415 65),Z4586,(R Z7750 u28 28),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R (R Z5182 u20 20) u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2413,(R Z6064 u28 28),Z2413,Z2413⟩,⟨Z3519,Z6859,Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R Z4780 u76 76) u117 117),Z657,Z657⟩,⟨Z1771,(R (R Z5523 u93 93) u107 107),Z1771,Z1771⟩,⟨Z2669,(R Z6256 u28 28),Z2669,Z2669⟩,⟨Z3715,Z6985,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4018 u76 76),Z7272,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z4979,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1986 7),Z5670,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R Z6546 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z287,(R Z4403 u93 93),Z7599,Z287⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5114 u20 20) u84 84) u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u48 Z2249 48),(R Z5828 u117 117),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3341,Z6719,Z3341,Z3341⟩⟩,⟨⟨Z473,Z4643,Z7783,Z473⟩,⟨Z1589,Z5235,Z1589,Z1589⟩,⟨(R u57 Z2509 57),Z6104,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6878,Z3563,Z3563⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4837 u76 76),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1819,(R Z5546 u93 93),Z1819,Z1819⟩,⟨(R u62 Z2780 62),Z6358,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3775,(R Z7032 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4070,(R Z7356 u28 28),(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5003 u102 102) u107 107),Z1077,Z1077⟩,⟨Z2083,(R Z5704 u117 117),Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),Z6580,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4438,(R Z7646 u28 28),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5133 u20 20) u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5980,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3388,Z6759,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z547 16),Z4731,Z7823,(R u16 Z547 16)⟩,⟨(R u1 Z1666 1),(R Z5258 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u58 58),Z6160,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3611,Z6898,Z3611,Z3611⟩⟩,⟨⟨(R u48 (R u16 Z762 16) 48),(R (R Z4858 u76 76) u102 102),(R u48 (R u16 Z762 16) 48),(R u48 (R u16 Z762 16) 48)⟩,⟨Z1835,(R Z5580 u93 93),Z1835,Z1835⟩,⟨(R Z2850 u56 56),Z6400,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3821,Z7089,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4142 u20 20) u84 84),Z7495,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z5031,Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5743 u102 102) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6632,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4524 u102 102),Z7712,(R u16 (R u7 Z342 7) 16)⟩,⟨(R u91 Z1389 91),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,(R Z6022 u116 116),Z2342,Z2342⟩,⟨Z3452,(R Z6804 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z618,(R (R (R Z4756 u20 20) u76 76) u84 84),Z618,Z618⟩,⟨Z1726,Z5305,Z1726,Z1726⟩,⟨Z2632,Z6210,Z2632,Z2632⟩,⟨Z3661,Z6947,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),(R Z4882 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1867 u116 116),Z5609,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2939 57),(R Z6444 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3864,Z7147,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3978 u20 20) u76 76) u84 84),Z7221,(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z4925,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1928,(R Z5653 u102 102),Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6511,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4247,Z7541,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R (R Z5792 u107 107) u117 117),Z2204,Z2204⟩,⟨(R Z3260 u128 128),Z6688,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4602 u107 107),(R Z7755 u28 28),(R u65 Z424 65)⟩,⟨Z1555,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1555,Z1555⟩,⟨Z2443,Z6078,Z2443,Z2443⟩,⟨Z3525,Z6864,Z3525,Z3525⟩⟩,⟨⟨Z684,(R (R (R Z4815 u76 76) u93 93) u102 102),Z684,Z684⟩,⟨Z1787,(R Z5530 u93 93),Z1787,Z1787⟩,⟨(R (R Z2691 u20 20) u56 56),Z6268,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3733,(R Z6995 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),Z7279,(R u65 Z32 65)⟩,⟨Z1038,Z4986,Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z5678 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),(R Z6554 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4414 u93 93),Z7619,(R Z297 u102 102)⟩,⟨Z1222,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨(R u48 Z2254 48),Z5837,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3355,Z6726,Z3355,Z3355⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4679 u117 117),Z7799,(R (R Z489 u76 76) u90 90)⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6120,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z6885,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R Z4843 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1823,(R (R Z5551 u93 93) u107 107),Z1823,Z1823⟩,⟨(R u62 Z2792 62),Z6366,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3782,Z7049,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4092,Z7364,(R u65 Z65 65)⟩,⟨Z1083,(R Z5010 u102 102),Z1083,Z1083⟩,⟨(R u57 Z2097 57),(R (R Z5713 u102 102) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3124,Z6592,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z327 71),Z4461,Z7654,(R u71 Z327 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5138 u20 20) u84 84) u102 102),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2306,(R Z5992 u28 28),Z2306,Z2306⟩,⟨Z3417,Z6771,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z553 16),(R Z4738 u76 76),(R Z7828 u116 116),(R u16 Z553 16)⟩,⟨(R u65 Z1689 65),(R (R Z5264 u102 102) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6172,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3616,Z6905,Z3616,Z3616⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R Z4863 u76 76),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1839,(R Z5587 u102 102),Z1839,Z1839⟩,⟨(R u120 Z2860 120),Z6416,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3830,Z7112,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4167 u20 20) u84 84),Z7507,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R Z5043 u117 117),Z1126,Z1126⟩,⟨Z2166,(R Z5752 u102 102),Z2166,Z2166⟩,⟨(R u126 Z3208 126),Z6644,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4540 u102 102) u117 117),(R Z7728 u116 116),(R u71 Z363 71)⟩,⟨(R u91 Z1393 91),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u126 Z2380 126),Z6031,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,Z6823,Z3470,Z3470⟩⟩,⟨⟨Z625,(R (R (R Z4760 u20 20) u76 76) u84 84),Z625,Z625⟩,⟨Z1741,Z5312,Z1741,Z1741⟩,⟨Z2655,Z6218,Z2655,Z2655⟩,⟨Z3672,Z6954,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4899 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,(R Z5617 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2943 57),(R Z6456 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3874,Z7155,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3996 u76 76) u93 93),Z7242,(R u65 Z20 65)⟩,⟨Z917,(R Z4966 u93 93),Z917,Z917⟩,⟨Z1936,(R (R Z5659 u102 102) u117 117),Z1936,Z1936⟩,⟨(R u121 Z2963 121),Z6522,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4383 u93 93),Z7553,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5104 u20 20) u84 84) u93 93) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2212,(R Z5806 u107 107),Z2212,Z2212⟩,⟨Z3319,(R Z6702 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R Z4618 u107 107),(R (R Z7761 u28 28) u116 116),(R u65 Z431 65)⟩,⟨(R Z1574 u27 27),(R (R Z5224 u93 93) u102 102),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z6084,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3531,Z6869,Z3531,Z3531⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4824 u76 76) u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1791,(R (R Z5536 u93 93) u102 102),Z1791,Z1791⟩,⟨Z2735,Z6278,Z2735,Z2735⟩,⟨Z3741,Z7003,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u76 76),(R Z7285 u116 116),(R u1 Z36 1)⟩,⟨Z1047,(R Z4991 u102 102),Z1047,Z1047⟩,⟨Z2030,Z5686,Z2030,Z2030⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6560 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4419 u93 93),(R Z7628 u116 116),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2259 48),(R Z5865 u117 117),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3373,Z6742,Z3373,Z3373⟩⟩,⟨⟨Z493,(R Z4695 u117 117),Z7808,Z493⟩,⟨Z1643,(R Z5247 u102 102),Z1643,Z1643⟩,⟨(R Z2556 u117 117),(R Z6132 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3593,Z6890,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R Z4848 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1827,(R Z5561 u93 93),Z1827,Z1827⟩,⟨Z2825,Z6374,Z2825,Z2825⟩,⟨Z3795,Z7056,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4122 u20 20) u84 84),Z7378,(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),Z5019,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z5724 u102 102) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6602,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z334,Z4467,Z7674,Z334⟩,⟨(R u91 Z1376 91),(R (R (R Z5143 u20 20) u84 84) u102 102),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2318 u46 46),Z6004,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3427,(R Z6777 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z561,(R Z4745 u76 76),(R Z7835 u116 116),Z561⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2612 u116 116),Z6190,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3642,Z6912,Z3642,Z3642⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R Z4868 u76 76) u107 107),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1849,Z5596,Z1849,Z1849⟩,⟨(R u120 Z2914 120),Z6426,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3839,(R Z7128 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4182 u20 20) u84 84),(R Z7512 u28 28),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R Z5053 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2175,(R (R Z5757 u107 107) u117 117),Z2175,Z2175⟩,⟨Z3228,Z6652,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z370 71),(R Z4551 u102 102),(R Z7738 u28 28),(R u71 Z370 71)⟩,⟨Z1459,(R (R (R Z5164 u20 20) u84 84) u107 107),Z1459,Z1459⟩,⟨Z2401,Z6040,Z2401,Z2401⟩,⟨Z3491,(R Z6843 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4766 u20 20) u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1754,(R Z5513 u93 93),Z1754,Z1754⟩,⟨Z2659,(R Z6228 u116 116),Z2659,Z2659⟩,⟨Z3690,Z6966,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z5626,Z1888,Z1888⟩,⟨(R u57 Z2947 57),Z6470,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3878,Z7160,Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R Z7168 u116 116),(R u1 Z6 1)⟩,⟨(R u26 Z873 26),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5639 u117 117),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u121 Z2952 121),(R Z6486 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4199 u93 93),(R Z7525 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5062 u20 20) u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R Z5775 u117 117),Z2186,Z2186⟩,⟨(R Z3233 u64 64),(R Z6668 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4576 u117 117),(R (R Z7746 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R Z1471 u30 30),(R (R Z5178 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 Z2408 48),Z6056,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3505,Z6856,Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R Z4773 u76 76) u102 102),Z652,Z652⟩,⟨(R Z1763 u102 102),(R Z5520 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2664 u116 116),Z6248,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,Z6978,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),Z7259,(R u65 Z25 65)⟩,⟨(R Z943 u27 27),(R Z4974 u93 93),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1950 u46 46),Z5666,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3018,(R Z6536 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z269,(R Z4391 u93 93),Z7582,Z269⟩,⟨(R Z1203 u20 20),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2246,Z5823,Z2246,Z2246⟩,⟨Z3326,Z6713,Z3326,Z3326⟩⟩,⟨⟨(R u26 Z456 26),(R Z4634 u117 117),(R (R Z7768 u28 28) u116 116),(R u26 Z456 26)⟩,⟨(R u91 Z1585 91),(R (R Z5231 u93 93) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6098,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3548,Z6874,Z3548,Z3548⟩⟩,⟨⟨(R Z704 u80 80),(R Z4832 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1816 u103 103) u107 107),(R (R Z5542 u93 93) u107 107),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2745,Z6350,Z2745,Z2745⟩,⟨Z3760,Z7022,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,Z7326,(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4998 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z5700,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6572,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4430,Z7637,(R u7 Z317 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2289 u107 107) u112 112),Z5964,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3384,(R Z6754 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z519 u27 27),(R Z4715 u117 117),Z7818,(R Z519 u27 27)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5254 u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2579,Z6150,Z2579,Z2579⟩,⟨Z3608,Z6895,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4854 u76 76) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1832,(R Z5576 u93 93),Z1832,Z1832⟩,⟨Z2842,Z6392,Z2842,Z2842⟩,⟨Z3805,Z7064,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4138 u20 20) u84 84),(R Z7386 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R (R Z5025 u107 107) u117 117),Z1113,Z1113⟩,⟨Z2145,(R (R Z5739 u102 102) u117 117),Z2145,Z2145⟩,⟨(R u126 Z3197 126),Z6620,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4510,(R (R Z7695 u28 28) u116 116),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u91 Z1384 91),(R (R Z5149 u20 20) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2332,Z6015,Z2332,Z2332⟩,⟨Z3445,Z6800,Z3445,Z3445⟩⟩,⟨⟨Z606,(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z7852 u116 116),Z606⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨Z2623,Z6202,Z2623,Z2623⟩,⟨Z3651,Z6925,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R Z4877 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1859,(R (R Z5604 u102 102) u117 117),Z1859,Z1859⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6436,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3861,(R Z7136 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3974 u76 76),Z7207,(R u1 Z13 1)⟩,⟨Z909,(R (R (R Z4917 u20 20) u84 84) u117 117),Z909,Z909⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5648 u117 117),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z6500,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z194,Z4224,(R Z7530 u28 28),Z194⟩,⟨(R u7 Z1149 7),(R (R Z5067 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R Z5785 u117 117),Z2196,Z2196⟩,⟨Z3257,Z6675,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z418 65),(R Z4590 u107 107),(R Z7751 u28 28),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2415,Z6068,Z2415,Z2415⟩,⟨Z3521,Z6860,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z663 16),(R Z4782 u76 76),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1773,(R Z5524 u93 93),Z1773,Z1773⟩,⟨Z2674,Z6260,Z2674,Z2674⟩,⟨Z3716,Z6986,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4020 u76 76),Z7273,(R u65 Z29 65)⟩,⟨Z1023,(R Z4980 u102 102),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5672 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),(R Z6548 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z294,(R (R Z4405 u93 93) u117 117),Z7612,Z294⟩,⟨Z1210,(R (R Z5115 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2250,Z5831,Z2250,Z2250⟩,⟨Z3351,Z6720,Z3351,Z3351⟩⟩,⟨⟨Z484,Z4644,Z7784,Z484⟩,⟨(R u91 Z1597 91),(R Z5236 u102 102),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2512 57),Z6108,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6879 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4838 u76 76) u102 102),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1820,(R (R Z5547 u93 93) u117 117),Z1820,Z1820⟩,⟨(R u62 Z2781 62),Z6360,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,(R Z7043 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R Z7358 u28 28),(R u65 Z62 65)⟩,⟨Z1079,(R Z5004 u102 102),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5707,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6584,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4446,(R Z7648 u28 28),(R u71 Z321 71)⟩,⟨(R u91 Z1368 91),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5984,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3390,Z6760,Z3390,Z3390⟩⟩,⟨⟨Z548,Z4732,Z7824,Z548⟩,⟨(R u1 Z1672 1),(R Z5260 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2585 u58 58),(R Z6162 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3613,(R Z6899 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u48 (R u16 Z765 16) 48),(R (R Z4859 u76 76) u107 107),(R u48 (R u16 Z765 16) 48),(R u48 (R u16 Z765 16) 48)⟩,⟨Z1836,(R (R Z5582 u93 93) u117 117),Z1836,Z1836⟩,⟨Z2851,Z6402,Z2851,Z2851⟩,⟨Z3823,Z7091,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4152 u20 20) u84 84),(R Z7502 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1123,(R Z5032 u117 117),Z1123,Z1123⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5746 u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6636,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4531 u102 102),Z7718,(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 Z1390 91),(R (R Z5155 u20 20) u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2344,(R Z6024 u116 116),Z2344,Z2344⟩,⟨Z3456,Z6812,Z3456,Z3456⟩⟩,⟨⟨Z620,(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),Z620,Z620⟩,⟨Z1729,Z5306,Z1729,Z1729⟩,⟨Z2634,Z6211,Z2634,Z2634⟩,⟨Z3663,(R Z6949 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4890 u76 76) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1868 u116 116),(R Z5613 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2940 57),Z6446,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3866,Z7148,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7224,(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4926 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1930,(R (R Z5654 u102 102) u107 107),Z1930,Z1930⟩,⟨(R u121 Z2960 121),Z6512,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4370 u93 93),Z7543,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5072 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,(R Z5794 u107 107),Z2206,Z2206⟩,⟨(R Z3261 u128 128),Z6690,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4607 u107 107) u117 117),(R Z7756 u28 28),(R u65 Z427 65)⟩,⟨Z1557,(R (R (R Z5189 u20 20) u84 84) u117 117),Z1557,Z1557⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6079,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3527,Z6865,Z3527,Z3527⟩⟩,⟨⟨Z686,(R (R (R Z4817 u76 76) u93 93) u107 107),Z686,Z686⟩,⟨Z1788,(R (R Z5532 u93 93) u102 102),Z1788,Z1788⟩,⟨Z2722,Z6270,Z2722,Z2722⟩,⟨Z3735,(R Z6997 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4034 u76 76) u117 117),Z7280,(R u65 Z33 65)⟩,⟨Z1041,(R Z4987 u117 117),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z5679 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6555 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4415 u93 93),Z7620,(R Z298 u102 102)⟩,⟨(R u120 Z1223 120),(R (R Z5119 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2255 48),(R Z5858 u117 117),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3357,Z6732,Z3357,Z3357⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4687,(R Z7801 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨(R u16 Z1614 16),(R Z5243 u117 117),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u121 Z2542 121),Z6124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,Z6887,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R Z4844 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1824,Z1824⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6368,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3783,Z7050,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4108 u117 117),Z7372,(R u65 Z66 65)⟩,⟨Z1086,(R Z5011 u102 102),Z1086,Z1086⟩,⟨(R u57 Z2099 57),(R Z5715 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6594 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4462,Z7661,(R u71 Z328 71)⟩,⟨(R u91 Z1373 91),(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2310,Z5996,Z2310,Z2310⟩,⟨Z3422,Z6772,Z3422,Z3422⟩⟩,⟨⟨Z555,(R Z4739 u76 76),(R Z7830 u116 116),Z555⟩,⟨(R u65 Z1692 65),(R Z5266 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2608 u116 116),Z6180,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3619,Z6906,Z3619,Z3619⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4864 u76 76) u117 117),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1845,Z5590,Z1845,Z1845⟩,⟨(R (R Z2877 u103 103) u117 117),Z6420,(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3833,Z7114,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4170 u20 20) u84 84),Z7508,Z141⟩,⟨Z1127,(R Z5047 u117 117),Z1127,Z1127⟩,⟨Z2167,(R Z5753 u107 107),Z2167,Z2167⟩,⟨(R u126 Z3209 126),(R Z6646 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4547 u102 102),(R Z7730 u116 116),(R u71 Z364 71)⟩,⟨(R u91 Z1427 91),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2384 126),Z6032,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,Z6833,Z3471,Z3471⟩⟩,⟨⟨Z629,(R (R (R Z4762 u20 20) u76 76) u84 84),Z629,Z629⟩,⟨Z1746,(R Z5509 u93 93),Z1746,Z1746⟩,⟨Z2656,Z6220,Z2656,Z2656⟩,⟨Z3675,Z6955,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4900 u76 76) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1876,(R Z5619 u107 107),Z1876,Z1876⟩,⟨(R u57 Z2944 57),Z6460,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3875,(R Z7156 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3998 u76 76),(R Z7251 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z4968 u93 93) u102 102),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1937,(R Z5661 u102 102),Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z6524,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4384 u93 93),(R Z7559 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2213,(R Z5809 u107 107),Z2213,Z2213⟩,⟨Z3320,(R Z6704 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z436,Z4627,(R Z7763 u28 28),Z436⟩,⟨Z1577,(R Z5225 u93 93),Z1577,Z1577⟩,⟨(R (R Z2453 u103 103) u107 107),Z6090,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3533,Z6870,Z3533,Z3533⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4825 u76 76) u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1794,(R (R Z5537 u93 93) u102 102),Z1794,Z1794⟩,⟨Z2738,Z6284,Z2738,Z2738⟩,⟨Z3754,Z7004,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4043 u76 76),Z7287,(R u1 Z37 1)⟩,⟨Z1049,(R Z4993 u107 107),Z1049,Z1049⟩,⟨(R u48 Z2032 48),Z5693,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6562 u28 28) u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4420 u93 93),(R Z7630 u116 116),(R u7 Z309 7)⟩,⟨Z1235,(R (R Z5125 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u48 Z2260 48),Z5868,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3375,Z6743,Z3375,Z3375⟩⟩,⟨⟨Z497,Z4702,Z7809,Z497⟩,⟨(R Z1654 u128 128),Z5248,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2560,Z6136,Z2560,Z2560⟩,⟨Z3594,(R Z6891 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4849 u76 76) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,(R (R Z5562 u93 93) u117 117),Z1828,Z1828⟩,⟨Z2836,Z6376,Z2836,Z2836⟩,⟨Z3799,(R Z7058 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4123 u20 20) u84 84),(R Z7381 u116 116),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),Z5020,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5726 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6608,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4476,Z7675,(R u7 Z335 7)⟩,⟨(R u91 Z1377 91),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2319 u46 46),Z6006,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3428,Z6794,Z3428,Z3428⟩⟩,⟨⟨(R u16 Z564 16),(R Z4746 u76 76),Z7841,(R u16 Z564 16)⟩,⟨(R u65 Z1700 65),(R Z5283 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z6192,Z2613,Z2613⟩,⟨Z3644,Z6919,Z3644,Z3644⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4870 u76 76) u107 107),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1851,(R Z5598 u102 102),Z1851,Z1851⟩,⟨(R u120 Z2920 120),Z6427,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3854,(R Z7131 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4184 u20 20) u84 84),Z7515,(R Z166 u20 20)⟩,⟨(R u7 Z1135 7),Z5056,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,(R Z5759 u107 107),Z2177,Z2177⟩,⟨Z3229,Z6656,Z3229,Z3229⟩⟩,⟨⟨(R Z386 u80 80),(R Z4554 u107 107),(R (R Z7739 u28 28) u116 116),(R Z386 u80 80)⟩,⟨Z1461,(R (R Z5167 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u48 Z2402 48),Z6046,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3498,(R Z6844 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R (R Z4767 u20 20) u76 76) u84 84),Z647,Z647⟩,⟨Z1758,(R Z5515 u93 93),Z1758,Z1758⟩,⟨(R Z2660 u116 116),Z6232,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z6972 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4908 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5628 u117 117),Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u58 58),Z6472,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3879,Z7162,Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39890 ok39890)
