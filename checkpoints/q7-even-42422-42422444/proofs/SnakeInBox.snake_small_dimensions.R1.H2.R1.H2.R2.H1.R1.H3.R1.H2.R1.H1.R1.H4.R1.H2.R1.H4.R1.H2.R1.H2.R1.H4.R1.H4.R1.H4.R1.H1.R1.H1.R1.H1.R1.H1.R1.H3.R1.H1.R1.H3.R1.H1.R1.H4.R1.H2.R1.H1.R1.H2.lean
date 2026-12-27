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
private def s36751 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348770959367) (lf 7969759133148945661972) (lf 90117)) (node (lf 125905692565667) (lf 1117019159478976536) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081294923) (lf 9150620998433449492552) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056403) (lf 1103490773510832196) (lf 2056403) (lf 2056403))) (node (node (lf 900799099506311300) (lf 1144008871808172043) (lf 7969741127546529169444) (lf 900799099506311300)) (node (lf 7449485359) (lf 1144000075715526684) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 139646433312858) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555360443547838) (lf 7231799291609604079624) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 5570256915) (lf 139646433067019) (lf 8191327237512327004198) (lf 5570256915)) (node (lf 32439015923739) (lf 9372062976718496792620) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376071249) (lf 1130507970007253012) (lf 6376071249) (lf 6376071249)) (node (lf 3440941) (lf 7305766411889671651336) (lf 3440941) (lf 3440941))) (node (node (lf 86322065875085) (lf 1026915279751708696) (lf 972885278631592004) (lf 86322065875085)) (node (lf 125908377182403) (lf 105558888251456) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258185) (lf 1103512761596231716) (lf 7047258185) (lf 7047258185)) (node (lf 3440987) (lf 7453232280287582666764) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597573) (lf 9328754712) (lf 8191291198819703324692) (lf 1597573)) (node (lf 7046750245) (lf 85767678803996) (lf 7046750245) (lf 7046750245)) (node (lf 44535388921869) (lf 139646433181772) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114800375) (lf 138002266128458) (lf 17114800375) (lf 17114800375))) (node (node (lf 80999653353768227677749252) (lf 125353654517818) (lf 8191147092427720228900) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1035922479140782124) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 1130496974085505032) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 6272631650169745866760) (lf 3260681) (lf 3260681))) (node (node (lf 83418980732527781374738436) (lf 126452897726554) (lf 972870984980430890) (lf 83418980732527781374738436)) (node (lf 96114251527134608856825886) (lf 1035937872303685690) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1035953273856082082) (lf 134702523662358) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506491) (lf 909801898499457032) (lf 3506491) (lf 3506491))) (node (node (lf 516127) (lf 105558217064472) (lf 972891875701358672) (lf 516127)) (node (lf 98531217785703672605851654) (lf 1035933474257289280) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 1103500667102363686) (lf 7315693645) (lf 7315693645)) (node (lf 3457381) (lf 999900281742016524) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409392645) (lf 136348770959384) (lf 792716004769005590) (lf 1409392645)) (node (lf 90068884532267570048622602) (lf 900805692481929244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 1026937269984641108) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 5682227753418909384712) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302667) (lf 954868679756480519) (lf 8781587017975575740452) (lf 1302667)) (node (lf 483379) (lf 900814489514475564) (lf 483379) (lf 483379)) (node (lf 8120901657) (lf 1103463281961631756) (lf 8120901657) (lf 8120901657)) (node (lf 3227925) (lf 7231871349203642138632) (lf 3227925) (lf 3227925))) (node (node (lf 10671546515) (lf 1144039658134208523) (lf 999903583229689918) (lf 10671546515)) (node (lf 869299194305118384) (lf 116555346772026) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9003074083391570215076) (lf 1130500273828397082) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 7231790286609372577804) (lf 3162439) (lf 3162439))) (node (node (lf 4362313753) (lf 1117002666804314136) (lf 4362313753) (lf 4362313753)) (node (lf 57729796874311) (lf 1116998268758081600) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718383) (lf 134701583761450) (lf 17114718383) (lf 17114718383)) (node (lf 3359091) (lf 999876090070286348) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1105927) (lf 1116978477548142603) (lf 828755800259641370) (lf 1105927)) (node (lf 95119232770189) (lf 954848888949997596) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 1035953265466703958) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 6493920521460625080328) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 1144019867529101376) (lf 882806693175001126) (lf 5436219409)) (node (lf 12819259559) (lf 9150539918246993887276) (lf 12819259559) (lf 12819259559)) (node (lf 14832803997) (lf 1130514566540247052) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 7010555456314998652936) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 85767007469592) (lf 999917876880851032) (lf 50031738707987)) (node (lf 14161600707) (lf 1144039658134208570) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1103478676735262756) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 7231817308207136849932) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 6040502296) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 109957203279944) (lf 114912455614661) (lf 114912455614661)) (node (lf 1007699) (lf 138002669437008) (lf 1007699) (lf 1007699)) (node (lf 3375485) (lf 7010456383720266088468) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155655) (lf 94567060045848) (lf 855785094202769428) (lf 155655)) (node (lf 1026915284114751620) (lf 1144050653250650136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 116554004594764) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 134703328591940) (lf 1728691) (lf 1728691))) (node (node (lf 109960827576452) (lf 109960491499578) (lf 7305676355290286866468) (lf 109960827576452)) (node (lf 4228243495) (lf 1035913683316555804) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 1144039658134257764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 7969669054559328321544) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1026937269984591883) (lf 7010555475006696325162) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 105558888153146) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 193520355442768) (lf 1103496267847827476) (lf 193520355442768) (lf 193520355442768)) (node (lf 3244337) (lf 7674728314962298044424) (lf 3244337) (lf 3244337))) (node (node (lf 121506572230797) (lf 1144008871808172056) (lf 7969930297422576746566) (lf 121506572230797)) (node (lf 125908377182341) (lf 105560230428736) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076801099) (lf 1130500274633703462) (lf 61030076801099) (lf 61030076801099)) (node (lf 3244383) (lf 7010528436916257636364) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1204363) (lf 9328836632) (lf 999880488116797460) (lf 1204363)) (node (lf 3288637449) (lf 85769020981276) (lf 3288637449) (lf 3288637449)) (node (lf 59928820162629) (lf 1144039658134208588) (lf 59928820162629) (lf 59928820162629)) (node (lf 2089207) (lf 138002668781648) (lf 2089207) (lf 2089207))) (node (node (lf 6346382602072256233604) (lf 7114014727) (lf 7674701308757696561188) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 864785691555921964) (lf 3288702993) (lf 3288702993)) (node (lf 5973401673) (lf 1130507969201946632) (lf 5973401673) (lf 5973401673)) (node (lf 3244301) (lf 7231862342004387381256) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 7114276875) (lf 855780693203468336) (lf 954848892909928580)) (node (lf 12953575583) (lf 116553870311482) (lf 12953575583) (lf 12953575583)) (node (lf 57731139018789) (lf 1130512368188047382) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309887) (lf 8191327221019652587528) (lf 3309887) (lf 3309887))) (node (node (lf 6375596059) (lf 1026926274868150296) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 1026926274868363328) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941677) (lf 137999850209318) (lf 1941677) (lf 1941677)) (node (lf 3424615) (lf 7453367388276404027404) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630683653) (lf 864776894657298443) (lf 7453367393773962166294) (lf 4630683653)) (node (lf 94569476931722) (lf 8486403079600620503068) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436448841) (lf 1026937270387376212) (lf 5436448841) (lf 5436448841)) (node (lf 1007723) (lf 6493884492663606050824) (lf 1007723) (lf 1007723))) (node (node (lf 1433759) (lf 105558888153099) (lf 6494019617145101828134) (lf 1433759)) (node (lf 1466515) (lf 9150485875051465343020) (lf 1466515) (lf 1466515)) (node (lf 14564360392) (lf 1103472078054785036) (lf 14564360392) (lf 14564360392)) (node (lf 3211543) (lf 7969741112153366380552) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 1117019160754192486) (lf 107764488405060) (lf 48929945346069)) (node (lf 106115490054320) (lf 125351037157434) (lf 106115490054320) (lf 106115490054320)) (node (lf 61029942616135) (lf 1130511268944838682) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293511) (lf 7969660049559096819724) (lf 3293511) (lf 3293511))) (node (node (lf 204817) (lf 125351037075480) (lf 204817) (lf 204817)) (node (lf 57729259986953) (lf 109956934762568) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040730801) (lf 1130507971886301232) (lf 16040730801) (lf 16040730801)) (node (lf 3506547) (lf 6272568606372032331796) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 94567328596012) (lf 999900282681540634) (lf 581639)) (node (lf 130304007577765) (lf 9150539909450900865052) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522516036) (lf 1117019159478976598) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2089087) (lf 7453151213295266594824) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 109960491647048) (lf 972878685722574886) (lf 11879456905)) (node (lf 16577454231) (lf 1144008871808516140) (lf 16577454231) (lf 16577454231)) (node (lf 6376087631) (lf 134699570495500) (lf 6376087631) (lf 6376087631)) (node (lf 3260711) (lf 7969786148149640167432) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 1026906483658555416) (lf 130854232637544) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 136347495776314) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 1103486373316771876) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 7969687071156861091852) (lf 3375445) (lf 3375445))) (node (node (lf 12013854883) (lf 136347495612440) (lf 12013854883) (lf 12013854883)) (node (lf 114912455614601) (lf 1117002666804428872) (lf 114912455614601) (lf 114912455614601)) (node (lf 679987) (lf 134705074077790) (lf 679987) (lf 679987)) (node (lf 3473789) (lf 7674539170375017906196) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286739) (lf 3892510731) (lf 1071957876316946452) (lf 286739)) (node (lf 1368103) (lf 7822194192156302082076) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1144030862041055308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 1130525565549002822) (lf 2007253) (lf 2007253))) (node (node (lf 352267) (lf 116557561364538) (lf 8191120070829955956772) (lf 352267)) (node (lf 11879702695) (lf 1144000075715657756) (lf 11879702695) (lf 11879702695)) (node (lf 48934106488855) (lf 1144050653250650218) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 6051225685288554807304) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 9060434006) (lf 792726999885283370) (lf 12013756563)) (node (lf 105565801250972) (lf 105560230330426) (lf 105565801250972) (lf 105565801250972)) (node (lf 6778806307) (lf 134700107366420) (lf 6778806307) (lf 6778806307)) (node (lf 3424565) (lf 7453376393276635529224) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 5771837464) (lf 972886378143219782) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 954868680159297600) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 109412288176133265261609002) (lf 1130507971215212582) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408225) (lf 8191120057635816423436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 126452897726488) (lf 7674584207470803320854) (lf 1597587)) (node (lf 1333091880531165192) (lf 864776895462899740) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 12249124497688531337228) (lf 136347495776332) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1693419988264484952) (lf 1130534362850115672) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 774704907278172292) (lf 136347495383051) (lf 8191237164420267802660) (lf 774704907278172292)) (node (lf 11879702701) (lf 8412580083304722071596) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 1130514566271811592) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162383) (lf 7969732104954111623176) (lf 3162383) (lf 3162383))) (node (node (lf 116558702747780) (lf 139647037456474) (lf 7674737344151785357360) (lf 116558702747780)) (node (lf 17114325167) (lf 126450682921018) (lf 17114325167) (lf 17114325167)) (node (lf 13134550210374361710628) (lf 1130525562327777302) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3440961) (lf 5534689831825006821388) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 1144019866924613656) (lf 10671579287) (lf 10671579287)) (node (lf 126457260597382) (lf 1144019866924826688) (lf 126457260597382) (lf 126457260597382)) (node (lf 61030076833871) (lf 138001058709546) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441003) (lf 7674737324360576057356) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 954848892238331932) (lf 936831192845123606) (lf 13221568645)) (node (lf 26941055131661) (lf 954848888547278876) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027391120) (lf 1117009263874359380) (lf 14027391120) (lf 14027391120)) (node (lf 1007725) (lf 7453115184498247565320) (lf 1007725) (lf 1007725))) (node (node (lf 139277) (lf 1026926277217255488) (lf 7010555472807673069606) (lf 139277)) (node (lf 20669825044) (lf 94564040409132) (lf 20669825044) (lf 20669825044)) (node (lf 136354006204616) (lf 1130496974353940492) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326231) (lf 6494019600652427411464) (lf 3326231) (lf 3326231))) (node (node (lf 1677893641) (lf 136348502524010) (lf 108864000032838) (lf 1677893641)) (node (lf 5033746499) (lf 125351037190202) (lf 5033746499) (lf 5033746499)) (node (lf 56631493189671) (lf 1130525562596212762) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 6272568601973985820684) (lf 3162443) (lf 3162443))) (node (node (lf 1335331) (lf 139646433067032) (lf 1335331) (lf 1335331)) (node (lf 57730333745221) (lf 1117002666804346952) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857723101360) (lf 1103503966308384816) (lf 130857723101360) (lf 130857723101360)) (node (lf 3408249) (lf 7674521155976508391444) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 94567328743468) (lf 891797395594592282) (lf 1630343)) (node (lf 8707655931444491223180) (lf 1035913683047989276) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237843) (lf 1035953265466703962) (lf 121510599237843) (lf 121510599237843)) (node (lf 69826438225983) (lf 666607518621007880) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 6040420363) (lf 855775195645329446) (lf 1204243)) (node (lf 1107986675349635222) (lf 1116987273641672748) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 1130488178797658132) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 891813890416492552) (lf 3162411) (lf 3162411))) (node (node (lf 85772310036618) (lf 1144000075715018776) (lf 7674737355146901635140) (lf 85772310036618)) (node (lf 55531042054213) (lf 900825484362317888) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1130512369127571492) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490133) (lf 6493992581253686394892) (lf 3490133) (lf 3490133))) (node (node (lf 8338730055520019054755) (lf 7114276888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 109958277054536) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 138004682702958) (lf 2007267) (lf 2007267)) (node (lf 3383707) (lf 738671709728833556) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 105562444922904) (lf 8191246162823429537812) (lf 1106053)) (node (lf 15503581351) (lf 774704904928591900) (lf 15503581351) (lf 15503581351)) (node (lf 13624688778) (lf 125351037190220) (lf 13624688778) (lf 13624688778)) (node (lf 8121147479) (lf 1130517869235929162) (lf 8121147479) (lf 8121147479))) (node (node (lf 1400971) (lf 9060433978) (lf 7305703376888051138596) (lf 1400971)) (node (lf 12819226795) (lf 94563100737580) (lf 12819226795) (lf 12819226795)) (node (lf 52232641372183) (lf 1130488177992351752) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 7305604282303086018568) (lf 3383707) (lf 3383707))) (node (node (lf 1946361877) (lf 136348770959446) (lf 891806191687614506) (lf 1946361877)) (node (lf 69823350956091) (lf 954873077803057210) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 891787499989942280) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651824268) (lf 7114014744) (lf 936859780147445834) (lf 990895282651824268)) (node (lf 56630687899719) (lf 9150539929242110165056) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613)) (node (lf 3228003) (lf 7453277316283856453644) (lf 3228003) (lf 3228003)))) (node (node (node (lf 872488965) (lf 7113736203) (lf 828753600967917590) (lf 872488965)) (node (lf 58827831877675) (lf 8486367050803601473564) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 1026937269984608340) (lf 7449747535) (lf 7449747535)) (node (lf 136905775325369) (lf 134706147213416) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187979) (lf 139647305891898) (lf 7674755351953225105444) (lf 1187979)) (node (lf 11879686289) (lf 9371810775139363586092) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865737) (lf 1130525561388253192) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293455) (lf 6272640657369000624136) (lf 3293455) (lf 3293455))) (node (node (lf 10256524826167014998022) (lf 1035953267949748324) (lf 999895881279586352) (lf 10256524826167014998022)) (node (lf 4362592305) (lf 116554004594746) (lf 4362592305) (lf 4362592305)) (node (lf 130307497435301) (lf 1103472078994309146) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 6272559594774731063308) (lf 3195205) (lf 3195205))) (node (node (lf 14966579351) (lf 109957203165208) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 9371972915721065496640) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538449985582) (lf 1130514568553513002) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3285391) (lf 909804097522712588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1026906486276390940) (lf 6493992588950267789338) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 1035913683047907356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5704933395) (lf 126450683035734) (lf 5704933395) (lf 5704933395)) (node (lf 2056381) (lf 5682263782215928414216) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 105560230330379) (lf 7969786164642314584102) (lf 3288473609)) (node (lf 12819308695) (lf 1116987273641558060) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002698) (lf 1130507969470382092) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277083) (lf 7453250292487068925960) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 1144050653250650123) (lf 999910180299456586) (lf 1269787)) (node (lf 13624713411) (lf 139646433181754) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 1103473179177041956) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 6125012663782550487052) (lf 3293515) (lf 3293515))) (node (node (lf 6644097059) (lf 1035944469373550616) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 8412670170690432434248) (lf 48933703852041) (lf 48933703852041)) (node (lf 974947) (lf 138001998348358) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 6051225691885624573972) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4899151881) (lf 94565113888779) (lf 6494001601647080685604) (lf 4899151881)) (node (lf 1433647) (lf 1026906483659063324) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 126450951569498) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544365527102) (lf 6272568599774962565128) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570207763) (lf 7114162187) (lf 891803992664358950) (lf 5570207763)) (node (lf 16644571321) (lf 9371972904725949218860) (lf 16644571321) (lf 16644571321)) (node (lf 1826974) (lf 1130496974890811412) (lf 1826974) (lf 1826974)) (node (lf 3309867) (lf 999900281473581064) (lf 3309867) (lf 3309867))) (node (node (lf 1946378253) (lf 94563100622872) (lf 909834883848290372) (lf 1946378253)) (node (lf 97926681079912863791333380) (lf 900825485704495168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032807) (lf 1103500666968145956) (lf 8121032807) (lf 8121032807)) (node (lf 3424599) (lf 8191093036038052151308) (lf 3424599) (lf 3424599))) (node (node (lf 6778363941) (lf 125351439925272) (lf 6778363941) (lf 6778363941)) (node (lf 972888033719779464) (lf 1026930673317609544) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 7010510426915794632724) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 85770966892568) (lf 7674638249566820237332) (lf 155653)) (node (lf 125905692565637) (lf 1144040757645852696) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 9371981927318366765128) (lf 58829174317131) (lf 58829174317131)) (node (lf 2056371) (lf 1103496271069052996) (lf 2056371) (lf 2056371))) (node (node (lf 900799099506311300) (lf 105562176487482) (lf 8191102056431446442020) (lf 900799099506311300)) (node (lf 3154468903) (lf 1026906484061798428) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 1144050653250650202) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555359906676926) (lf 7305586267904576503816) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10134659219) (lf 116557292945492) (lf 972868785957175334) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 900825483422728250) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 778329) (lf 1103489670777962516) (lf 778329) (lf 778329)) (node (lf 3457325) (lf 855758702970912776) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 1035922479140667416) (lf 999906876395864132) (lf 103914386186389)) (node (lf 125908377215173) (lf 105559156686912) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032777) (lf 1130534359360454692) (lf 8121032777) (lf 8121032777)) (node (lf 3473755) (lf 747674510937079820) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 116557292929048) (lf 936830093333495828) (lf 1204359)) (node (lf 3288653833) (lf 85767947239452) (lf 3288653833) (lf 3288653833)) (node (lf 59928551710789) (lf 1035953265466703948) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130791) (lf 1130534361910591562) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 126452897726522) (lf 792723701350400036) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 94565114003500) (lf 1450033) (lf 1450033)) (node (lf 5973401685) (lf 1130500272620437512) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 126453166162010) (lf 999892582744703018) (lf 117108525670547)) (node (lf 11732696719620923834398) (lf 109958276907066) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1876069) (lf 138001058545686) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7969930263337716285448) (lf 3522875) (lf 3522875))) (node (node (lf 778271) (lf 954868679756480536) (lf 999913473465630800) (lf 778271)) (node (lf 98531217821732469624815622) (lf 105560230510656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 1130522264866586662) (lf 7315693613) (lf 7315693613)) (node (lf 3506533) (lf 101164465848332) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483134469) (lf 139647037456408) (lf 972878684648833046) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 900805693153017884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 116555346821204) (lf 7449731143) (lf 7449731143)) (node (lf 136905573990584) (lf 6051162634893771505672) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1433739) (lf 954868683179196480) (lf 972867686445547556) (lf 1433739)) (node (lf 417827) (lf 8412616112101741101100) (lf 417827) (lf 417827)) (node (lf 66526426767385) (lf 1130484879725854732) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277077) (lf 7305658325498614562824) (lf 3277077) (lf 3277077))) (node (node (lf 86871553228934) (lf 1144039659006836836) (lf 104465953521726) (lf 86871553228934)) (node (lf 106115624304824) (lf 1117009263874179130) (lf 106115624304824) (lf 106115624304824)) (node (lf 1099008066820014244) (lf 134702523695130) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211591) (lf 7305577262904345001996) (lf 3211591) (lf 3211591))) (node (node (lf 237593) (lf 1144024264971190296) (lf 237593) (lf 237593)) (node (lf 44535120453641) (lf 1144019866924957760) (lf 44535120453641) (lf 44535120453641)) (node (lf 139654017630382) (lf 138000118644778) (lf 139654017630382) (lf 139654017630382)) (node (lf 3391859) (lf 5682272796012252938260) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 1116978478823964700) (lf 7453250302382673575962) (lf 73735)) (node (lf 130303739125901) (lf 8412670146501176623132) (lf 130303739125901) (lf 130303739125901)) (node (lf 116562394103954) (lf 1117018059967332438) (lf 116562394103954) (lf 116562394103954)) (node (lf 1941693) (lf 828743704423596040) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 954873077803057159) (lf 891813892429758502) (lf 9731940489)) (node (lf 12819259543) (lf 94564040491052) (lf 12819259543) (lf 12819259543)) (node (lf 14832795804) (lf 1103496267310956556) (lf 14832795804) (lf 14832795804)) (node (lf 3277089) (lf 7305703361494888349704) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 954848888546885656) (lf 118759604682840) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 126450951569466) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1130500274499485732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 7305604284502109274124) (lf 3211601) (lf 3211601))) (node (node (lf 12013838499) (lf 125351037157400) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 1026930672914841672) (lf 119310502125765) (lf 119310502125765)) (node (lf 1007667) (lf 134704671424600) (lf 1007667) (lf 1007667)) (node (lf 3391869) (lf 7231817312605183361044) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 972878684514615316) (lf 155659)) (node (lf 125355399856260) (lf 7084324429206577840156) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979607107) (lf 1026937269984591948) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 1130514570432561222) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1138699) (lf 5100748811) (lf 7453250307880231714852) (lf 1138699)) (node (lf 7449468967) (lf 9150620974244193681436) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 9372063007504822370404) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3219847) (lf 8191029983444245594120) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 1117009263874179083) (lf 7305703380186586021930) (lf 10403111059)) (node (lf 12953559213) (lf 105559156588602) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 1103500665894404116) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 7969876220142187741192) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 109955995090968) (lf 8191291226307494019142) (lf 103914386137229)) (node (lf 1026937276696404162) (lf 1116998268757835840) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076604459) (lf 134702523793446) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 7305676342096147333132) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335435) (lf 9060433944) (lf 6125057705276382412822) (lf 1335435)) (node (lf 7046832165) (lf 1116978477548388380) (lf 7046832165) (lf 7046832165)) (node (lf 44535388872717) (lf 126450951569484) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023655) (lf 1130534362313244752) (lf 2023655) (lf 2023655))) (node (node (lf 702640716170477700) (lf 7114014731) (lf 855774096133701668) (lf 702640716170477700)) (node (lf 4362477585) (lf 7822284272944942678060) (lf 4362477585) (lf 4362477585)) (node (lf 8120901719) (lf 1103489669972656136) (lf 8120901719) (lf 8120901719)) (node (lf 3260685) (lf 7305649318299359805448) (lf 3260685) (lf 3260685))) (node (node (lf 116558702747794) (lf 9329000538) (lf 7305793455477668479024) (lf 116558702747794)) (node (lf 17114341567) (lf 5771984954) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 1130514567211335702) (lf 59930162274341) (lf 59930162274341)) (node (lf 3350935) (lf 972852293282758664) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 1035933474257109016) (lf 4228112407) (lf 4228112407)) (node (lf 109964519030918) (lf 1035933474257322048) (lf 109964519030918) (lf 109964519030918)) (node (lf 15906676909) (lf 1103512761730449446) (lf 15906676909) (lf 15906676909)) (node (lf 3457383) (lf 7674728317161321299980) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9463472261) (lf 864776899690758172) (lf 7674728322658879438870) (lf 9463472261)) (node (lf 95668988559498) (lf 900805694495195164) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436416017) (lf 9150611997831264501844) (lf 5436416017) (lf 5436416017)) (node (lf 1007707) (lf 7010393326728413020168) (lf 1007707) (lf 1007707))) (node (node (lf 783713206245867654) (lf 105562445103168) (lf 828755801064947750) (lf 783713206245867654)) (node (lf 20669939748) (lf 9371846803936382615596) (lf 20669939748) (lf 20669939748)) (node (lf 16644776148) (lf 1130493675819008012) (lf 16644776148) (lf 16644776148)) (node (lf 3227927) (lf 8191102041038283653128) (lf 3227927) (lf 3227927))) (node (node (lf 1677910025) (lf 1144040758250029158) (lf 936857586492899398) (lf 1677910025)) (node (lf 1597507) (lf 126450683002938) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 1130512368456482842) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342663) (lf 8191020978444014092300) (lf 3342663) (lf 3342663))) (node (node (lf 532505) (lf 126450682920984) (lf 532505) (lf 532505)) (node (lf 48933703852101) (lf 1026930672914759752) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906513073) (lf 1130512369932877872) (lf 15906513073) (lf 15906513073)) (node (lf 3539315) (lf 6493929535256949604372) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 101165405372442) (lf 1122439)) (node (lf 130304007577741) (lf 9371900838335818137628) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522515988) (lf 1144040757645852758) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826975227999) (lf 7674512142180183867400) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14026940553) (lf 1117002668079775816) (lf 999900283486847014) (lf 14026940553)) (node (lf 855785096216887446) (lf 1026915279752085548) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8523604059) (lf 137998105378828) (lf 8523604059) (lf 8523604059)) (node (lf 3309863) (lf 8191147077034557440008) (lf 3309863) (lf 3309863))) (node (node (lf 87421711769747) (lf 1035913683047514136) (lf 7305793463174249873470) (lf 87421711769747)) (node (lf 55531042021443) (lf 139646433312826) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108012517094375590) (lf 1130507971080994852) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 8191048000041778364428) (lf 3391829) (lf 3391829))) (node (node (lf 15235080355) (lf 139646433148952) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 1144024264971305032) (lf 119310502125705) (lf 119310502125705)) (node (lf 13651140118577370775602) (lf 138003608961118) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3506557) (lf 7969687075554907602964) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 9328607256) (lf 7453367392674450538516) (lf 548883)) (node (lf 6912532515) (lf 774704903854850076) (lf 6912532515) (lf 6912532515)) (node (lf 99740291233317385788735498) (lf 7114244172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 134703462809670) (lf 2023543) (lf 2023543))) (node (node (lf 614411) (lf 9060401210) (lf 765702103586127908) (lf 614411)) (node (lf 12819243183) (lf 9372062967922403770396) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 1130480481410842632) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 6125012661583527231496) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 9328869462) (lf 972878685991010346) (lf 14161240211)) (node (lf 1564735) (lf 1116998268757737530) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 137998642249748) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 7674737322161552801800) (lf 3473717) (lf 3473717))) (node (node (lf 990895282651873428) (lf 6040272920) (lf 999907975907491910) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 8412670166292385923136) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261412394) (lf 1103489671985922086) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3440993) (lf 765688909446594572) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 126453166161944) (lf 8191093041535610290198) (lf 1597603)) (node (lf 1333122667527847944) (lf 864776896133988380) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436465227) (lf 139646433312844) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161192) (lf 134705073422430) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 385041) (lf 136348770959418) (lf 882795693897973796) (lf 385041)) (node (lf 12953460911) (lf 8486367059599694495788) (lf 12953460911) (lf 12953460911)) (node (lf 5973385289) (lf 1130517864806744072) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 8191093033839028895752) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 139646433181707) (lf 891809490222497840) (lf 1237015)) (node (lf 17114325151) (lf 7114162234) (lf 17114325151) (lf 17114325151)) (node (lf 13134568224772871192612) (lf 134700241584150) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522881) (lf 5682263784414951669772) (lf 3522881) (lf 3522881))) (node (node (lf 12819095707) (lf 109956263641112) (lf 12819095707) (lf 12819095707)) (node (lf 126457193447558) (lf 8486529200181396406336) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438324303) (lf 1130507971483648042) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457387) (lf 891789699013197836) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 85770967367708) (lf 8191327228716233981974) (lf 10000375941)) (node (lf 24741897609229) (lf 85767678951452) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1144030862041235540) (lf 1728595) (lf 1728595)) (node (lf 25502367852) (lf 7674476113383164837896) (lf 25502367852) (lf 25502367852))) (node (node (lf 3288473613) (lf 1026926277485690944) (lf 7305703377987562766374) (lf 3288473613)) (node (lf 12819308723) (lf 1026915279751970860) (lf 12819308723) (lf 12819308723)) (node (lf 52232909905995) (lf 1130500272888872972) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 828755799051681800) (lf 3162395) (lf 3162395))) (node (node (lf 5972893717) (lf 136348770959466) (lf 1071965575314260038) (lf 5972893717)) (node (lf 5570650179) (lf 126450683035706) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 134700510019610) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7231799293808627335180) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 116554004594712) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1144024264971223112) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973613744) (lf 1130525564072607792) (lf 15973613744) (lf 15973613744)) (node (lf 3424633) (lf 7969669061156398088212) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 94564040146955) (lf 936833391868379162) (lf 1122313)) (node (lf 8707709976289488486540) (lf 85769021210652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530437) (lf 125351439925338) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902529118) (lf 5682272789415183171592) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 9328869452) (lf 7453376409769309945894) (lf 1543675923)) (node (lf 1107989974287171734) (lf 8486529189186280128556) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364418639) (lf 1103472078591655956) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195179) (lf 909828288926007304) (lf 3195179) (lf 3195179))) (node (node (lf 86871821664394) (lf 94561892663320) (lf 7969885260326791331908) (lf 86871821664394)) (node (lf 55531042086981) (lf 900825484630753344) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1103492970386636836) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539285) (lf 7305649320498383061004) (lf 3539285) (lf 3539285))) (node (node (lf 1351717) (lf 136347495645208) (lf 1351717) (lf 1351717)) (node (lf 119311039013001) (lf 1117002666804461640) (lf 119311039013001) (lf 119311039013001)) (node (lf 2007251) (lf 1130511271360757822) (lf 2007251) (lf 2007251)) (node (lf 3408255) (lf 6272640663966070390804) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 109960223064088) (lf 891794097059708948) (lf 1138821)) (node (lf 1035923583015338118) (lf 9150359765465805717532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13624688778) (lf 126450683035724) (lf 13624688778) (lf 13624688778)) (node (lf 8523800679) (lf 1130522267282505802) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 6040272907) (lf 7453277329477995986980) (lf 1663115)) (node (lf 16040452267) (lf 954857684640153644) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 1103472077786349576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178761) (lf 7674539163777948139528) (lf 3178761) (lf 3178761))) (node (node (lf 46731190542357) (lf 139647037456470) (lf 7674755355251759988778) (lf 46731190542357)) (node (lf 69823216705583) (lf 109956934729786) (lf 69823216705583) (lf 69823216705583)) (node (lf 15369789603) (lf 1130494776001740822) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 8781541966586139164680) (lf 3391803) (lf 3391803))) (node (node (lf 1302559) (lf 136347495383064) (lf 972888577166475338) (lf 1302559)) (node (lf 56630687883331) (lf 9371900858127027437632) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315742821) (lf 1103492970520854566) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 7969786150348663422988) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409359877) (lf 9329000472) (lf 8191102048734865047574) (lf 1409359877)) (node (lf 58827831894059) (lf 864776897476165660) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1035944469373567060) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437720) (lf 138004682096744) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1187975) (lf 900825487650652224) (lf 8191264186018032074788) (lf 1187975)) (node (lf 12953460881) (lf 900814488574951468) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865689) (lf 134699302060040) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 6494001586253917896712) (lf 3326223) (lf 3326223))) (node (node (lf 84023517438318590189256710) (lf 125351439925259) (lf 1071953475720249392) (lf 84023517438318590189256710)) (node (lf 175926223028272) (lf 116554273030202) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260036) (lf 1130493676758532122) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227973) (lf 6493920523659648335884) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 1026930672914726936) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 1035933474525855808) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538181550126) (lf 1130517867088445482) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3309935) (lf 8781559983183671934988) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 1035913685262712860) (lf 6272640667264605274138) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 85769021128732) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 7114276950) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 6051198663690790535176) (lf 2007277) (lf 2007277))) (node (node (lf 5435957257) (lf 1116998269764829248) (lf 8191147093527231856678) (lf 5435957257)) (node (lf 12416508055) (lf 1144008871808434220) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844703002650) (lf 1103489670241091596) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293467) (lf 8191120055436793167880) (lf 3293467) (lf 3293467))) (node (node (lf 32437539397651) (lf 1144050654123114616) (lf 111063023288394) (lf 32437539397651)) (node (lf 14161584323) (lf 1035953265466703930) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 1130494776941264932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 6272586616372495335436) (lf 3391821) (lf 3391821))) (node (node (lf 3422904355) (lf 116555346771992) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874249) (lf 8486457146985404858440) (lf 57729796874249) (lf 57729796874249)) (node (lf 974931) (lf 134703731900490) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 6125012668180596998164) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760533807327459983364) (lf 94567328989228) (lf 828753601907441700) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 1035913683048022044) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 1117019159478976602) (lf 121510599237829) (lf 121510599237829)) (node (lf 140203773386943) (lf 6493929528659879837704) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812127763) (lf 9329000524) (lf 909818391173873702) (lf 1812127763)) (node (lf 34638576115755) (lf 9150620983040286703660) (lf 34638576115755) (lf 34638576115755)) (node (lf 17047478430) (lf 1130500273425743892) (lf 17047478430) (lf 17047478430)) (node (lf 3326251) (lf 101164197412872) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 954857684640038936) (lf 7969930296323065118788) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 9150485886046581620800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274569) (lf 1130525563267301412) (lf 7047274569) (lf 7047274569)) (node (lf 3490135) (lf 738667311682322444) (lf 3490135) (lf 3490135))) (node (node (lf 827429) (lf 1117018059967332376) (lf 827429) (lf 827429)) (node (lf 972891882211819656) (lf 9150611991234194735176) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023635) (lf 1130525565012131902) (lf 2023635) (lf 2023635)) (node (lf 3539327) (lf 7305658332095684329492) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 85763786211339) (lf 7969786154746709934100) (lf 286725)) (node (lf 94569074278532) (lf 136347495776280) (lf 94569074278532) (lf 94569074278532)) (node (lf 50032947060803) (lf 1117002666804592712) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 1103500669115629636) (lf 1859795) (lf 1859795))) (node (node (lf 109960357789828) (lf 105557411708939) (lf 747687705076613156) (lf 109960357789828)) (node (lf 4228243499) (lf 9150611967044938924060) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 1035953265735155812) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 7453160220494521352200) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 116557561380948) (lf 999890383721447462) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 105558217064506) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778321) (lf 1130512368053829652) (lf 778321) (lf 778321)) (node (lf 3522861) (lf 7305793433487435923464) (lf 3522861) (lf 3522861))) (node (node (lf 121506572230805) (lf 94565113888792) (lf 909835983359918150) (lf 121506572230805)) (node (lf 117111478853765) (lf 1026926274868248640) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030211084363) (lf 1103475378334548006) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 6494019602851450667020) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 116557561364504) (lf 8191327227616722354196) (lf 1335431)) (node (lf 7046832167) (lf 1026906483658801180) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 125351439925324) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040055) (lf 1103500669920936016) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017446539126980612) (lf 126450682773515) (lf 8781442902787499622436) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 1116987273641410604) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882133) (lf 134702523547656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 828752500516749320) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670533) (lf 7114276871) (lf 972878686393663536) (lf 117108525670533)) (node (lf 11732696719070832476190) (lf 1117002666804314170) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 59930430971973) (lf 1130507970141470742) (lf 59930430971973) (lf 59930430971973)) (node (lf 3211583) (lf 8191291192222633558024) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 105558888153112) (lf 999917871512141912) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 1116998268757917760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315497005) (lf 1130525563401519142) (lf 7315497005) (lf 7315497005)) (node (lf 3539301) (lf 7453340366678639755276) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630618117) (lf 774704907143184412) (lf 999900282413105174) (lf 4630618117)) (node (lf 783720904639398026) (lf 900805693421453340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 1117009263874228308) (lf 7449862223) (lf 7449862223)) (node (lf 2056315) (lf 6124949611188743929864) (lf 2056315) (lf 2056315))) (node (node (lf 1302663) (lf 954868683447631936) (lf 999889284209819684) (lf 1302663)) (node (lf 417811) (lf 8486403088396713525292) (lf 417811) (lf 417811)) (node (lf 136903762026697) (lf 1130485979237498892) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326229) (lf 7453232278088559411208) (lf 3326229) (lf 3326229))) (node (node (lf 1677910037) (lf 126450951569419) (lf 972885284000301124) (lf 1677910037)) (node (lf 106115624304816) (lf 1144030862041055290) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 7453151215494289850380) (lf 3227975) (lf 3227975))) (node (node (lf 532509) (lf 5771984920) (lf 532509) (lf 532509)) (node (lf 57730333745223) (lf 9372062987713613070400) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960209) (lf 1130534359763107882) (lf 16040960209) (lf 16040960209)) (node (lf 3424627) (lf 6051207677487115059220) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 1144000076319801372) (lf 891813891624452122) (lf 188423)) (node (lf 103915728511141) (lf 8486457122796149047324) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 1144039658134208598) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7010429355525432049672) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 954873081494143048) (lf 909828290939273254) (lf 11879456909)) (node (lf 12013854871) (lf 1035922479141011500) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 1130517865075179532) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7453277314084833198088) (lf 3162407) (lf 3162407))) (node (node (lf 85232590831888008332066826) (lf 85767678558232) (lf 1071975470918910040) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1117019159478976570) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 134702523777060) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 7453178237092054122508) (lf 3244369) (lf 3244369))) (node (node (lf 15235063971) (lf 126450683002904) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 1035937872303800392) (lf 110514274869385) (lf 110514274869385)) (node (lf 811091) (lf 118759604838488) (lf 811091) (lf 811091)) (node (lf 3416479) (lf 7305604288900155785236) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 3892510727) (lf 999900282278887444) (lf 286731)) (node (lf 1026915284114751620) (lf 7379472334386467536924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99739700883462732043010058) (lf 116555346772044) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 1130517868967493702) (lf 2040053) (lf 2040053))) (node (node (lf 106507) (lf 9328754746) (lf 7674611236765148987428) (lf 106507)) (node (lf 7449600047) (lf 9371981903129110954012) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1117019159479009382) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 675614717875765256) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1117009265149542484) (lf 7453277332776530870314) (lf 12013723795)) (node (lf 12953559197) (lf 1026926274868150330) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 972858891627593748) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 8191237149027105013768) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 5100748824) (lf 936857581124190278) (lf 121506572181645)) (node (lf 954873085387358340) (lf 1144019866924712000) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 58830516477995) (lf 101166210834470) (lf 58830516477995) (lf 58830516477995)) (node (lf 3318163) (lf 7453250294686092181516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 9328869400) (lf 6493992586751244533782) (lf 1597579)) (node (lf 7046733833) (lf 1144000075715264540) (lf 7046733833) (lf 7046733833)) (node (lf 12249124497688531386436) (lf 1117019159478976588) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2039929) (lf 1103503968992739416) (lf 2039929) (lf 2039929))) (node (node (lf 774698310208405636) (lf 9329000506) (lf 7305793448880598712356) (lf 774698310208405636)) (node (lf 11215908654132681342992) (lf 864785692227010604) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401625) (lf 1130511267736879112) (lf 5973401625) (lf 5973401625)) (node (lf 3293453) (lf 7453223270889304653832) (lf 3293453) (lf 3293453))) (node (node (lf 116558232961156) (lf 136347495645195) (lf 7674728336952530599984) (lf 116558232961156)) (node (lf 140200686117039) (lf 6040420410) (lf 140200686117039) (lf 140200686117039)) (node (lf 13134568226422340206660) (lf 1130517865746268182) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375425) (lf 999873891047030792) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 105560230330392) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 105560230543424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (node (lf 3359083) (lf 882782499758440460) (lf 3359083) (lf 3359083)))) (node (node (node (lf 10000343173) (lf 900805696709787676) (lf 8191246163922941165590) (lf 10000343173)) (node (lf 1417261) (lf 9150485866255372320796) (lf 1417261) (lf 1417261)) (node (lf 12396576851988690042896) (lf 9150621005030519259220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 7231754255613330292744) (lf 1007675) (lf 1007675))) (node (node (lf 1187857) (lf 105562176700480) (lf 765703203097755686) (lf 1187857)) (node (lf 20669939732) (lf 954857684640301100) (lf 20669939732) (lf 20669939732)) (node (lf 136354006204616) (lf 1103473177566429196) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 747672311913824264) (lf 3277079) (lf 3277079))) (node (node (lf 5972893719) (lf 1144040757645852683) (lf 972886383511928902) (lf 5972893719)) (node (lf 4765294659) (lf 7114244154) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1130514567479771162) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457353) (lf 666609717644263436) (lf 3457353) (lf 3457353))) (node (node (lf 532497) (lf 7114162200) (lf 532497) (lf 532497)) (node (lf 57729796874309) (lf 1035937872303718472) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973843152) (lf 1130514568956166192) (lf 15973843152) (lf 15973843152)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 94567060308012) (lf 7674728324857902694426) (lf 1237127)) (node (lf 6936768500368374268044) (lf 85767947468828) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531270608053633044) (lf 136347495776342) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826975227967) (lf 7969660047360073564168) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14027202705) (lf 1144024265575612488) (lf 101166210678822) (lf 14027202705)) (node (lf 1107989974287270054) (lf 1035922479141044268) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8523604055) (lf 1130534357749841932) (lf 8523604055) (lf 8523604055)) (node (lf 3408169) (lf 792708308187611144) (lf 3408169) (lf 3408169))) (node (node (lf 711654513434574986) (lf 85769020735512) (lf 882809987549134910) (lf 711654513434574986)) (node (lf 46734412161093) (lf 1144050653250650170) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720617126) (lf 1103489671851704356) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 8781343810401557757964) (lf 3424597) (lf 3424597))) (node (node (lf 12013887651) (lf 125351037190168) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013061) (lf 1026930672914874440) (lf 119311039013061) (lf 119311039013061)) (node (lf 2023669) (lf 16443179112) (lf 2023669) (lf 2023669)) (node (lf 3539325) (lf 7674584206371291693076) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548899) (lf 105562176487448) (lf 7674728321559367811092) (lf 548899)) (node (lf 10847144907794593103878) (lf 8412490002516081475612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624688778) (lf 136347495612492) (lf 13624688778) (lf 13624688778)) (node (lf 8523817079) (lf 1103512763877933126) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155211) (lf 5771837451) (lf 828759099465662500) (lf 1155211)) (node (lf 16040468655) (lf 864785690750566444) (lf 16040468655) (lf 16040468655)) (node (lf 47834326425623) (lf 1130484879457419272) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 6272586614173472079880) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 7114244107) (lf 999900283755282474) (lf 7748434236364146507923)) (node (lf 35738356244527) (lf 1144019866924613690) (lf 35738356244527) (lf 35738356244527)) (node (lf 106993846205060452603936802) (lf 1130534358286712852) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3506485) (lf 7969885227341442498568) (lf 3506485) (lf 3506485))) (node (node (lf 990895282651873420) (lf 125351036928024) (lf 8781650087062056714310) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 8486457142587358347328) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288167125515646877738) (lf 1130511269750145062) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490145) (lf 8781415867995595816972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 7113736199) (lf 738672809240461334) (lf 7158066364012550996100)) (node (lf 1400875) (lf 864776896402423836) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1144050653250650188) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161176) (lf 138003608305758) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647199) (lf 139647037456442) (lf 7674737337554715590692) (lf 647199)) (node (lf 106114751766673) (lf 864785693569187884) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120901717) (lf 1103500665089097736) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 738665112659066888) (lf 3244303) (lf 3244303))) (node (node (lf 47830433718291) (lf 139647305891930) (lf 936845486496284720) (lf 47830433718291)) (node (lf 1144019871287591070) (lf 136347495530554) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13134568226422339960868) (lf 137998776467478) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 954873077803057176) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 1026926275271098432) (lf 1646665) (lf 1646665)) (node (lf 69826438324271) (lf 1130511270018580522) (lf 69826438324271) (lf 69826438324271)) (node (lf 3506539) (lf 7969903243938975268876) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074117765) (lf 85771235803164) (lf 972859989864153110) (lf 11074117765)) (node (lf 26941055082509) (lf 85767947386908) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 9372062998708729348180) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 630578721601978376) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 7453277330577507614758) (lf 5435957261)) (node (lf 12416606375) (lf 1035922479140929580) (lf 12416606375) (lf 12416606375)) (node (lf 52232909840411) (lf 134702523580428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 7010528434717234380808) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 139646433312779) (lf 936859785516154954) (lf 48929945329673)) (node (lf 6644392003) (lf 7114276922) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798918) (lf 137999044902938) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244363) (lf 7453160222693544607756) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 116554273030168) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 954873077937373256) (lf 57729259970569) (lf 57729259970569)) (node (lf 15839396016) (lf 138000521297968) (lf 15839396016) (lf 15839396016)) (node (lf 3449251) (lf 8191029990041315360788) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899020805) (lf 94567328858156) (lf 972862188887408666) (lf 4899020805)) (node (lf 8707709974640019669132) (lf 1116978477548617756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 1117018059967332442) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529086) (lf 6051207670890045292552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111379) (lf 125351037075467) (lf 7674737338654227218470) (lf 1812111379)) (node (lf 1107989973884518550) (lf 1026915280154820652) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105785658223678075989245982) (lf 1130493676355878932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244331) (lf 936849886690279432) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 864785690750451736) (lf 891820485338775620) (lf 1286173)) (node (lf 55531042021381) (lf 8412616123096857378880) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047274597) (lf 1130514568150859812) (lf 7047274597) (lf 7047274597)) (node (lf 3359063) (lf 7453223273088327909388) (lf 3359063) (lf 3359063))) (node (node (lf 303139) (lf 139646433181720) (lf 303139) (lf 303139)) (node (lf 972891882211819716) (lf 1144024264971337800) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 2007219) (lf 1130512370872401982) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 6494001592850987663380) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 109960491499544) (lf 7674755343157132083220) (lf 1204357)) (node (lf 3288653861) (lf 864776894657544220) (lf 3288653861) (lf 3288653861)) (node (lf 44535388921925) (lf 7114276940) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 1130525565817438282) (lf 8523800663) (lf 8523800663))) (node (node (lf 1155085) (lf 9328869434) (lf 7674638258362913259556) (lf 1155085)) (node (lf 12819226791) (lf 94563771826220) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 1130493675550572552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211529) (lf 693629116385280008) (lf 3211529) (lf 3211529))) (node (node (lf 5704458261) (lf 139646433148939) (lf 8191264189316566958122) (lf 5704458261)) (node (lf 69823216705567) (lf 109957203165242) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 1130496975025029142) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7674755336560062316552) (lf 3440955) (lf 3440955))) (node (node (lf 253979) (lf 139646432919576) (lf 999910174930747466) (lf 253979)) (node (lf 56630687948871) (lf 105559156768832) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742797) (lf 1130514568285077542) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 792710507210866700) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483101701) (lf 136348502523928) (lf 747680008495218710) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 116555346788436) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437688) (lf 5460866824533992112136) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302673) (lf 900825487919087680) (lf 8191291207615796346916) (lf 1302673)) (node (lf 864788446912544912) (lf 7822320301741961707564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901705) (lf 137997836943368) (lf 8120901705) (lf 8120901705)) (node (lf 3178773) (lf 828753600028393480) (lf 3178773) (lf 3178773))) (node (node (lf 10256777031044749778950) (lf 1117018061242564708) (lf 891817192172601406) (lf 10256777031044749778950)) (node (lf 106115691389105) (lf 1026937269984591930) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820260004) (lf 1130494776270176282) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260741) (lf 828743704692031500) (lf 3260741) (lf 3260741))) (node (node (lf 999903581552459926) (lf 1035937872303685656) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 40136939708425) (lf 9150620994035402981440) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 1130522265135022122) (lf 17114718439) (lf 17114718439)) (node (lf 3342703) (lf 936825695286984716) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 1035913685531148316) (lf 828753601236353050) (lf 13221798021)) (node (lf 97318390292645) (lf 1116978477548535836) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 136347495645270) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 6124985639985762959368) (lf 2007261) (lf 2007261))) (node (node (lf 401425) (lf 1116998268757737483) (lf 792724800862027814) (lf 401425)) (node (lf 16577405095) (lf 8412670155297269645356) (lf 16577405095) (lf 16577405095)) (node (lf 12765696389844702937114) (lf 1130512367516958732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3490077) (lf 765686710423339016) (lf 3490077) (lf 3490077))) (node (node (lf 50029725442067) (lf 774704900767711256) (lf 972891881070067792) (lf 50029725442067)) (node (lf 15235326147) (lf 125351439925306) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 1103475378200330276) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457357) (lf 828747003226963980) (lf 3457357) (lf 3457357))) (node (node (lf 6644129827) (lf 1117009263874179096) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 954873079279550536) (lf 57730333745161) (lf 57730333745161)) (node (lf 974899) (lf 138002266783818) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 6272586620770541846548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499205) (lf 1116987274916986924) (lf 7453232293481722200100) (lf 110510650499205)) (node (lf 3288719399) (lf 85769021243420) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 1144040757645852762) (lf 121510599237781) (lf 121510599237781)) (node (lf 1148555360443678942) (lf 828744803935240200) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5570224147) (lf 136348770959436) (lf 8781559997477323096102) (lf 5570224147)) (node (lf 34638576115739) (lf 1116987273641803820) (lf 34638576115739) (lf 34638576115739)) (node (lf 17047478430) (lf 134702523645972) (lf 17047478430) (lf 17047478430)) (node (lf 3375405) (lf 1071957875511640072) (lf 3375405) (lf 3375405))) (node (node (lf 1946329101) (lf 94563771711512) (lf 8191291225207982391364) (lf 1946329101)) (node (lf 117111478853827) (lf 9371846814931498893376) (lf 117111478853827) (lf 117111478853827)) (node (lf 66527500738633) (lf 134701181108260) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359067) (lf 6494001588452941152268) (lf 3359067) (lf 3359067))) (node (node (lf 6778363941) (lf 1144039658134208536) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211803272) (lf 9371972920119112007752) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023603) (lf 138001460822078) (lf 2023603) (lf 2023603)) (node (lf 85771235328007) (lf 7674593213570546450452) (lf 85771235328007) (lf 85771235328007)))))) (node (node (node (node (node (lf 548869) (lf 85771235328024) (lf 792714905257377812) (lf 548869)) (node (lf 125355869642914) (lf 139646433312792) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979623499) (lf 1144024264971468872) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 1130525565414785092) (lf 1859763) (lf 1859763))) (node (node (lf 109960827576454) (lf 105562444922938) (lf 6494019616045590200356) (lf 109960827576454)) (node (lf 7449468971) (lf 9371972895929856196636) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 1117018059967381604) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 7674521149379438624776) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 116557561413716) (lf 8781650069469870669862) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 954868679756480570) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729169) (lf 1130514567077117972) (lf 729169) (lf 729169)) (node (lf 3211569) (lf 7453367386077380771848) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186381) (lf 1116987273641295896) (lf 8781560015069509140550) (lf 103914386186381)) (node (lf 125907571875973) (lf 1035933474257207360) (lf 125907571875973) (lf 125907571875973)) (node (lf 59930564976683) (lf 1130496976098770982) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539291) (lf 828755799320117260) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 9060401176) (lf 972858890352525332) (lf 1597575)) (node (lf 7046750217) (lf 1035913683047759900) (lf 7046750217) (lf 7046750217)) (node (lf 59928551710733) (lf 1117018059967332428) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114783975) (lf 1130525566220091472) (lf 17114783975) (lf 17114783975))) (node (node (lf 95118293082253) (lf 126453166161978) (lf 101166076461092) (lf 95118293082253)) (node (lf 4362477613) (lf 7379562415175108132908) (lf 4362477613) (lf 4362477613)) (node (lf 48934106603545) (lf 138001058430984) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 7010501413119470108680) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 9060565082) (lf 101166881767472) (lf 85771907383428)) (node (lf 12953575599) (lf 1144024264971190330) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 1130511268676403222) (lf 59930430971941) (lf 59930430971941)) (node (lf 3277119) (lf 936823496263729160) (lf 3277119) (lf 3277119))) (node (node (lf 4228112411) (lf 105559156588568) (lf 1071978764487688286) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 1144019866924793920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941733) (lf 134701315325990) (lf 1941733) (lf 1941733)) (node (lf 3408231) (lf 7305793435686459179020) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483200005) (lf 85771235573788) (lf 101165136936982) (lf 2483200005)) (node (lf 95669055742090) (lf 8412616103305648078876) (lf 95669055742090) (lf 95669055742090)) (node (lf 1712209) (lf 1144030862041104468) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 6272523563778688778248) (lf 1040507) (lf 1040507))) (node (node (lf 1433735) (lf 105562176667712) (lf 1071946878650482724) (lf 1433735)) (node (lf 1466531) (lf 900814490588217388) (lf 1466531) (lf 1466531)) (node (lf 136354006204616) (lf 1130488178260787212) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162391) (lf 7674593206973476683784) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 1117019160485757030) (lf 999906881764573252) (lf 13745439023113)) (node (lf 106115624272048) (lf 6040502330) (lf 106115624272048) (lf 106115624272048)) (node (lf 65428391796839) (lf 1130507970409906202) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260743) (lf 7674512144379207122956) (lf 3260743) (lf 3260743))) (node (node (lf 4362280977) (lf 6040420376) (lf 4362280977) (lf 4362280977)) (node (lf 48933166964745) (lf 954873077803089992) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960177) (lf 138001058758704) (lf 16040960177) (lf 16040960177)) (node (lf 3473779) (lf 6124994653782087483412) (lf 3473779) (lf 3473779)))) (node (node (node (lf 319495) (lf 94561892663307) (lf 972878684917268506) (lf 319495)) (node (lf 97318390243469) (lf 954848890023739420) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933972254741) (lf 126450951569494) (lf 48933972254741) (lf 48933972254741)) (node (lf 1126034063100707004) (lf 7305577260705321746440) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14026940557) (lf 109960223178824) (lf 936849888703545382) (lf 14026940557)) (node (lf 12819161239) (lf 1116987273641639980) (lf 12819161239) (lf 12819161239)) (node (lf 6376087639) (lf 1130525561656688652) (lf 6376087639) (lf 6376087639)) (node (lf 3227943) (lf 7674638242969750470664) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 85767946993688) (lf 1071978769453793374) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1144040757645852730) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 138001058660388) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 7674539165976971395084) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 7114244120) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 109958277021768) (lf 119311039013063) (lf 119311039013063)) (node (lf 811059) (lf 138003206307928) (lf 811059) (lf 811059)) (node (lf 3441021) (lf 7453178241490100633620) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548875) (lf 9060171800) (lf 101165002719252) (lf 548875)) (node (lf 125355869642884) (lf 774704902915325980) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291179273090748661770) (lf 1117009263874179148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 1103500669249847366) (lf 2007269) (lf 2007269))) (node (node (lf 221195) (lf 116553870163979) (lf 7969759141945038684196) (lf 221195)) (node (lf 11879702699) (lf 1116978477548781596) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 9372063008604333998182) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 8781325793804024987656) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 1144030862041055243) (lf 7969786166841337839658) (lf 14161207443)) (node (lf 12684992669) (lf 1035933474257109050) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 882780300735184904) (lf 3391797) (lf 3391797))) (node (node (lf 846763051944411276) (lf 116553870163992) (lf 8191327255104513048646) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 954868679890862144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133265261609034) (lf 138001058676774) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375457) (lf 7969759128750899150860) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 125353386082328) (lf 7231862349700968775702) (lf 1335443)) (node (lf 7046832137) (lf 7379562406379015110684) (lf 7046832137) (lf 7046832137)) (node (lf 12249124497688531386380) (lf 1144040757645852748) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528440295513) (lf 134704670769240) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 774704907479523466) (lf 136348502523962) (lf 7674728330355460833316) (lf 774704907479523466)) (node (lf 106114751783085) (lf 864785692495446060) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426882121) (lf 1130512367248523272) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 7674584199774221926408) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 136348770959450) (lf 882802290967740464) (lf 954848892909928580)) (node (lf 140200686117023) (lf 125351037075514) (lf 140200686117023) (lf 140200686117023)) (node (lf 13134568226422340206628) (lf 1130522263792844822) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3408193) (lf 1071931485487693832) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 1116998268757737496) (lf 6375858207) (lf 6375858207)) (node (lf 1035937878814244998) (lf 1116998268757950528) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324327) (lf 1130500274902138922) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391851) (lf 7453376395475658784780) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074084997) (lf 85771235721244) (lf 7674755344256643710998) (lf 11074084997)) (node (lf 26941055131685) (lf 9371846795140289593372) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 9371981933915436531796) (lf 14027399313) (lf 14027399313)) (node (lf 2089211) (lf 7305541231908302716936) (lf 2089211) (lf 2089211))) (node (node (lf 1140957193) (lf 105559156588555) (lf 828759099599880230) (lf 1140957193)) (node (lf 169328146415636) (lf 94563771973676) (lf 169328146415636) (lf 169328146415636)) (node (lf 16644776136) (lf 1130494775330652172) (lf 16644776136) (lf 16644776136)) (node (lf 3293463) (lf 8781397851398063046664) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 1144040758518464614) (lf 999907981276201030) (lf 48929945346057)) (node (lf 5033730115) (lf 136347495612474) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 1130517866014703642) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490121) (lf 8781316788803793485836) (lf 3490121) (lf 3490121))) (node (node (lf 10625612833327407104016) (lf 136347495530520) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 44535120437257) (lf 109958276939848) (lf 44535120437257) (lf 44535120437257)) (node (lf 15973843120) (lf 1103500667773452336) (lf 15973843120) (lf 15973843120)) (node (lf 3375481) (lf 7010438369321756573716) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 94563100622859) (lf 882790196339834906) (lf 1368199)) (node (lf 8707709976289488486564) (lf 1026906483659030556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531272257522401300) (lf 1144050653250650198) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826975096895) (lf 8191020976244990836744) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 936845489248239752) (lf 116553870311435) (lf 1071957877524906022) (lf 936845489248239752)) (node (lf 1107989974287270038) (lf 94565114265644) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 52232909938767) (lf 1130485979774369812) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 8781442887394336833544) (lf 3457321) (lf 3457321))) (node (node (lf 86871888846986) (lf 1116978477548142616) (lf 891817186803892286) (lf 86871888846986)) (node (lf 55530505183301) (lf 900825483691229248) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 1130511269615927332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 6272631652368769122316) (lf 3473749) (lf 3473749))) (node (node (lf 15235113123) (lf 126450683035672) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 1035937872303833160) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056437) (lf 16845832296) (lf 2056437) (lf 2056437)) (node (lf 3359103) (lf 7969732111551181389844) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411430411) (lf 7674737328758622568468) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8486276978811053899804) (lf 15503515811) (lf 15503515811)) (node (lf 1663114) (lf 139646433149004) (lf 1663114) (lf 1663114)) (node (lf 8121147495) (lf 1130534361642156102) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269899) (lf 9328836666) (lf 7010555471708161441828) (lf 1269899)) (node (lf 11745452199) (lf 900814488306401324) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907527) (lf 1130485978969063432) (lf 65427317907527) (lf 65427317907527)) (node (lf 3514795) (lf 7231817306008113594376) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 136348502523990) (lf 101166479114282) (lf 1220629)) (node (lf 35738356244511) (lf 109956263641146) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504023779) (lf 1130488178931875862) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 8191246156226359771144) (lf 3522869) (lf 3522869))) (node (node (lf 8117414155484147122316) (lf 126450682773528) (lf 8191291228506517274698) (lf 8117414155484147122316)) (node (lf 1630279) (lf 954868681233039424) (lf 1630279) (lf 1630279)) (node (lf 109412288176132714901618730) (lf 1103490771497566246) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3514795) (lf 7305703363693911605260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 9060565016) (lf 6494001593950499291158) (lf 1089541)) (node (lf 58826892337187) (lf 8412580074508629049372) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 116554273046612) (lf 6376005711) (lf 6376005711)) (node (lf 206716307046488) (lf 1130534363252768862) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 81605370723245044590002182) (lf 139646432919563) (lf 891802893152731172) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 9150449846254446313516) (lf 12953460909) (lf 12953460909)) (node (lf 5973385241) (lf 1130522262853320712) (lf 5973385241) (lf 5973385241)) (node (lf 3260687) (lf 8781388844198808289288) (lf 3260687) (lf 3260687))) (node (node (lf 47830836387863) (lf 1035953267681312868) (lf 972874283515314224) (lf 47830836387863)) (node (lf 1581121) (lf 139646433067066) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130534358420930582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 6124985642184786214924) (lf 3178821) (lf 3178821))) (node (node (lf 12819095703) (lf 109956934729752) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 9150611986836148224064) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503516619794991923246) (lf 1130512369530224682) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3244399) (lf 8191264172823892541452) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 85771235835932) (lf 999881587628425238) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 1026906483658948636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 125351037190230) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 5534689829625983565832) (lf 2056413) (lf 2056413))) (node (node (lf 139273) (lf 1035933476740448320) (lf 7674638259462424887334) (lf 139273)) (node (lf 12819308711) (lf 94565114150956) (lf 12819308711) (lf 12819308711)) (node (lf 50033349713947) (lf 138001058463756) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 7305676339897124077576) (lf 3244315) (lf 3244315))) (node (node (lf 5972893705) (lf 1144050653854679160) (lf 972888582535184458) (lf 5972893705)) (node (lf 13356277955) (lf 136347495645242) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1130534358689366042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260747) (lf 7674521151578461880332) (lf 3260747) (lf 3260747))) (node (node (lf 3422871587) (lf 1026937269984591896) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 954873078205808712) (lf 57730333810761) (lf 57730333810761)) (node (lf 1007735) (lf 1130534360165761072) (lf 1007735) (lf 1007735)) (node (lf 3473785) (lf 675621314945531924) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1677860873) (lf 1026915279751708683) (lf 999883786651680794) (lf 1677860873)) (node (lf 8707709976289488437388) (lf 1144000075715493916) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 1144039658134208602) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902398014) (lf 6124994647185017716744) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422724115) (lf 126450682920971) (lf 8191246172719034187814) (lf 3422724115)) (node (lf 16711688377) (lf 9150611975841031946284) (lf 16711688377) (lf 16711688377)) (node (lf 2080991) (lf 1130494775867523092) (lf 2080991) (lf 2080991)) (node (lf 3260715) (lf 972878683709308936) (lf 3260715) (lf 3260715))) (node (node (lf 1946378261) (lf 900814488306286616) (lf 7674755369545411149892) (lf 1946378261)) (node (lf 97926090784102505085681668) (lf 8486403099391829803072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755017) (lf 1130517866685792292) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408215) (lf 7969732107153134878732) (lf 3408215) (lf 3408215))) (node (node (lf 368677) (lf 1035953265466703896) (lf 368677) (lf 368677)) (node (lf 936859236700815496) (lf 8486529204579442917448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056439) (lf 1130514569895690302) (lf 2056439) (lf 2056439)) (node (lf 3473791) (lf 828753600833699860) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 9060319256) (lf 7969930269934786052116) (lf 1335429)) (node (lf 2617548809) (lf 85767007715356) (lf 2617548809) (lf 2617548809)) (node (lf 59928820162635) (lf 136347495645260) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986798679) (lf 134703731245130) (lf 7986798679) (lf 7986798679))) (node (node (lf 42334217805837) (lf 125351036928011) (lf 7969786163542802956324) (lf 42334217805837)) (node (lf 16040452263) (lf 94564040261676) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 1130494775062216712) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 6125057697579801018376) (lf 3227913) (lf 3227913))) (node (node (lf 5704491029) (lf 125351037190155) (lf 909820590197129258) (lf 5704491029)) (node (lf 11732417495893935505438) (lf 1026930672914726970) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 1130500273559961622) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 8191264170624869285896) (lf 3473723) (lf 3473723))) (node (node (lf 253975) (lf 900825483422728216) (lf 1071967769371410506) (lf 253975)) (node (lf 98530627489893313900199942) (lf 1026926274868330560) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742765) (lf 1130517866820010022) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 972878683977744396) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630585349) (lf 136347495104523) (lf 7674638250666331865110) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 9371810766343270563868) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 1117009263874195540) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 5534653800828964536328) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433745) (lf 105558217064459) (lf 936838889426518052) (lf 1433745)) (node (lf 1466419) (lf 900814489246040108) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 1130534357481406472) (lf 5973286937) (lf 5973286937)) (node (lf 3195157) (lf 7010510420318724866056) (lf 3195157) (lf 3195157))) (node (node (lf 10256777031044682629126) (lf 1144039658738401380) (lf 972881985465417790) (lf 10256777031044682629126)) (node (lf 106115557171377) (lf 1035944469373550650) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099004218327990436) (lf 1130496975293464602) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 7010429357724455305228) (lf 3342661) (lf 3342661))) (node (node (lf 253977) (lf 109958276907032) (lf 253977) (lf 253977)) (node (lf 48933703852103) (lf 9371981922920320254016) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911023) (lf 1130525563669954602) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 972854492306014220) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7231862348606289805445) (lf 85771235967004) (lf 6494019610548032061466) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1144000075715411996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 139646433181782) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 6272559592575707807752) (lf 2007229) (lf 2007229))) (node (node (lf 663569) (lf 1116998270033264704) (lf 855785095410728998) (lf 663569)) (node (lf 16577405079) (lf 954857686116761644) (lf 16577405079) (lf 16577405079)) (node (lf 12765696388194831515674) (lf 1103492968776024076) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178785) (lf 828759097586614280) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 900805692213133336) (lf 114361558171728) (lf 50031738724379)) (node (lf 13624729795) (lf 1117018059967332410) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 1130496975964553252) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 7010456379322219577356) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 1144030862041055256) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485877828) (lf 9150539933640156676168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1007715) (lf 134704134553680) (lf 1007715) (lf 1007715)) (node (lf 3219847) (lf 828747003763834900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 1144008872412823596) (lf 7674593222366639472676) (lf 79174032212100)) (node (lf 4228259887) (lf 1116978477548650524) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 136347495776346) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443678910) (lf 7010438362724686807048) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3422773267) (lf 139647037456460) (lf 936839988938145830) (lf 3422773267)) (node (lf 34638576050203) (lf 1144008871808679980) (lf 34638576050203) (lf 34638576050203)) (node (lf 17047478430) (lf 138001058529300) (lf 17047478430) (lf 17047478430)) (node (lf 3391789) (lf 7231979435594699227144) (lf 3391789) (lf 3391789))) (node (node (lf 1279038238836817932) (lf 94564040146968) (lf 936856481612562500) (lf 1279038238836817932)) (node (lf 125907571876035) (lf 954868679756578880) (lf 125907571876035) (lf 125907571876035)) (node (lf 8121032805) (lf 137999715991588) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 828753600296828940) (lf 3391835) (lf 3391835))) (node (node (lf 6778298373) (lf 126450951569432) (lf 6778298373) (lf 6778298373)) (node (lf 1663051) (lf 1035937872572366920) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419)) (node (lf 9060401163) (lf 747678908983590932) (lf 9060401163) (lf 9060401163)))))))
set_option maxRecDepth 524288 in
private def p36751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24469f528d83be01541024d6f853a19643278d6f066a49f616b8348a4f71f743634d6f8cb2195414e80950c7609bc03782b5017a066c0dd81b703664904048828724f60b5c9308d6ea4f701bc6b18d191a7635ec06e844524f649e40a2814b19ea3274029807ea4f702540ba81770152014c67a527980ca49f2928c0b724a21a6a936cd231bd6019422280b6a4830b5c6d846d98f721b626b7cdc70452329a345c6590c9e02f48e946879ade32741de8d708c77079c12542b5a48218ec6c18687056a36b410f8cbf0096477a31dc687056a18ec13380551bae1a2c062924124da36b2934c0950155495e0d281388d171a2c063926924ae32fa934c68b053a36b4343863b04ce088c6eb52578d0e015415a807e8dcb1f74372468b8d0e18ec1338dd700aa0ad432c864f066a0d2493c91df197d1a1e34380c124d11a1e676863b24fe034404686590cae19543438dc504ea49a40dd81b7036638dc69b8d57032a05e4345814b028a4a32345c0fb00ca492c92b864f24f602dc09c86c90d161b540b2816309d608ec54852698c7649fc149864f24d14a3668a8cbf00b247f2934d26906694a2e3ef86d48d0f33b431d927f01a2495c149808d049a193c12e824b1b0600bc019804324e2355c0bc80a10d4a1a1c369928b066a06ec0db841b1c6e34dc71180fb09aa0592945c63b24d249fe32c865504e609dc04c829925110ad631d86590caa193c05c80bd017e0cd415a927f04e609dc944c1e1049549fe31d80bd0c9e02fc19a82b51bae1964071927f06911d063ee8740a50f1b546f8c7df0d6518ee31d8df0a4f703ec032927aa50b196432b8095012e065442f8239108d4a0e0e780b724a21b7a940c09702dd493e9278179012a33b2937c6030bee01b403782f08c77193c31d806b018a031c65f8335067a49e46eb463b8c9e49bc31d8dd7067a0cd493ac0bd057918ee1078dc50c76093c6c1825119da49d493fd279197d49f607d80b724f71acc35a868b0d1e1b54365816509ce04ea93cc2d724ef088c6d6527580aa49ce071807ea4e306cc921526f817e083c6e2863b0526375c1278d8304a233b414e8dad00aa49b6111807f197d49ae36687b90dd1498e36387dd0d35284e3ef86be8c77284c6f8833d1bae18ec1038d83043a0b5c6d64a139426193c93583349427498c509526b8c760a741498dad1bae08741038d82942721d405e81bb036e06cc71b8d371426388c8fc8e1709322b8a934c33d1be1083e04c820ea4cf026c20d52658d221baa931c0c1037606cc71b8d5724bb135492e5261809601fa92fc7f30f5f1f943d7525d882e388a92dc6eb016e1a4435c420f8532091a103c207003e083a92cc3f1247d495e0cd819d033e355c69b9253812e494a92ac4ff1c6d494e0858172a4a31f743584a139aae493c32c865709aa284c0ca819300a602b2927c17502ee05e468a8ced249b014c054524b888210f4924ce1723f2388a91fc06b0109474e1a483349c6319542ff85ef009e01442a04ae5a36a18c231dc63b0caa17fc2f7853d0a762b942e683ed082a2b045638e23080e2aea572c6550b9a01748e98e3b0bfe17dc1e48e1723ae49042b3463b8caa17fc2fb85ef1c622b9491f853d0a7618ec71d805d15920f5c1ee8e2b23a7474c65f43ad80e20eb2923c02100660812922c05123a51a663f786990fc31f84329523f8caa17fc2fb85ef0a7618ec1bf8afd15e221f456c8419080e388a572d23f15c9490e04b817295cb490471885ff0bee34dc71d85670c9e2b94247922d1c6d2b962bc8ae495d312bc574524185ae37c291fc2d91be1488e2de867e83d7488c38c41e983d207ac305523d8c1a131431d46978d2e1f6291dc615244d486690c8718a4730b3491bc7d1246b1f9438746958fa61a54398833aa4671a1c3b0844ca463189430682f70c7948be30f8399093548b60dd84fca457479c01a52298a121dac3f28790a44f191c33b52258fde488e3f8870ca3d30b34388c65323d21c42910c4470b991db63ea876ca43f193c310867ea43b1da43bec7f10ef9486e3be92198fe21f3a90bc66306894856306863a8f8b17ac3c087d50f89484e24d87690eeb1fc43ba52118faa1c42907c2bb0566032a906c02f00621482905c30d0ccd482614b8244a40f18c4902c5090fa61f543c952038c1e14ec3308482a403115423451ff803a00c41c651fd80d647ee074807ea3f3026c1af841aa3ef47dc79183c11e2947de8f88f27078a3c4a8fac0bd09f147ce0dc84f8a3e30f5c1df8f18a3df1d1c8f6c7b90d9947ae329879f23d31f543f351e783c6079430551e580e20eaa8f1c3f30101478614a80caa04b04242315019a04a3f5424890188c83188c32051df80d601fa8eec1030251190e30686428c7f1834310863ea3b701ac0748082a3b332c426a8cb8882b026c1ac8414a3af01c41f083ad86ae0eb28eac06b07d20eb28e9c06b01d60fbc04051d187d20eaa8e7c65306761f8c3f2872ea39b192c203859d23971364329877d23931fc43f051c78536091a8e2c64b0b3a101c2c951c38c6614bc8e0c7d10f3b1f943ce51bf84ae46f632987030f7e1fa28ddc6090bf606c48dcc1b305dd46de325840709bd46d63e791b38fe21fba8d8c619096218d28d7c45f08c200d28d6c6352357177416551a98c96139c22d84d887bf12a4224839907bd) (ReplayFast.packedGroup 6 0x6ec9998d50a6ab351c0cbc64f032d4d4e038835707551ab637c878d0d594d4601c803d198e4d3e69d92c381ca099c15e470f8f721bdc11f431d812a039413392c2810b0c746a282f90e1e021464c470f8e1e0c7441a81471a2e0b6c99acd3d1c63089c6aa48358c8a193c5038999135a0c6496d470f863a193c6a282f9010a326410f8d3d05ae0b6c6a38d17028e065e5038999063226b2042c1170cae17bc300806b032e4d2c2428489098a0144042419780d6196432b8197256a49ca18ec31d1932045c41a81190e1e34ec0fd8e311a824bde1158d549c6301ac32c865701d2064c03f8e3115051c3e18e8c991a8a045c99a870e906b0c7464c8645133220d469e92f71a764b6c189870ea5ef01ac0fd821d13f2350471891fa906b20e44cc883b106a193c503831d1932351408b82db05ae345c6a381ab25ee0c6c36687b90dee1c3c69d81f503ee08fc69f934d83ce0a5c125470f8cb24d348fe8344863b351417b81170c9e054450389991072281418e87e50fa24cec2bc822f045a089c4ff8d411a7634f410b82b7269a081218ec2c100c61914387871b05960c1418481f503ee087c18d831d047e34f437a82db0f9a345c36592f6a69b045c32c86570bde180402e80550912065c9a5d34b02320474533534b93b6047c4b653498c9e13da056c26701594d1e31993458ca61f443f287e28ddf1efc37753439a3e08bc69a5341803a012c0cc8170a67f05340ab8c969a5f34bc0a58cb6a67b02f40628d6e8d2f1a5c3b8533b8c2a18ca99cc09702e605bc32c8657005e0074082820504ce0662347c68f1b114cde3f9877f8fca1dfa99accf1028a0b6468b53338c9e281c4f8933189e2279a997c5ad0b9d1f4e3ea87d2a65b1ae405b532b9a8e494c69253299a2e4c1c6775327a4a63512992c77b0f2e1fe23b5c7e50ed54c8e16082cca643106c6fb531f849636ca98ec64f15462bfc18c8ab4a637180c2fb82f4a6330cf46a253178c3a13b433b531585820b2a989cdf7087e37fa986c0970492091c01780c92485494e0d89252a60b025c082818102e11fbe3f887ef24751afe35f87df0d3925ce69f858b1a990aae15182ab0d1625cc6c782251bdd4a9e0279304a3b3476464c42ab8542193c155833512e61964151834885570a844b9820f05461964327819b036606dc0dd85c3251e0d249538561261a37646f58441054a0aac6918d45093203ec970530d8c9e2ae45578aad09e237aa985c27b04fa361a4b9c2a312e64c2c98682d7261e327c988c22f1b514c3e0269304a5c7110421e92e2a61b0b6416b86590cae064c68d8d3d19ee05140bb895ca6170a8c938802f003a0b5c9828c9f040a4c261148d5aa573038c95c5307820a49c297fc1df0409493605e80c1249933d667a8cc302ee331a67ac17d02f233c24b9d2ff05464c1400e804d009e49c416c8973043a33d40a28d1892e708744b9530580d6195403f930381d617524b9c97312fe013c95a8d3b02be2572980c19f1a554b6e16092daa5ff088c1128cbca5fb067c0ce8d16a5f7066c0ce819f1a7e494c68e52f985464b3a97bc13901f603cc67852f5847e02dc6f886f28de31f7437852f380d647e470c80eb07d2021a978cdb923f236da977c1d50aa60852976c7cd0dcd4bae68e8cf919424ba60a38138a5bf03640698c92a54308741118c9c9b471b8434fc7cd0d3d365665891f9195d1a3e16c868b1b32365468d819f0d1d3666045808f012234f46c381b32541365606680d9193e01ac96f468f8d16346c03282b525ca0a0405b86b50d1e1b2c3a292e91b0e019497292eb029605140a68c9f19ee368c035804d010a0fac1f891df1b32365405e8da9069a4b742a483a6a5d74b5c032864f027613dc6d2849909ce13b46cc8c8123f2162c6ce52e981320a64123824b24fe007c01281e11ab608a49398c9ea5cf052c0e752e5887e110c971cd9d23f23662970c065016e4a6409f52df81b2034c64f9261199d4b5e07880fb25ad4b76327849909fe369296dc2cb03d60c1296cc7f10e314b5e9388d3ca5ab026c20b52d3859648dc31952d1812a02b2967c6550b9d4b366ce85531c151a9e3ef86a6a59734f46a6855323f2352a8e4c5eb0ca647243e052c98d3219da963d2a31c4d4b1607392c380aa02a2960c7df0de502061f48080a57f06740bc92bd816e028c95dc6b10fba1a9295cc095009602a295bc06d01024ad632c8657009601340cb52b3887e110c70546938e9602dc34986baa5631ad405b52af816e0e8435a92ad8f9a1d12375c6eb0f1a1d22955c06700d23662954c095082d4a9e30185f705e14a961a88499074d4a8e32784fea543490c14c929f805e092a94bc29904954a5621f844324db37348fc8dcaa3a7162c1a884d5082533fe8fc8e108d171a2c93f820f05ae36c415a82d7053a01bc32c864f0122371c1a4833505ce02f40cd81bb0366348c9369295028a01fc0268cfe9b8f0b5c6e34d6f809a01fa345c2d71ade0a7415a868b23a6066c0dd81b703664a5a94ed293016d4a6e3e686caa52f025431d8dc7252e0154037807ea4db0a046918d4500ca03ec06e813924da4a6636587cd0d694a5e9478d23252b329c032828101b23514936814b01f64a4e35b91ed02714a469488ca6a3a70a7432c864f23a54a461178dee8e1702dc35c82ad0d231a44385528f811e)) (q (ReplayFast.packedGroup 6 0x1b5e19b8d190cb2195c0ca9383269e023c32c86571a320654031814b03364d3c38d821f04461b2c3e686d701f605d4064939502ca058c26a8d5f1ac6374c11a81bb2651357e064935b258635ec6af81bb26de35aa9a7cd190192088c10f934f1a814e5632c86571a3206540648223043e4e446ba92c31b994e460608416a70734640ba814b0266066c06080631a7a023c07d871b0d961f3436b81652706105c6ce53838c0617dc26a93739b4a06ec17a4d198c0617dc92981b305ea0324060864f261e4dcc9be93831a314df6048808d012633449548db89a334dcc98781b30336018c9c88db301ae4df468c80b6a6fb4c3c146827f1b8a36bc2e485051b75346668c814b26fa4dca9c8cd190296035c0d9939127264dcc0cd806326fa02da9c9c28504f637229c8d3730366066c03180d726fa02dc14282871bfe17249c7c5051bf14df668c819b00c6193c35a86b70f9a1ee4365813d26fa13b44fa5373a61e34640da81b3033602f406480c100c637ec6df80d702960244142938f016e1ac435a87dd0f9a1a9436f86cb26e604e419b833901e2000c0798dd302e2343c15e8175260a09340508ce6a71f4c3c0da8dbf012234640a580c1271a38748fc841b1c2200c41ac8435088605c47038e271c6e05d401f83bd2552339c2e487cb04a2374a9c6c0c90c9e10ec21f8e111c6e4e2e2b085c2a713162c70e5387807200ec667930519ed4e16031803f07aa01ea9c1c43d088a110492585c30ac2105c7055381851a3712343c0c100c601cc6ba91f9083635c41a5835909321a1c1cf4d7f845208bc6bf5375877a0e829a1c54504353466929934324a606d46989375036634949c08d1b261e347414280d70336018c04880b70d721e343dd80c9018a4e0c68c81df043615149c28d370b92141469653858ce216ea9c1d253045a34d29c0c1b324a6180c2fb821105e94dfe222924aa6fb1b340cd80630296139c09e537b9afe34bc6e153798f721c9a9b9c19b0182018c0a58139039e03c49b95377844e37f29bac43d088234ac8fc8d28a6e705d40b8537185060754048864f0d6e1ba405b82150a8a16c42e1924b1c6d4dbe07d81a501220bfc0b1871b25361b5a6f8c017016e37c4344536d8f1a1be29b5c10326d301b40a181b705d9358e6b18daf25130264944536782064d8a9b2c2950b8534be0f08d2ea6c701b40dc8142a6c3106c6e65359834e023c9ac473b8f9a1cea9afc1e104e54d761478d868e971cac3a5535b812a097c1235359863e058c9abc7290f1a1b6a99fd33b267348dc98a52bba57602da999c1e104094cc635980b6a50f0bfc05b928702c54ca66d782ff1b914c3e04c934ca5ff039415e4d2f813209741244cf185ae0d12677d33f1a5d20e60af89ec906b016497f47cb80c6033c050807b0f331a7c354471b81f604e2370c2ff047918ee22d84e709b5145632781b309d30a4c19a431b812208f20b7c0970cb2195c14882bd017a03940b79243020a06620fac3190675065e32c865504ee09d407ec28f049502b6031808524a6025c30185f70c9e02b419b819705ee07d4064819b036606d417a863b01fa01dc18d8c8112aa052c9958d311a3a0a1419187290f1a1ae427480b68637494c039933f1a5e19640d98345036a03243278151029633bc9958d310ce234dc2e185c90ac2132c267847f07ed03f604281f5036a06cc0cd80ad032e0bdc19b92530c9e281c4f88a0501fa4cc469840fd81ae193c503861513320b0404280970c8a0c6c0788013002203f40798171264605d438b81cf0e6a1b843ed87cb0f9a4cec2f587990afe15e428a431b81ae27c441c89990c9e281c0318085012e04e436687b90d6e1c3c0ba84eb02e237ec018831b083602dc70e8401139907d60568337010a025c0b7924302ea03c433b870f03e91c663f2871a8e1f018c06b819f039e04e494d86e083eb02b40cb80850cee20e44cc864f140e494c32c864501ae07d468f834504520c4c96d41f5810a494c04b816f02ea0cdc30185f7067a4ce417a932b1a320a440d0831b03ea07dc31d81cf1a3a1c3c3714677a48604149298676832f02b404292530cb2180c2fb834905de4c1c0d99339032e19de0a5815119dd065e30185f7010a494c17785ef062619143278a0713320b0418287190fe21f3c0cb863d1409065e99d822d1acd02b604280ad032e26b433b833b045220d233bc9990c9e281c322872f0e661f9439a871b0ff60c142ee93330ced02b60399253012e19642f786030bfe17dc32a933f1a5e02b40a8814b19de4ca468f9305020a0bd40b98291017a18ec15e827503be0164105812d08fe14ea056c22f029634d2042c659015a35040428c990446351469e82d705b6351c1a28d170296065a042c0ad010a4c3c6785355858248e2056c08519e202b49a8c06b009a47ea056cc9926a24c649a8808519e2180c2fb864f015a345c17782f505ee052c5038999140a0b0416687170e6a1f6c99d822d1a7601640ef82b7040902b60428cf10206196432b93551a7a087c69d8059024e065404a80e501594d469a8933526ab0b6c6a25351a6a24d540a58d168d5f1d9c39586aea6a34d5c031864f05260cd49a880d7033606dc0dd8d171aa2052c03d869b0fba1b1c3a8813d0272126400580131a9647e46a6843d082613c450353578c9e01e49aa8293066a) (q (ReplayFast.packedGroup 6 0x4e2c6fd93ad85ae37aa9c5c3c903ba193c06485c90b8615140cd938f036e4e2c204c0fb08114e2e1528d19037a357e16b8d228813018c0a58d5e83bb0a9468c819b0192018c32784091a8207746e481b703761a2c68f8dd30b864d840a580fb0a8a37546e583c90882357e24c813b23de0e920eec2a50812032406081dd252a375c9b08dcb0876105c6e641dd854a4c3c2048daf050a34646a082ff251e066c06480630c8a193c05b86b30fbe1b5437987531abe372c8fc8dcd08164d846eb858b16d62d541218241081e19b426b81db83ba076c2d291c8a6c3193c9c5440b850a0bfc009801502d2102c1214d5f9a320a94987928f081236bc142819b00c602dc35a87cd0e8a03046ea83c91abe0e841a5835126c1357e064864f0a8a15246af4e0ba5aa382a703c0c100c638748fc841b1c220d2c1ac8e06a75702dc192c6b70f721c9c19253a9a3f238729d3c2a5261e36cc68c928f0182018c01e81d3002e08fc1a593a18b164c82959c14b0e1d102632a84090b9d1c6e0a5871aa5534acc70b843b1c454a366fd81b91a4935fe35880b6881310249548251049a0a941178d7f251a33aa954c2a50cd74c3c3354409854a4c3c204866b845e370a204c655054a196498793a104e64aa4064864f0b86158468c928f0336018c13d866b03764e5420483391a96353421d870a881309ec32a82a50cb24c3c9d0827325523464947819b00c60d149ca833905fe1c2c5858b1108124e8e1178e20a7430a949878d190cb20aac1a29395045e35549ba8dc2a72b08bc6fe537586724d3e17f8a94a5234e4c13f8db28cd70a9468c807325220b6c16b81bc854b4dd49a79375272a369433582a4a6eb4dd49ca8da8a733070c0b25375854a088c1138dd50b921414714525d887a11046fb924ba3f237d2335c5c90a0a367a152c2a5036e19ac6b1cd6305160a346c84d639b5a0a246ff466b81ae0a940db9395019203043358dad1bfe38dc6b18dc50496078410f8d829ac734646ab808f0336018c92580b70d661f7c37986d5017a030417f81d5047a0934927925d02cd19ae06b82a5036e4e5468c866b1b4a37ec6a88d631b7e0bfc9ba843f088633fe67f8e1ca6eb358c6df81d51a323544047819b0182018c05b86b30d6a1f7c3e686f30e8a090c2c58e1d23f2106c708834b06b2154c703d3751c0d358e06480c10496332e0f0821f1af519ae06b82a5036e066c03186590c9e111466583450cd64e8404780b70d6a1f343a293991ac636446ce8d890ce24e8a6b1c0c90446087c6b153a3867213545d853a19a324dba335cccb1a3219ac9b7cd3d04463502665c44501ae34640cd80c100c6332c0568d3d26de4a3c69f8973016e162c8fc841b0d6a4b2c6a5834b06b21f346a4874526e94dbe68c8d2f043e34ea665c44501ae066c031808f016e1ad43e687450cd64e6435887dd0d4a0a940db8d19019203049d093a3274e19c466584d51b72091c9ad824d26de33829d3c08f019203046d9824726b609349b78cd8999703142ff85f70a0614146658db71b7a36ec1f393a58ace0ec2665cd190192196432b864f26b634bc0ca8a8102f2087c66553a38cb2195c3278d911b3a361c33884d526b60654667817915014e8622280d70336018c04780b70d6a1f343a2866b27321adc3dc878b0d661f7c3a982a5036e17fc2fb86450c9e0e5c2b793a11b22367433884d506a2104c5ac84f518fa144c2c282fd092e124c8e453a1888a066c031808f016e1ac43ee86a5019203042a9939f048e4d6c697824d043e4dbc665539f8c9e36cc6dc867109aa31f29ccc0c90182018c1ff841b00660d2c1ac824b1b6a361c9cc92f08cd7111406b819b00c6023c05b86b70f721c9c35987df0ea61bcc15281b70182105c33553998aa64dd2335c08f088a066c322864f273a36447188df709aa10462c58b55047e32042088413060219ac9cc539d8ce24e6e17f8324a72f162c5aa42a5854a4e5c68d53998b4a0d4c1aa91c8a72f089c69a5395837206ec98d5383819203040e881d5049634729b9c58b1b654dc615b820ea5af1f943e185ea9b53089c71a4d99849a08f22d8c4f116110a969b882a51b5216c40dd8da525c64b5c6cc8d191a7a052c06b819b0192018c38d870f0d9a05e43dc8ccf0d6e4d6c05b8d870a0a0a1c6cf85c91b594dc66d482a50b624d3e9888d889acf088c66bc2271ba91ba602c81268b63346411186e91a82351419e85b08dd3066c111814b01ae018c04780fb0e361c3c366817502f21ee42d886b70dd2087c9a7833d19ae0c746b3531f856e0d12718c0c9018207440ea931e9b5304cc68c934903791b5e05e84508d8f05dc0bc8d0119b202ae02980aa854b0cdc0a580d7026634640cd80630dae16c469e808f0e361b1c36687dd0f721a9435b8e31016e0a946ad822d1b510a9668c8d3d011e0cdc06b80bd01920a946c4831d057a333c126936f80724dba718c6030bee4b8c9b945b19a3238c40cd82230296035c031808f0e361b343dc86b70dd216c410f934e8b6316c49b8537b8a8a170a9b8c21f044e4dea9b7c17901411bde6e28d2f1b0516c6031814b03361c6c36687b90dee1ba435b808f01ae02f4064864f03aa0a0c05b82150a8a0af42e1824d047e08f49b885b105fe06ec6ff534f833603243278d6303aa0a0c05b8215252a15146afc5c31bad) (ReplayFast.packedGroup 6 0xa940ee80ab1b06056c68c930f251e066c03180b706420b5c0db82b51c0e370c8fc8d19054a4c3c947819b00c602dc35987df0ea61ac43ee869b02b6348c0a591d3275e37728e9c0c500c60d2c00383ab076a01ea703c0ab1bb1370e1528d71a61e36c2190c6b30fbe1d4c37986d5251e066c05e832102ce05940098d5f05fe37d46ff91f9275e37da6afcdb71b7e14142818dbb1b7a1b1e1f384508643066c05e80c102ea357c6b886c70c9e0bfc1908b5916aa47e46ccc671271135c66ff924f05fe09340b480110479357e3278db31b7e371433881c313e91aee35d80b69a530bfc0edc6450c9e162c26b840b16d60904121840f0cda076a687cd3109aa34aa682ce3709aa492266eccdd050a0a1c6fa93611bfd33769878db31b6e4d849a14687a6864efa0add34902b50c860ba817702f2341466e831d249a36646b8415b8156077468c82a5261e4a3c0cd806302b6360c19081bd1abe0ad414380b70d6a1f3436586870e3634c2343c687054a4c3c055815b1a320c840de8d5f056a0a1c0ee8d83251e066c26a8d2923f2343c6954d2981563464152930f251e066c6948d0f829649e2343cd19054a4c3c94781dd0156360c0cd806302b60c840de8d5f056a0a1c05b86b30fbe1bcc0ba815f0d0e343c708468782be05d468c82a5261e4a3c0ee80ab1b06066c031815b064206f46af82b5050e02dc35a87cd0e8a1acc3ef86f309aa370c8fc8d2b02ee05e46838ce1063a493412686869b8713547054d5f854a34640de82d7015603249b08dd886430a940ee80ab1b064c3c0ad8d19251e066c03181b702c20bfc14280b71abe1acc3ef86d50de6349c0b18011047a090c12683211c2238dc8fc938886433464152930f251e066c03180b70d6e1ee439380ab03ba02f406484d5249219c49da83209b0703246bd937f1c224e349d44d7ba6c2172470884371c19357e0ba82a5261e02ac0ad81b702c20a1417f8d19251e066c03180b70d661adc3ef87b90de61c9c6938d5f1c2238dc687d1f902ee05e470e8d0f19ce162c926824d0481357e0b0828505fe135492486710642193c0e0899c9a4f02ac0ee82a501924d842e484099c22141470641619bea37ec8fc84d51bed056e97884d51b7d02ae68c82a5261e4a3c0cd80630812370c0558d571a7e4eec14380b6815702ac20482a5261e056c0b08b551a4e06ec6d98dff1af6162c6fb4d2782b605845aa864f16b2360c20483971a3217fc2fb81bd056a16bc2b28b5282c34d246c18dc308123464152930f251e066c03181bd056a349c05b828723a603ec68e415b82b6360c0558dc308123464152930f251e066c03181611abe02dc9e0864f037a4e9c15a4d5f9b0602ac68c82a5261e4a3c0cd86b30fbe1b540b280fb1abe34920b0cd830156370c2048d19054a4c3c947819b00c6058470380b723a64f060dd93bf9b660a1c6ff51d3854a4c3c68c819b0182018c0de82b5050e34746df849909aa4e2c6dc86cd08361ee41a583590e8e0e7c1de8db49c0f193c27b8d278d6a1f34365819b00c61c6c6c18dc3054a032406280c11a621354695841b1c0e0d646934d838156370c2048d19054a4c3c947819b00c604cc0db928d1b6637fc14380b70d661f7c3a98d7b23a637da6bdcd19054a4c3c9478dc30336018c05584091bfe36cc14380b701920314060841b1c0e0d646f9415b82be056c6bd81bb081235ec15a81b7054a4c3c3278d83274f0a1c68e8dbf0932316c2da8c5e9b0735ec0db82a505ae370c68c930f251e066c03180b70d6a1f343658d23271612646f54d7b82ea02ac6e1840903ba3464152930f251e066c0318db31bfe0a1c0bb8179016e340466c86b3063a49343ef8d6b049a1a2437993a68d0f3464152930f251e08f412081d31b0635ec2c58686a77b11fc26453bb9b8610241528d190192031406093b30836381c1ac8d48a77311fc2685391828e04ea6ccc1d31b314e2e031814b027502ae68c82a5261e4a3c6e1819b00c610249a180b70d6e1ee43c586b30fbe1d4c36a86450c9e4e449d993b91b8a36e41a8938b01564d246df867109aa104c5ac816509ea16242c282fd0202125c8e440ab854a4c3c05e80c102ea05dc0558cf8a77310249c893b31a320a94987928f1b86066c0319343016e1acc3ef86f305fe4eec11e824d27714eee20482a5072e032406281d10bfe17dc2b2821aa77310249c893b305fe3464152930f251e370c0cd8063268602dc35b87b90e4e077405e80c9276f0af419b831ea76b0cdc15e53b3854a4c3c68c93b1815a25ce4b98d56a75f162c209538b854a4c3c68c8d3f0cb2195c668819502f24e049a48dbea703193c33884d515014d0e14293809c0f1ad43e68745069600cc03183bd26860e826e1c409088611049a48e368813077406085c9081210ec21a84171c3110260ee864f019217242e18545054a3464987928f0336030403184091c0e370c7148285078602dc35a87cd0e8a105c1d083511c41381e031819b054a4c3c68c928f0192193c2e1854508120f249c58e070e8a1f3435a80b7050a13dc6df4e0780c6193c1d0835109ee381a9c5c2a51a32102418981dd0b9213940de850505b6378269ac5051a9d10261528d190812351c16b8d448813077432780c90b92170c2a2819b271637f471481b703760f0c69a84091c694e2e32784f7054a)))) (q (q (ReplayFast.packedGroup 6 0x36b433880ed16b224c449a80cb05fe4d7207fc1a7011e018c0ee93991ac602dc35b87b90f1601dc32780ff072e47e4080855105fe2d546cc8b588aa347e41cb8071015633942a892f1051e3462672ce271b7e03b421b455180e2069c9cc8077015617fc2fb864f0ce24f2c49a855101960a3c6dd8ce5076a4e92672c0770bee193c5fa83e71b7a48542558c828aa3056432c865701da03946728195081705e49c04101834e023c03180b70d661f7c3a986f30daa01dc71586f7249203b417f81d50816103444e8167047a027c0ba824d015e33b207fcd6300ee02ac2ff85f70c9e15bc9f180ff0aa624845a98c7d05fe19c49f08dbe81ff1acc3ef86f30daa069c03b808f0c8a193c71b86f705fe07545aa8b5902d208f45a9866f020203fc2cf855123914e662e4939d1b3d4dde5aa8b5902d2161c2c6866f020203fc8e44db58fbe1d4a21bc099051e032a0eed349278e0eac0ee93771b210eae21b843319fd07769e3807701564f7c6b193e323f2023c0d38063016e1acc3ef875300ee193c6da83ab27320bfc5ac93d1034e023c03b86b30fbe1b5417f816901e201c4055814303b94e6635987df0ea601dc04793d30ded0eae1da807106960eaa6dad1f90d661f7c3a98077011e193c9cc8db505fe2d649e693d1a75e4f526dad1f900e21acc3ef875300ee023c055864f0dee4f443388bf50a024f849788dbd081a0f8c20e8db4a7331acc3ef86d50d621f7434d81a727314f8e3278e111c2e19c45ac893105fe36dc9f0c28f27b14f7e03b80ab0c9e4d6c14a807127b24f746d28d8705fe33729eec22727b7141471a53d98132091c9ebc2b901954f563388e1ca7a7193c9e88671089230829e8ce1d1b7e10340ae842119cd4f2e33884f4a78f01dc04780630bfe17dc3278397086a0f0c9ad8d630ade4f1c6fd8d911b5206a42a980b718fa1ad43e6874509da4f2a9e3c39726b6358c21a808f00c6069c9e380b6a79f36b42a68e3aa78f0e5c9ad86b50f9a1d1435987df0daa1ac43ee869b034e4f341e1843527324efc2a993c6a79b141471b539980ee023c031800700264e6403d53cb872e0e7c1d2834b06a2499c9668e22a79333640ae8db2883300c420c53c78a0a369294cc0b7253204ea03bcccb00ed4f1605b86b10d6a1f743e6869b0e8a01ec003839ea7870d2c1a892671c314ed607293a6a7672ccc59b93ad8b5e2cc29d3c06f0522032a672cce502ba36ea9adc5ff0bee193c9ad41db8daa1bcc3a981daa6c30a7c9b0539d8b92089c71441db85fe0a140d3808f03b54d6e14a8d268def371404c934d1b5a087c37b4e07872e10ec6ba8db89b9709fc1448d889a53195414d8dcb0ba9332e32780ab09f501de96a80768487090c665407781ae01da202cda51c6e17fc2fb8e110ade154c5b1415d851e4d6a03bc0771c3a05746fd840519974eb46d2440580ee090e20280ab0c9e0a4c9da833482bb332c03b8e37087e023c03181a7051a02dc35987df0daa1bcc3a9815d261e34a46df415d999601dc71b843f011e069c031828d016e1acc3ef86f31b4a05746df858b05fe0754121415d80ee36946658e37087e023c0d38063051a02dc0ae84058446374a0aec0990d661f7c34486b10fba1a9403b808f00c60a3c9ad82470496339c12681d100720364050840502ba005a347c68f1b1d37fe04d80ed1c0e106a6c1c09b1b0536a615a8dfe80ef4b5403b40d98072029203bc4d51b5201dc6fb829d05264e8a03bcccb09aa388c33880d91b720bfc6d4827926fe06a40478063064a02dc327807713390c9633882ff03520c9206ccccb26fe023c0d48da904f2018c26a828f1b9a0364061934d1b3a388c14c8df70ce216ec2a58e208b7702dc35c878d0f7616ea920cdb90c9e0bfc33888b9116a032c07692409b53332c26a8e23273a36e4143937f0352023c0318da9249b035c05b4da9999613549ce8db9035202ac031864f0d6a1f34365924d1bee0cd46d493a71b39493635b87b90e4e49347114b679c4617fc2fb864f16cd4e7626a8d1896cf15bc9668b66a49b0a1c0d4939c9b53088c6ee833d1b99332e96a8ccb249a17246e9822f1c69332e9268ccb052a0a7c6e982231b49332e9268e27199636fc0ce864f0b8615149268e1d278237ec9d98da9277710cc031835127754f0632785c30a8a10cc06d808f00c60a1405b86b30d6a1f7c3e686d50de61d1420593bf1b5338449b08da91b494efe03193bb87860e82665d24d01324d3466553b5867a37aa9d9ce1d0866036c04780630e8a1d1c3e687b90d6a1b3405b82831b4a4e9e173871b1a1d4e8e6e6938d84463672926c4d5249a4b549c4c4d526eb141470c52798caa1752927d20f067a49ba926d2d50b924e8c6e64dcb8132092c0128dcaa48337346dc83130cb21954073834519c209cc8e9c25126e9372e32c86550132091c12580cb03c2372a706c43700c60f0c27383a49a3302649a68d189c0f009c0654ccb8496332c6d24dcb81ce09da6e1c0990536360e1258033083535d62ff85f70c9e02649a6829b1a4f15ac2e14d19849636740f0821f1ae933765ac84ed168d0c869b08dcb0b923832152ce37093234da0adcdaf0b9236ea055c0d7054a346406480ab02b6352c8fc93612765077669b8dff01f60bfc0b4415ba6920a94987815b1a4e03240558cdd056a0a1c920415b9a4e) (ReplayFast.packedGroup 6 0x4d6c8fc841711320a1404880770156018c951878b075602dc35887dd0ec21c6c9ee8d9c8e37035c03b80ad080e11341ed93da882f193c14a80d70b86151444c8285012201dc031843519961e2c05b871b0d6a1f343a28e0d1aa2387404b84169133172403b80ab0cb2195c44c930f1a7e33ae04b928102e604149d38ce581ca066266bc7410d3521d603b80ab1a8e36cc04b887491330a54055935b00e24f646dd8d8725464f7243ad29f02e51c6e03b80ad080e1c6a3c5c1ab035e34c49298d508e37024c1e180630d1702dc91986b08643018c0498693277501de06b807682b736446d485ff0bee15bc6fa855318f103fe2ff85f70c9e0e5c2a9856f124231f43388ce480ef03fc0ad807706420ad434584930d1f088c972432180ee056c07f80ab0cb2193c150833525aa49f4665832104464b8c6d243219b9a10f46e9407782b602ac327807724ba346203bc68f064203fc03b865905fe0d1437bc33916151a3e07f815b01561a3c936843d0e1d1a3e0ad80ff08764b546e6432182b603fc055832126fe124c3358443087e4a8c67f466b9b8a02649a6927689274a546eb432182b603fc0558d2906424bc421e8ccb1b7d0c8696a8e0682b703fc190815b09261a2c347449382b603fc05586590c9e0a8419a927d06424c44111832082b7124c0ce808f00c60c8407f815b261e4a4405b86b30fbe1bcc36a866b272a0a7c03780ff00ee023c05582ff113a05a4008823d04a249e406580e7045e33aa0adc15b092703fc967415b833a0c8407f86f72726124c0ad46f7864203fc37b8550892701dc0478063016e1acc3ef86d50de6088c6c882ff113a05a40b3801102ea08f41268251049e333c9628d5a82b70c840ad82231b3d0c8607f849306421a2c66b8d888643124c0ad80ff0542375438d8321044e362238dc2a10c9e170c2ff85f7072e371c2b5449381fe4b3c07f8dc9034e1c6c98784928e3703fc6e481a700ee023c05580630c8a193c6e580b70d661f7c36a871b24da34a46658daf26524ddc6e9471b81fe37240d383971aea124e2498dae8d1f088c347470fa546374a37bc0ab1a5116ce338855318f9124e047806301fe4e4c05b86b30fbe1b5411a807701564ca444c816901e203ec24945518446361a24bd30b05063622249c1431a3d056e223927901ff01dc055864f054603fc037930f0522056c249855106421bdc6d4843f092e03b406589350b6624aa37bd37f26b915462498291072e10ec24b8dff0b924aa224bd2d51c31124e21a8439086649249b08e0a82b7067443a80ff05224c3c03782a300ee023c0ac80ab00c6196432b864f02b6124c19a833705ce0c8415a8551050e02dc35a87cd0d96125c0768dff0196025449581950b16215c0bc8ce08aa302ac6dd8d1d01da052c07d80cb0e1e02540bc8cd0892f018c38d8d2c8927056c43a80ff05224c3c03782a300ee02ac190855126e6125c24945519bf236a40768dff0aa2032a24bc2ff0486227437b44938c9e37146d98dbb0ce203b449a80ca8487193c17f867116b1056e43a80ff00ee02ac327815b05ae366415a8497092613fc121449782b603fc055829105ce21d49878077011e018c6968d1d1bfe0a1c69580b71b5a36d43594493811e193c07d849918b6317c2da92e082b721d407f8291261e01dc04780ab00c6056c34380b70d661f7c3a984971bc2023c03180ff261e0a4443a815b0d0e02dc03780770156193c24982ff16b2227433886f7819603b4715415b8546018c32785c30b92056c2a28df9278638a414283c9255d125e6d98df91b5237fc6d68df689271adc3dc878b10ea03fc148930f00ee02ac322864f0dee36ec33893cb1bfe2d646408497092636e417e85898b1216148e44875833a36c407f887505ae332c6f548759b6235c407f80ab0c9e0a4419a807719ba493c15b892b047221d26d8c0ff015636c4282924b26e64a8c6fd45518aa237da9b9d30f26bb01dc055864f09fe4c4e7088dbf1c6e47e417f93971c39492e9b08ccb1c2136c607f930f011e018c2828db10d0e02dc6f0c6b30fbe1d4c07f930f0156193c27f8077011e38dc6df92d51b5a38726d8c0ff05224c3c6658dfb00ee36fc9e082ff1b6238726dec42111e536c644e84169b5b0d449d74d7181fe0b5c6b84cdd8c9e3372491c1a7035237ea0eed2a31c3903fe07f82930156193c19a833d24de01dc0ee89231b3e03b46ff85c90196367415a80991256162c6c3492381fe01dc0ee8dad056a0a4c055864f066a0cf493789231bb237848fc80ed1bba032c04c892b0b1636c26d6c2930156193c19a833d1b3317246f0492383ba03fc14980ab0c9e0cd419e926f00ee17fc2fb839726b60ad42b785531bc2248c208c0ed0195077607f80ab25460a4c055864f066a0cf42828dea81ff01dc05581dd01fe37e407684110b924c4c080924a882303fc055864f0822346627d8dfa8823077407f8df901da364403b808f0156018c322864f035217246b18da9016e1acc3ef86f30ea604046fa807123f237dc2a880cb051e36cc0ea84108aa302649b9892a820336a46c885ff0bee0e5c2a9856f1242248c63c8b5301960a3c6d982b104722bb207fc1dd00ee02ac32780ff09fe04049bf8e37088610fc9d493e282034d6c8fc85c91c4e10f470c40ff9996077403b80ab0c9e4e6407f8da51b3e)) (q (ReplayFast.packedGroup 6 0x1a3e32782ff0d1e388c5b386710d991a3e32784ff080b0bfc327868f0b162dac33884048d1f17dc2ff856f1c2e38dc26a868e8e37141471546c392e60212347c2ff04864f3c5a9455180ee32a46588cbf05fe162c5aa92a323b1106e2e485511a9e4a8c20d4551852a03fc03680772546154465c80e90196006c33bc077197201b403f45518b924e242e48cdd05fe4e3a28ac2ff092f135466e441980ee037c65942b59b8a17fc2fb8db70ade1c6c9cf40ff9b720ad407f8d3e882f012c074806d010503fe32784ff1b8a01dc65080e91b0e36cc6df84d50a0a03fc6af408980a2022215ac077194203a40368295054b032c014814284fb09f414282831b2109f644c8db282e71724055cdf90a0a37ea03bc2a500ee02ac327829d05ae0cd432c834902e60a9403b80ab082d05ce152849700ef02ac03b809b0832253203bc2a50156253404b8173005e4a5c4a69253054a145403b82b4815b1ee4361407784fa01dc05692fb0b164c0228ac2a50156193c1508335066e13ec04b80ab02e603c4940817524a609f495981a31a6109f696a82a504fa02ac327829d05ae0cd432c8515069202ac1528417853a105a28ac2a504fa125e16b80771a8909f606b827c8757145419e82f084fb0a9405586030bee193c1d58279066a0cdc13e809724a64a040b982f102ea00bc078833d0496125c6c4427d854a02ac3278279066a01dc69e827d263235021d5c2a50156253404b8173005e4a5c2a883ab054a01dc0568677056a1a3c67b4677929a025c055817300464a04152930707560a846cf455180ee02b41d582a5129a19dc14c82a119ee0ad42a8858b271919de04b80ab02e603c4017928102ea494c15280630c9e0cd412583370cee36240489282929b349c1d5c2a500ee02ac30185f70c9e0a4c19a833d264e0bc2152c07701560a946a3809702e600c49908077054a4cac6a38097015605cc0828d01028e03c41d580d7015a024c6b38d91261e36cc43a858b1b52124c0cf866b80c619ac05b449388764d846fa42a5a5aa0a9220cc41902e50a9603b80ad129a0a949878d9924a633ac4a682a5261e366404b80ab02e6041407880d724a64d0c031864f092634ac6838db9028e024433580b726fe1b3627f8e1c8cd7018c9494493929a0a949878d99012e02ac0b9810501e20eac06b925300ee02b467b934300c6193c0498493016e10f421f9254892701dc056930f00c601cc35a87cd0d96124c2c592ea892708bc71d42a580ee02ac3278d4907560a94249938d24d9124e4a68d630756349c36682351996124c21f866a99974c341268093012e02ac0b9810501e24a040ba80d724a6018c05b86b10d6a1f743e686a50d96332c11193870142333c13093089997018c68f92e919f51b363668ccb1ae10a964a68077015a34649878d9924a6035c675934326920a92672c339039d0a966cc8097015605cc08280f124a60e5c9548077015a018c6d28093016e1ad43e686cb198e33942c582a527223452672c06319f233946df4cc7998e34da6d2c0631b7234ac6838e1d0122051c24c929899ef37346d7858b1bad25361d580770156253468c806f24f20a7c9b08d4b012e4a040b980cb020a33da6b3c3ab1acd367e32a80cb0baa33de32c865719ed349e03b936e89a7134c8e4494d875602ac32c86571a4e025c9408173004604144a69279053e032c67bc0e7033125366938d9f0756035c4a6829b19ee4e8a6cfc077015635d63278d4989fe1e2a67bc3510876024c6e58097015605cc08280f124a6018c05b86b30d6a1f7c3e686890d9615446a48d1b19ee4b749c84d49812e02ac0b9810501e2018c0ea80170076088c67d45518aa236ba693c3ab00ee350403b822f1aa925361cb85ff0bee193c6934875a7264a446d7441b8a0a35421d5c077015a02ac1d5841b1a8e36a404b817300624e8420d8875051e36ca20dc3ab0156106c9878291082e4b546cc441b80ee02ac4a68d49013647e420d8d4b006205ca6a4c94d0756180c2fb8d751a911b3604b80ab02e60414078925300ee02b40318093087e162c67c8d1d028e1b3409c4d7180ee1e2c04b80ab02e60414078925300c6371471b8d7101224dfc366c6cd0f721adc9264d4980ee02ac6a58d9900e24f824a6c0ab0c9e13fc2fb83ab0bfe0e5c2b78d6300ee02ac031864f0f16367c1ff809b083600c41a58359248635246ab8d5125960ef42218671074225343a287cd0d6a49326cfc5f70756180c6cf8d750bee17fc1cb856f00ee02ac3278d4f1aae34f46a88d9901da19c42a98099051e252c0654d9f875601dc3c58d630c0617dc6ba80db072e4aa403b8d571a7a35342a98320882f196432b84169b3301dc9d84d89a56634726bad25305e935c60318d3725d234526add253263533ae0d58d371a56331e2c58d1c8e3737142a98d868757172414a80770156196432b871b075601dc6638ceb1a3201dc055806f26c24e9c9078d4b057205ba68cc0770c0617dc17a9253266933ae2e4839726b6332c6754cc7812e025404d8cc71b7a3532675c07700de02ac9d3920f057205bc69a8d5099cb12649c848998512361a1d5c29500ee02ac32c86570756105c6a343ab8b920a5403b80ab0cb2195c1d5871b9a9e105e04b928102e6008c0828ce501950eae03b80ab0cb2195c20b83ab26c233ac6a543ab81ae) (q (ReplayFast.packedGroup 6 0x37c05b86b50f9a1d149bd83a083b700cc1c940ab81024c3c94780ab03b637dc9678dc901ba067403b8ca9261e21d4327829f26c2124c6fa806906a202dc35a87cd0e8a49e42e185451bfa0e841dd92451be5076e32c80ab068a020498781db1b9a36e419c82ff2692162213ec1df0415090e05e84fe83b702040558659068a090c13e934901d619641a2930f03b6125a13ec0ab24f1090e98780771942154465140ab8c9e13dc055423d81d249820b9c077194210646598caf197a0a14219806906a205a61e092ae81570204987928f00de01dc4918169195237dc6d98dfb01d210f426a81731b521a1c2c58925015637d46d687530fbe1acc05b80d124c233620b4c08105224c3c0b48e1d047a388c9ba92411bba0b6c0de423d9c3a17249ba4169810205a420d80e905224c3c03786590cae17fc2fb823d032a090c1cb856504fa086a11ec0e903b701bc930416981024c3c94785c905fa4d8426b81db052203a415e824d261e0ad411e8923081202dc35886b30fba1f7c3b086d50de614547138dbb09aa0bfc370801102d11456491930f0a0a36fc71a8e1105fe1b841e0824100221134203816883b74c3c2e482b509ae4d8411e840903b50ad614282b489af0a4421d8d7a88134c3c06f8e270a2a36ea11ec0690811076e19280e90b92248c987928f0bde17fc32a80b70d661f7c37982b70a7a076c7138dbb1aee135417f81d316a207e411e41db816e1adc3dc87270a0a0a449878dbf05fe4eda07fc099238d020607f80811a7a35041128d548103020407f81db1b210776035804f0105076e6e482251bf9020604080ff0cb2180c2fb834503ba076c6e683390cee16c470e41db83ba180c2fb85b10cb203fc1a2808103b6375c26b8dd283bb196407f8345010219b46e6833903ba19de03b8cb100d6388c32c86570c9e19c45d88b1502be28fc95a819501c614142818e1923c6386a336c0ff010219b495181db8cb203fc1a2808103b6101403b864f197e476465c83390ce22ec20edc659068a195c0ca81da8cdf35bc67a41db8c8a193c19c866f09ae339c0bc8a35143a28fc0ed8a3a8cdf38dc67684d502f228d2336c659068a375c38784d78c9e1354338840b9762072c4fa408181fe195420580990536092c0f08025003e17fc2fb864f1a5202f42e184d7010216ce03b92a1193d135e019802500ee17fc2fb8655194617548e8856a881703fc2058d9d1b9a0894710440b89ae180c2fb840b0b6306e417a40818baa02042b544d781fe135c6dc82ff1b9a19643278345067213ec2c4cb0b0c9e2c542d88e1c8aa30bfc19c8b111616101c58244d78c9e13fc20544d38d6e02da205c65901fe0d142058405092f196432b865504e6065424b82ff09a61bdc26a91d319cd134e6698dd302f2135451144979b5e33446df81790672135451a440b80ee328465191d905fe1bda202c04b00d649ca07fc0ff1aaa34f403b8c9904420c9469d40ff81fe37f46c88077195208846b58325809e47f20adc04b23f903fe30185f705ea0c940ad80ff0372387403b8cb126ea111c97943258c0617dc17a832502b60e5c07f80bd019203040dc840508360fa495b840b003e012c1258242881702f406280828487102c17f84972626090c366449789aa3414673858b02f228a2205cdc519a2102c6df441b80ee196432b8cbf23b232e41218ca102ba06542058c92880b03fc0dc832502b60bf405e80c50bfe17dc03f80210ace0eca192c0ff0c0617dc2e4832505ea38640dc85051c390c9630185f705ea03fc06485c9017a031406081b9064a34bc0ae824b003e01fc0478077193e324c65c8cb3083232740338289087a108420d432581fe06e42e48325056a0bfc17e804b092e06e405e8676864b06e42e486570cb2065415a82ff092e339c71381790842287a17ec0771972141465942b59b7614146df415b811e03fc0cd92ab26b64aa46b182b51bee36446d48df51c620d4417e8d2501f6056c2c58db3279234bc6b58043002e1a243ef86b301a202da0adc5f71b224d6c6d48df50aa601dc65485ff0ade196432b815b16c6057c544933d03250bf66c8935b1b5237d42a985f70bfe15bc32c865702664a3426a815b0b1636cc9e4815d02f2065453d42b58bee03fc30182b505ea4d6c71192cd0bee17fc2b786590cae193c0dc8e1d0ce22d9c63e82ff02be36e4546815d03290ad62fb860305ea03fc9ad80c9018206e417e8405064a0ad46df441b80864afa192c3250495105e22d91cc864b03a417d42fd8bee17fc2b780770c9e327c65f8caf23b216cc65c40ff81fe0264147824b004a4f6217dc02504fb007c03f4161a576029207fc0ff02c235d46a34161a546248a055c07719520e5c038816101560fa4041804d00964ad467a8a7c83b70bf426b866d0b1103fe30185f701fe0bd2080c66f05f6134a07fc0ff08361b0c08092a3072e1544074827d03b637dc0b08da90b1602ac1f492b7082e29f40bc8cd883b74a8c1cb86c3251e1a3c0ed8d9d19fe019c9bf9375064a0fa405b841701a233820edc2ff254610fc2c588a916aa13540ed87df0d6602dc06880df19ce4b1c1f484168d1f0bfc951839701d2341434783e9256e105c366ca2302f233b2347c71b1c6d04062fb85ff0ade1544074806d0d1e37dc6c88df51b5204042a9858b16c6057c54492b500fd) (ReplayFast.packedGroup 6 0x1a41cf43a780d20e9a1d2c0690749059e0478166842b019c10a413f80ca04fa09dc065027504f6032813c8273019409c440d81261032051c08d0145104e04984128ce7191c33943038c9a0c0a26fc64b09bd136e32584da8613193418443078c9a0c1a182c64d060919d632386748cf3191c33c4241812209023b0c06d1add1d7e3ea87a88ebb1f543bc475b8faa1e7a366c7e50d991d4e3f2875a8dff1f9437f40178f9a005a360c7cd0d811d463ee8d7e8d0b1f7434247358fba1d42399c7350e651c8e39a87228e2f1cd438b47058e6a1c123a7c7970f291d363cb87848e8b1e5c3bd473f8f2e1dc239cc7970ebd1cae3cb874e8dbb1e5c36e47298f7e1eca393c7bf0f551c6e3df875c8e1f1efc3a647038f7e1e82346c7f10d191be63f887ac8def1cac3de46f58e561d9a379c72b0e7d1b9e3c687ba8dc71ee437146898fbe1a2236ac7df0e71194e3f686528da71fac32946cd8fc6194a365c7e90ca51b0e3f386528bd71f242f546b98f8e17aa346c7c10bd5005e34680168d131a2400b46858d0a005a35bc0fb00ca495a17ec19d05f918ee325863a8d6b191c98b46b38c4648f2358c64f24451a3e04c92088c83183432040b1812a02c229ec60f0a79086e037821a84970264125424581320912123c099048d092604c82488d07193c341467f8c9e19fa33ec64f0cf91a063278680890b1844242408780d6021a054c095015102be04a80ae828701b40a1453b8c1e14ea2a1c60f0a8514fe307853e8a83183c2a0448b8c22122a243c611090d120e308848289131844244408380d6020a31ec60d0c7905b604b816c82e3025c0b843af80e20eba1d8c071076101fe1ff807e8d0f069c3c5467780ee3652337c623242919b61af91e48c8b013c8ed45ef80ee32fa2dcc0771971163603b8cb68b1301dc659455180ee32c228ac077195d13be03b8cac89af01dc651449780ee328220dc0771939106603b8c96881301dc64a43b380ee324a1d5c07719310d5603b8ca886a701dc65e43238542032a17ec08f01ea05dc0b1423d84b2071e38981918f7e1c0a0c7c30b04dd05ce0c88665031d05760bc81771e8903f619c82ac816f13c427793aa810b01c41d940818f1a1ca203fc0150c0617dc03f9253075501fe00a82930c0617dc327807f05e206dc19a9371010a01fc040926f0479020600a85f70c0601fc17881b7254602046a886c30b9234d2040c015010a0a4c32785f70c0601fc17881b7066a49bc05b86590cae0654074808109aa19bc42b40819b7e020467340b7802a02142fb860300fe0bc40db926f052602ae07480ca810b01fc249408182f20adc942884480ff005414980930c9e0cf416c833525fa030406280bd0376020403f80150526193c19e8335017a03140429261002a0a4c327833d066a02f405b82bc810b02ac00a82930c9e0cf419a81bb00ee327c8ec808500ee4b0c64e82211979021603b80850cb2195c0ca8c9302f229f2055c081002a0a4c327833d066a06ec05e80c501820b6497e8093015601fe697815d041e03f4126801f00fe01dc64c91d9193a324c07d804302f2034405081650d4a04063ee86d281570054149864f067a0cd405e82d925fa030405582bd018a498405bc6590caa0c9413a40ab80ee327c65082830b1602ac65f4081802a0a4c327833d066a06ec05e82d925fa0ad415180930626191468d8d17270634c4687843d057a093405b8d1d01020a0c5d6823f19022d5437a86f906020cec3e6878d0e5e1b9c3ac87e5042a104c3e1861b06a60d542f540b7802a0b64149864f067a0cd40dd8d171a1e0a8c18986590cae19140ae8195198a05e451a8a55084e473a040c0930c9e347466382830b92170c696854501be496c10a4015810201dc17e808100ee071c00a841b261e21d432c8345010205cc049925300ee328c06e8c9700ca06ac19c8101192a03cc0a280b7036a32e421e929c816f01dc9298c9700ca024c327928102ea073c37187b90d6e02dc21e84ff1971040603b8ca119461964322864f0caa4c140828c9304e6490c128931d155e06d455c8a950b0e16340808cb885fb05cc65441c7996205ce0b9840900d6196432b807f24e602f417e4173820a4cf4921416f81e6051409c40158836020400a80771952102403791fa802b106c0378081002a03a4204807e802b106c148930f00de020492980770c9e32c464b8ca101260684032828502e632fc21f858b002a106465c8671064605bc5e1824d0b721edc3dd87bd0f9a1e3439586cb0d721bec05b823f038e004409c43238b1610fc142807724a6325c03281a10126193c1918a07016e05140688c95260a324a20cc097036a104200ac077261e32842c5843f050a494c64b80650342024c1488cb3083202dc35987df0de61d4c191816f049a08fc00a81d3081e327421092c319250c8e35b87b90e4e0a1403b81a1066e0c8c3388cb9036a4a8a0b9c1a101260a44987864f26c217249bd8172892701dc653441b9ab60202204c04d012e196432b934085fb066494042b580ca019c68d40ab8126019c03b82950b9232cc20c8433016e1ad43e686e7015608540e881d504963282055c2950c9e4dea040c0ab010201dc64c92a71a824bdc69d408181563534040930f0d864d846a5835108760a7c6a38d3f050a4a3c2e48d4f1aaa0f04034864f0342))))) (q (q (q (ReplayFast.packedGroup 6 0xb3a963c6c324220b2a962c649115949be3b4904b8eea1272358c6270d613d5e2ce926e9ea7412c7ab841d1ea5412e210842520954afe310863ca56f188c31e493589ce13b449a52b586a237c22f5c5eb0e7e11a2959c40723514aa627c868291f7169447d52a78b5a0c4c33f4fdf9fbe05e479e52a590f621c2951c2cd25431c5c3ed863490f7167443d529f812a006c04c802b041609d294cc095013209cc13685ab24814a5e3818712a49b0c2c04a8099056e493294ac6e726594a4e0bc8f34a52348d498a528f8a1e14ba7eecfdd02f23f7404a809902ee3ce247dc59f11f54a36203858ea50f101c26c5285896e4a0e22b846aa4fb49f408c811f104949f6403811d10a149de7e181791e6149ce22a84a708d549be287823924db101c2ca526188d64976166925b8e2e1dca676c0950052006c04b8ced02e5495e00d802b0409495604a80971fb605f47ac524f9a3e09d2926c5a904e5492e36587030a593f7604a8099012e3d6c0be8fdca49309d4920c01b0056082a47bc8f70b2148ce32686cca35b19348d65203a3f6480a3ccc2c123d1036601c807b0f320362911c69708d53d9e0be81771ecd361e6c386c2a41336e423452039fc205f47af51fb82ee05e479f51f18d260e7a8f1d00b20ce05ec7cf51d9852e079c10d51d3a70a47469318138a38f0a4471d51ad8b3e08e43f092d9060507b60f681ef0c1538ee0ef821a9c6f024c21e87509c6b08bc8764e3181ca097c9684e2b9f46010480747318e5e1cc491a87d323591fbe3f787ce9c5347043194e278a1e14ca711c421083a3d0268dcd1b073d38867a4814f1e61387699b84da9c3713542064e1784a2385a70cc0590259385e05086ad063538460d280fb02c5383614982bc924701244914e0b81320a640654e07882a3d1235fc3d308ce1afc03d4dff81e603ec79946bf8d7e04826fec5a925a137ee08892429bf3017401a4df78a3a37d6315860a9be709ec0e9824f047d37862218549074109ae1358dd781ca4b426ead2110e61374e286852e9b9b1154251846a9b9712342354dc988aa128c35a846b0eda1fd2098c6250c7904ae098801d0255371e3ad87b09b8b169c2ea4dbf8b4e199a1cac60d061e16a4333438b871600841ca4dbd8bfe199a6ddc359071936e639f86d29b6f047c2374db38b3635226d8c319060d164e2cf87e10df2164a6d7c6cb0e5216521adc6050a7a14ec02e835b071936b637c86fc9b531c7490893229b4b17a41664d9f811e02446a84d9d8f2214226ccc3832405365627584dc9b23023c0498d3708ae36263c08d878eda11aa6bfc5e9061135ee30a86349aef0a6419a4d7586f21b543b14d71824a12226b7c51b0a3200d26b5c2b127ad359e2e080ca928b1c1412c48f78e521b2a452c8a5128a167447b48a5928a192404780930122194c3f087230df216542f383091149358e32985d70c69357e32687e105824b641844d5ba68a18c26aac71b0f05354616083089a9f07841224d498126024469d4d47a68a18d26a0c63b0f021f4c31a4d3b8a1e165269bc45709bd34d6049843f0ea134c600e82049a5b0d5c1f191e49a57015c9344d2980b2082a693c6a70e851e5e03284990f2e47bc09f4d25808201940688d2502de49ec3524d2582fa028268fc60f0415347601f83bd0742346e66b807a9a3306c4085816c9a2f06ac09c40a581aa011421580a49a2b015c9684d0f87e6021a683c5c70ccd34161da83b08a4314843054d018cc6173267fc4e10ccd33ee04283f699f30d8c1b0860a99ef0244142928699eb0d741c64ced825a13840ca4ceb87ce0ec2673c45709b133761f58082838f071c12b4cd98c9a473a669c771199f00bc093433f867e199a665c039079e10ac663c07b198b1e640514cbf80a64b4265ec01d23bd32e614a82bc996f0bfc4cc4cb3850e4ac2658c0ed08a132be03681b7019532b602992689943039402a8ca099530bfc0d38162994f0c3c2d4827499470a4c0dd84109943099c9684c9f869a0e7a64ec05d071932660db806d0645325e38d842c992b0ba4171860a99271b043544bb1942604825b3c2c106052ae691a8a7b8e5e0cea51ad26b0429288e0c58666943b039c0c6926892e71834333494d8cc61752492c499027d248e2338120915306ec191489986ae021243ac301239121162a280848fe3015493447eda3ce08323f5c04f23bd1fa61a683a08fcf012c93442718e66194a136c2710cc609b23f2c67b09f91f8e8f585328fbf1d142f547dd8efa13623eac05501ce49a23e6c0e725a10d761ae835b0c151f2e34c86728f9301348ef47c78da61f0e3a785088f83040c99e81428f7f1ce436947bd8206050a3ddc6c30f73484498a47b782061ba23d9c14b0d6d1eb61da84ce8f574b0439242f380aa4b42175c2eb0bfa0bca375c6eb0741058604681608f53191c96447a181a24afa190c43b06411b8604886e08f3f01a49774797887a4a923cac08d0f9505be0cf816e8f1b01c4208478b833e4e2a3c2c435277d036604680d88ef7193496d477980ee47623b8c05904091d9e1ec91f080f7018c03d45978c92165a2c9c6490b25165632485948b2319242c8458f8c92163a26ec64b09b9136632584d882c7023c0b140a5811a029211fc091047d05960478164874701a41d143a180d20e82050c08d0141103e049840e873f) (ReplayFast.packedGroup 6 0xf0c8d053a184ca1dc29cfc7ef26750ee678c83b91e1d01fe03f85509ca73c742128e52a73b203c950d2a12645465623f9194a66f17741665189a3120f641ed9190a31346241ee918c9ff70f6c80d41d987863fea0ebc1d903ae1a322b6c3b5017601ac3d6856d266e4e662288e6aa66f15b43d683b500e201ac99b93211e254e5e1dd8f08a71f143c2cd852ea717145c29e48c391863b3299bc3b5017615b422887ad04d201ac9c593371e454e2e03587ad076a09a49dc8f0907763c9a3d0c08f0f414dde69a869a8adb15b43d683b5017601c49c5937707ba0f549c7826900e24ee49909170a71f11448c45377876a09a499b9376a7170ed413483bd07920f1c9c584cf23014e2e1e383c90ada1eb41da826901764ee422891a08adb1eb41da80bb0ada3fee1e4845120453d8e91a82d08adb01c40378ffb044e406a2b4c56d0bf215a240fc17d103d20de0be81771ec51eb641b83db07b21eb41da937784d201c426791909b7f183c6df53558c2a19ca41bc269106e4cde25e84a9122d20de03887ad00d620dc78a47ad84d201ac1e083c3077e1eb4795532b8c4e4cda959c06f00da17ec30482f49fab48d41654e4183f64c52649d3550c6d235645d8e3d02f2396245dc17d02ee390241bc3b504d2133a40fc0a31926048240dc07100d639c41e08e6684d3206c40f814b103e09a4918881b26f601bc0368023003222ec0a884c5025a3f5c1138fc6903f0314036806b103e13e4745481f84d248c440d937b00e201bc0358023003222ec0a284c50c4a04b47388e5d1cce3f542a69337265509a60629231103609a4038806f00da4e2c9bb84fd103e15ac2b686070cf60bd2411c07100da01ac74683c11d05207e0e5807100d6231c46a80790af60e6478c481b84d24e3c9bd84a104d2111c038806b103613141fb882710460da422a84690ed21df440f882b256620da9cac5a70a754e4e01f807b06f21b5434e539186160adc1a4538f8892207a9bac06d00d64dd29c6c5990ccd4e2e038806b2716464c1ed8f16a7170f0c1e08f2ca71316ac3334d1d869a3472774c21d043e3ba29c3d29705954e0e9c184ad097e239a9c1c81b0952209a9bbc0c526ed4e0636a8376a6ff01c4036806b1e523a2c2488f1684d309a49bdc62524294dde31084fc8cf33bdc0a68e7c84d3031413484fd0cf14dd69a18e6300da01ac9b8c1451cf94d0e0a581511f994cae0e588d4842b0854935813ea34f3a1c0a28e6aa32b008c00c812c8cf319e48ca806b234e4c8479251a780de01b40a5903b00da089c82b51958cf209a42628fd5818a13f40118019025a39be036806b1faa3a2c0a28e6e9fab01b40a581511fa9441e404910521ee152488348099012464c2a59194901315342a991a68cf304c413488430942006401286390cf20bdc40a820b10124cac418861b11a31f0c913467984d2210c31c84a1268619e49b888d0a6e716bc41b53718546210c038806f0b9215b4418861b1012489c9b7c33b1ddb1ccc3fd46798cf2234617b88149187087477646798cf2202618c880e8cf301c4037880906761cb48d992270cf2186c2d6856d1061202615388090b52173c2d686790f871f0c3fc48bb9036072c45d482f829605447e84269a57e230c17b82689007153472e42698c42193c30680bb11a2072c0e2880308a2206c06380bb00e201bc0138019268620bc87a90ff231a088c1de913522fe0af4132826926c3199c270838ca1eb01c403783c9044e43d2417c07100de01ac7898f271d8e15342c08831265620ba468c0bb1176205403c845100e201bc0358f131e4e23447635349844a3a8a468c54d0b02235499588d091874afc25084c526920fb417b93611185401e8038e61044e3fd29b0d3610396203c284864d0f221d3c36992350b324c540f981fb0a8620ba9b0c8c7102a220c9aec11d263a4d6e92d9322a69301c4035802300320fdc1b482f7025a4d24461c8230396230a9a4d349104e11549148468a69301b4035811d1fa2052c735534380de01ac9a19349269b41fc1138eaea69301bc0358221045a3b1a9a1c06f00d63c9c87f821f217d4d06111821f21294cde038806f0b7a15b299ac21f1e4d4cae038806f2653145c2b5532780de01b419582eaa64302ec228531d823a373298dd21f0c420cf431e524f8cbe493a98cc6a10e8e0f0c1cf800700f54c5e0d88142a4b30d341dc839e8df7012c37d4e1780a249623acc021004e00b401991af090d1b6e07a817b02c91aae314867e82c7103c2db86e70eb1001617f8251000a058c00180111c2d001636d86d926da1aac37080050141385e13d8e16a6270d9c30553118506085294ac05b071e0e4c23f83fa8df7038c04142a98126162c0ea82a90def08fc37d86f70b6d0aa615492950b6d4c361b39266a6131b2c394858ea38b4714982c7290f054c0637c870c94c74c044b4811d14c54c0608c811f13ad0a9603682a4a5fb1f443ce852ca5f7188490a52f78b7a189c33e52f38c2e18c2978c5a508594b962d092e4a5df02141fc52eb809a48fa930c50f0a59176e2ed85dd24c14ba6314832b0d014b961b7857d0a5932fe3318661032a32fc0c952e38a2e14ea6ddc53d0a7601746dd44318d961c6c21852dd89d6136296dc37f070e00d2967c05701614b3675e90e1077a438a965d0cb21ca162c87752c9822e)) (q (ReplayFast.packedGroup 6 0x484499b86329b7336e42365415843a155a61bc4eb09da30daa09c11f023a25c2962c4b7258950462898daea81f3d8c3e852dd838a2a3a90dc45725b9462622b92dd0c2a486a3b3d1890ecd5036275939ea81701741055409a3be0fdaa03c4eb18fd5016010820aa437486c31954038bda199aa00cd5103d64c523f7c7ef0c694ffe1cc8554a7fb144c2d78596a023031c01a500d84061502804d009202219c480653fb8fa64cea9efd21105994f5e36687d126754f1e2a68ae49b5f19246d753bb86321dea9d7c1c313514ea623793a3a4b60b429cdc29b0b9d4e661f38568a72f18843405319896612d42518be8a58b12cc25189b6a49f12ac4e94e2d8a0e38b288dc6490b36446a88ecda508d5446e2878daea11b191c83ec6151a8d3dbe9a286369dcb18646a34e2d8a0a38b2756c4ab1a8d058e21f8162800b09fc0024cf7834e33da280c5710a01389e32d924e9c1f036c98c4dfd87da4ef23cbc1ad0f2d355e142939a8643036c1904d4d8b364f7a6a5c44727450c8e04a83229a930f249cb4d3fa752383a69ec0e71bf9332e06a8cca8dc30a14370479f850e1e7a3cac0390f29287621993ae928b01049dd48f98b36389a0b7c06502dd21ce04780931a9a47e46a580911a7e4c3c69e8dc31aae17fc2fb887290f705c4018928124ce06cc00a4879818a01ac03885150c9e4e6427f85b890ef06d49eb486f8b4a21ea37ec64d258909ae0298a1c841b0834135808d012616a42d386fd040e3dd237ec5a70b5221da135c26b041a023404885a90b4e081c43b8f6e84d716a434786fd0f6a0a6c933835f0c92166404980910ad23524452420d84d6083443780e70b52024c04893c7223a141488d486f8dfa16a443785990b4e1924049808d012221e488e850511f121e696880550096007c3478245051e21dc049909b1d5a088c83e420d84d63b940739267006600842d489450b4e083443c4ee58b524b4448ac02124cd21e604885a710ee4244282908c90ef07ec0fb88768dfb1664046809110f2169c49d81fd04b21bf43be8914928b02fc3dac2450066499a135c599011e024c046809109ca09ac43c85a7127607f412c86fd0efa1374494426b89ca166404680910c924b54772826b03e6194c4a287b484d7024c048808d1f1a422c9fd826b223e012c1168ed8a7f70244049908b011a3e342d4910d27fa038c9fd53fd811a02440498f8d25a2012c9fdc2291db13b962d48ee5278f02fc1234ee58b521a3c96a85a71dca4fec10393c6a7f7023c04680931eca06d41478245004a10da9e3c08d01263dd49e3821d1f31435614d80ca9dcb1a3c968801f00960154122828f012643547728ead0446426a772c21d043e3b9286ad07d21aa08a47624d498a2636ba439c5530ade22923dac599011e024c2d485a710ee35243da874d09ba21ca43cc5a910f14fe6323864b126524560498915235224a29fbc4a308d14fd632686caa7e707f412c4dad822e0b4247cc6cb0e3610ba437c5a711ea16a42cc808d012221bc0fe88f904b236b46a453f186561aaa9f7c3130d554fb62ba81f90b46374a9e2c02f003a082a007d3c50002003c68d53eb8c560bc49f4c6070ad54f9e30482f0a4c7498c03d43a3869a0e8a9f2c0e7015d1f960dd87e4a623075498853e380b204ba9f0d15b22d2162c88b53df86e6389a9eec61f0c32187464753a387861eb28fbc62b0a2e15928c4d18923ed1d9e8c48f270ece3caa8c4d3a323114f6e72a8e8d1a4a39c29ecc11f1b914f5e0899242864701ac0718322a7ab0fcc37d47e781c61f9a9e9c51f00692b9630a8ae50ce54ebe1a7841d08191a3e0f3868e942b07dc0fd8a148d5316a415e4161869a10d42158045014a05843548137255a0e7a97ed23f22e700848f248238b4214b2280c6170a1a4bf431941d980da01ac0ec8501076a02ec8b9882308a23a1a411c1d9104545ce03683c307924ebc828481b88ae11a20ecd173076a133c0ec81450a02206c13453d188ae4f0a9e7c673236a18d29e6c2050a814f2e30893c98c1a131a9e3c08d01263e029e1c76b08d14f06231860a9ed305f40bb8f68a64309a441e4bb197621b228b9c501076a4c848b95175a2ce45642c59114a1eb06b424c813a8f5b45d41e783d5231914063d693af0a0201c487a918ca77f0c649cf47ad8a0a1eb29ddc17d01a2028a40fc04101a2207a9c1c605091114060358071076a4e0c78a84cf04d24c842828f1283b30ed405d845103b21404038806b277e4eec78253bfa72e3c3c1db8f26a7773c4c1e68f18a72f0f049cb539989ca0314036806b004e008c20c9267248612643bc89108a034e641ea83cf0a020ed4038932123194e6628081d900e24ebc8bad17107b645d27fdc5a725c5206e24c88268a030f241e183bd03b20ed405d845122fd076628083b50176009c00c8ffb071a11fc0ec806b076a009c00c838d08fe02ec40d9398a32b0a2c0b04ffb80e201ac9d79195202e3fec7335195a32a14029dcc71705a115b630c86348a0315b49d793b922e601c40358f130a023c529dcd3a300e246229dbd2390c654ec61e283d11e094ebe1da9320a7570f0c8ae53a587b2452a8b9c07100d64e8c8fb93a5077e3c9a707ce0f22e60f748ba4e0f87a60f548c84e01a752383c1e98e00a7530ef41e483c723014e96038806b23ee3caa9d1c3c70792) (q (ReplayFast.packedGroup 6 0x1874278845b1c3a19caa4cc4572931557e25584c113c530e625a8c38aabb03d49ac5305895613044be44dd8b1e4c1426e54e38c92538aa5ed4bd0a5d4f4e28e93d2a64b4c9424e555b8bd2136aaabc5a32aad5516aa2863aaab31dac94247ef8c2a1fba825d04b0f9d4e1e9c388f8aaaf07f4aa086c2aa1f1394a8755418eb6484416882cb022e179caa08488a383166c8e04d4189563502aaacbaf039627caaa9c5a30b362bf2aa8c1fd1ac5553e2de92f70b9e328c2e6528f8e6a1a928e0c63123824a3aaa6c7750f9d54d6a8c870c9a9b50846a64d5588b654d426d442d9aaa10b23eec7dd0f35552e30e845b09e23874913554989f24e5aaa3c4c925f555160ac81928e571cac3d15543896e0474a0dc6c323d21db4a0d554186d214caa9fc4eb09da2782a6cc4eb29b154f62d78ab2aa77143c2c853dfa7be1ea23a4c6490e9154e69c3928eaa6f192c3248c72aa6b530424e5533a60a163aa98c1fd258d54be2b98dd2aa5b072c4db53cd880e10b256bd3cd15ad54ae2ea832507ed54a667c80848a6b0dcc40d94210a69549e32491eb1a9954960c981952a47014c096471b93a21c6c4e155218a76547e02e8204a4df11549375517aa2e2f5425689b4a36b18d48da86749a8318646a0551d8b5a1394a38551b8d9a4a163c887f3250936766ce84d89427284c3a155198efa136aa8bc4a9097e274a914c01f005e04b2259c36d089212cc914881aa9231e043b6881aa50b18742769490a4bb047492e9284aa2b4b6c29d5513805e00cc2315473823a51caa88c6470c923242a87c5ad0cf954361b49394aa170474942550989ca1a02a83c5a727151c6e22b840709660db42248469085a1c6c3b755058b4e150aa33c5a728cd48169028634aa07540c2d2859d15bd540e606859f1599539622b91b6a9b7007c019838ca7a34f44a6d4df58c1e145c6fa54c58c9253126b1cd630e2e539416554dba9b616742cf8ad0a9ff15e4a7f550189d62abaa7fc58317b553f626089dea9f70a9c19d54f9a34214148d25319a63253ac4ee84ad187d53de8f28568a9eb050c1754431813a10c2a79c44929bd53c631d84e71b3953be2678482a9db261c2568ae6a9d7130425584bd136d53a64f384071389539e325864918fd358e3ed8d62a9cb178c2ee8d46a9c71f843be91b6a5e3185495147bf8f7e4bc257fcaff0b3a167c56d4aff95fe169461954e1895612f45f554df89ce36748d454dda9ba16742cf8ad8a9bb2bf42d28c30a2b345648a384251f41536e57785a5183950a622985e9285153662768b9ca9af101c92f54d5857e0b2aa69c5a712e553462fd847324294dbe9b78674a99f07dc16554cd842e532e8f2856aa993045c9515429a8521222a63d1e704095316323864b190152263259488a98713b4284453f8a2e14faa60c75d0f01528ea5185d70bc64a8aa5fd1c30fa2179c7ea54bd8bba4e1aa5dc5a10da552e6a5c8a3b039625b2a5cc1c5038626b2a5bc5a7283d52d694b8dd2a9672f0c0e28a90a963116c26c542f89d650baa57c2910b9d52b6315851f0c1552ae07285d0a95319842e654a788921422a52c6150c32317a504c1c314110d9e2d38366a947351c9efc6c30bba4f7aa50ca3d039625baa42c59b2909527e02e8059091152762d385cca93713ac92f46958d2a18ca714c59b1c524982a4cc45b187d497ea32925f2915525e22a8c5c8e9347ac93046e78dce1d22a4ac11d08d5524e08e9434a92319cc9108508a91f1c5c8d5548d8c2e351aa45c5af0c3619caa44c4572411521e2ce908ca83b0474a0e54858b3e2ac2a41c7d102323d8a237d25d08dd52062768672a8ff128497d53ff8a2616bc9ff547da52e0b429b2d3650ba951ee31582f0a8f318942649214a8eb51d43695477a8360b3aa3ac73f263951ce92e931ca8e3188433e53098b5a4c221b3c36724cd51be2d685cca89f185ca27546d888e16b42e8546b80aa02c2989d26706ca4c4a9dcd3b90ca551a6365872928c9519e0f9938aa79b166c9e64367806600841b354658a2616bc2c74d019a02173c1488af581da0af256bcaf50b46168456b4af595ea1694612546383fa35329e6c59f0b3a2b4a9cdc245051e4e6a1b3c36706b24f32a30c11f2839517e2558c3c885f111c21754578f461e9438b873f28ae0b3aa2ec11f096a5072a2dc57125e550762ed941ca8b3087419d54578bd211b2a2ac59d0b36309a910c5ad2441514e2ce859b14ad507ea0f9266a8a307ec6e9544f8ae218caa26c7150e2e1cfc32985e108d914062d08500a89718a43404da59b4a11b2a24c1c514cd511e250937aa8231674a085445976a07145414d8788aa361aa21c3730b424822a20c3f500a20feaa1fc59b0d9950f622b845518ad50ee324850f0b3650e68f5852ea86f1924287859b261150d6a078634a867187427887a8a75f4ebc51b5431838a25b2a17c4ed18ad3ab630c8eaca85b00c49334d838192360a6cec77f1b3950ae0188021025950a608b82cc987312ac61c4d3b8b3634eaa13c4a318c5509617c8d64a5af1924289861725ae505a0f5c1eb16cd508e3268798a4330c6499d921916cd508639f87a2a83f0d9c1ac853a83df07bc0f0853ca7df16b49f753fba7f61fd2912d2250ce9507631a911d8fa248d43b5911ca83717a423554198c8e4f5aa0bc7d10c654cde36686c30fa2) (ReplayFast.packedGroup 6 0x537413887fa8b2708e4ad583b3a6021642138c2710c8e2f045de8b1317162ebc11c85af080e164a155c4d705560eca93ac2c124e93e6e0fb95b88e1f1c3c5508aff1f364fd45804f9b95fe2a8496f8f9b1edd4fd65b693bf83ee1eea96fc1f71ac5325e61a8b6d03ee16945acc64d0f752a86325864d16b11c3e1aa85a70e1e3fec9c5836903e6191c55094dd2b3e1efeade87bf29ba2b2457e8ad9154a4fd42248407192d2a863238d7b0c2a1f4491a8aa1262a351c572c5a50b3e2cca550cd7b0fa248d498a8aa3290e2a62387c64706aa1c3c3fd959f29ba09c632382710c8e2da459a8b5703ee101ca2c470f8e1e0d542d38d7b0fa248d455095b715ca56bc2a18f8f83e64c52550cf8f154254049df470f8c8e0d541b4870f0ff6567ca6e86470f7f1efc138c27125bd1efe5b48b3516ae101c3df470f86d20d546bd87db0e661f4438c92350e1e2a8457295af06320ceca32d3152557093c5b34ae595ca519418c92aaa8cb5194553c4eb16592a867c793bf15420c6415484eb2b751c3e6bd87d70e1e2a9cadbd08d2b4316942cf8b88954f3e3c55347bf964a2cd422485a50f7d567e5898ab7171607dc98a85a50e2151962d29418955b08d45b34aa795522a9c55983df15591feead087faa8b351642cf87e10d861be49089465262a2d92a2ccb69063256e23fdcaa5156e2bec57e83190c36144c2d786750fe61fd43fd92350ebe1ccc98a94590aad4b7e18c94faa1173dd484d82512115443eacb85d2a11f026caee4f9b8b062b2a33bc5a70ced3e3eacf95b69eef3ddc8878f9b04a6427a59fcb3f0b5e2d027bbcf77049e09547c74f779eee094484752ab8c6e1f6c39994faa4eb0c641824fd3809e48fa38dc0b901860af2181c23906051a1e028923e8cef43c4acb85ce8bdf032493a44978b4e14f21aac30d066e375c2d3860f0e3613843338497049a0adcaea927f04e6080c1008015261e092c6e1942d247e0ffc8fc8d83255609e42f7924309ae0d5433b84fb088621cc96f86870e15125e2d384e11fa50aae10782ab04a2125a7e9c60f061a199c2ff95df1fa61502a90c1e104913f4e1868195033257243b841e38c0e078ca90471b9fa60c346eb85a70e360adc10095cd04e5579611c91be8e374c6438d55e3817e566a38dcfd31a6238647e98d3103e6375c0b98159248602f40d881dd08a2134473695e52bc62bfc50389df0e3627d2af2c99b140a261c11c9400abc7169c2e685ad2a7e4f3a698c02f1a61578602e853aabbf21e40ca8199012e5724082930700b60054aeec3590069576e25a94fe897b12d425e55d3a4ce14641ac85409fa73f4c2d3938b2b2e43c415985c29fa7169c2e68cb10b9d39b6ae98e6d02963f4aaecc00b0ea1575e079813aabab0adc13b55d3828a054474455d1871a146429e55cf856e09bcae6c3452b970a641254aa195422a7c27593fa847f162c11f55c9806600bc93895c7a4ce00529b4d36905e157163028540a9df1384a7755c3a35e53baae0c6010ccd56fe27584ed18b956f65788b5703d631faaddcaef0b5e2bb2ab3d3dd2acd56d614e821a9baf56d46eb85a72b760154102851b0a754d5e15085c2995303d465493571aad2a762768a9ca25344a458055b9ab7253eaadac0a71bae169cada85429e2b0eec78a55bb9bae5412a4cd13f22c219c48b25497a932525c62255b9a5221cbaadbc579158956d613390f083d708e40f555b38c564d8430555b189da2d3aad7c5830af22c82ad6c58b02c5300e2bc8c02a68307dca004edf9dbe3a949a0907a897b12f458c55ab83ee4c52ad4c2f12b4f043c30555a3817e02f419a45d1ab2e1742894cc9104722db26ebc0572252375cad1559f8b06567aad2c3c107b63bc2ad1d1292a7a3712ad0cac92b3f15ec57d53bfa77e4f3a9b0c2c726c155e603780c72af154f602b87cca77f54f49df8aa1954216bc5514ae995d22c029a7d0672b16444c9a7913eaa7b54f455a5597817e170a76fd5971dbd4d861648034a2534d8413380a70b4e43c622885d4a1b744a4781822321e13bae77590db045e3b2a775c225044e3baa89ccf2d2272088c88251b5853e086a154c61523690a2e14582a8ab3b03242e153cf8c2a4f3a9b0c05726c14e7e0db833495cb4cec57287d90e9e4e7c2844b6b8b3a2daaacdc4510ba14e7e3238615273e0c646ad93ad0892167459153ada75a2ccaacccb690b5e2d92acbc229043a3af29b0c30f0b4e183c29e85ff0a324d82acac3ed26f555c649884e71235268e4d19570ab273bec893822321d9564627091af006a048c242558fa62a2d12ac6c60905d9562e89f83392249545e18c8302a58b4b14a8b558993ea561e27389ea9dbf433c9a08ede801f01a4007558580b604b2ac1c7e503720baaac0cb3909e22ceaabfc1070212182aabec2c905d955d6aba90cf044e3b7a0f5d315063207aaabdc4eb1b3955e603680c5066a0baaa7ac2f929e955de30b8c6aaaeb08941178ebca7f74fec9aa5573814e09caab8d5711731268e4d184a5134612ec4d2545f896a517a4d1cb8f0962268aab8cba5094e26ba574cae91595130e25c84c313a555be25a8bdd095e30f2ab6c4572a3155ae57384a7130d55a61fd944123bd559e30d8c68aacb0be417555638a1e163aab0c62b0acd314e323864918a55466a8c87e0a64b187499286729c3b)))) (q (q (ReplayFast.packedGroup 6 0x4a840e5888280e3202403080c7026a214c250856d0f9e46cc3e892350c3218b4038806f00da132c267887909da1ad49e783130b5a0bd495986070ade20c445181c325424c5442d811703f6138449b8383091121e645a894b262a56ac0fd887f127e21961c188438b564b8a404c061018e04d442984a10ada1f4491a86190c5a031427e84cb099e202442188b50c9a0b0495093152b564a8c08b81f303f621fc432893f09c20e0c2d595c511fd2026250856d0f9e46cc30c807100de01b432384ed0d6a4f3c18985ad05ea0afc40488789127035c0b7803b24c521e6038806f00da43dc81d854f092a1a32429c135018e1284429811712361854950889290a7031427e95711cde209a09ac0c7026a245c134885311ce008c00c84c50259214e09a8827026a245c9ba82f70fff072c46341358ffe04d406284fd10a6580c737485384d213b442981cb11c1214e17b93748fff031c0118019025a1ffcb0184c511cd1ffe08b806100e201bc036826912ae187445793230e1a46cc35a8673062616b417a86070ade251ca45895083af072c46d4135907a413413440c7818e031427e807100de01b409a86470ffe18544298d7b0f9e46cc43c84ed0d6a4dfc8c7910120a6406414484951b4603cc0d581470272075c51a487990a6031c036806b1cda209a429c9030fff04d43ff885309da12b4990485380c2214a3ffc135018e031427e80610ffe214e90a89168fff01c403684ed04d24dfc8299019028e20f209ac0c7123601b40358843095a39b2063c061022e031c48d81350ffe48544ab47ff9236186495088b4826b12b442140c7818a13f406387ff26fe09a40368853026a414c0a5883c90a74dfc30e84ab00da414c08b814b27391ffe1348117122e224c48182c125e1031e08b80610ffe13b444982c125e2031a3ffc903018f4854b0140618c4a018448180c6826b12b441e406180c204d442982690ffe072c41e48538c4a04d431496028fff236c134862111c213b44634135ac1a04d222ec0f308ba12720dfd04502963be209ac135018a0184316806f00461fbc18994f4826b018431488e10396210a030c61311da5834314961100c2246c498884308b646c43e887cf246a1dd424e81452c150186b08960d11da0cdc3098061026a1ffc41386350fde4f3c3e887d9051a48d43a781c30a12214c0df81c908720c34269937910f20c7a09ad3730c561fbc9e7828d066e184c09a89210b5e249a09ad1b103861f3c3ba87d1246a116c6a0849d026a05149919358a6e718ac4189373279d584648188eca71b2b5c6a349038956130441348798c2617b443c864d264604744818d4709c24e32b07c2c106094a8e26092a291ff12241c188ff127e1684756560d8c5255c2b05d323116958262d09418a78f115424d4da38aa64f1a0e7c0d7039e368c03d5607877a45faab8d57109da13ac48848e783b2239a826c84309da209a476c625018d239e47384ed11d9031e82680c500de01ac063883d0c5213f4b01814b1d95031e06380c500e218ac314894709fa580c2e18808a4171384905504d818a01c4037806d0c5618a44a384fd2c0640ec826854d20ad58161c19394ac07255c2768916a3d747ac41156018c9a0b043465223a44618c2affc5a9056e173aafec7d12bf71dac90053838b564e0c2a055f98b4e57de1c192e2abeb07b412555f38ac246d26abc1a71aad383e0a28e0eaac7166cab1553b8b3654eaaf8c64f1b7d49862cd9260864706ec19153f58b564fd20b0c06502c14a76032929c9c1f067caeb4d1b879e00fc03d478b8296383c1e191ed0f16004c0018d1aabdf013c91555ed8a3a4792af5c6210cfa0a849cb55e9a3fe5612af3c04d010557762d395d1aa9e1ac2ae1c05b071956f616092a382324a8aaddc32f065a032a9b2d3650b9956e68058ef7028e410a157c27704ea0abc12555b780ae016c0b955af812e02540ca4f159a7e3c2c78a8f2aab3f025c04a8172ab37038c96855798a320e0429d5577aba2150a808c0c32021559e0a881451cf5538630385f905dd5246945869ca8b31854ab353dd8abe182a9e8c7d127a2540a6ebc62b0ad50d561878198838f118492140279bae0d540e3830f004e516417c93dd0402080c2708ced2af2570aa2cc35528b20be4abc5459838e0c3c0138ced0b4e375c270838127ea0e2401a812303314fd628d82010a793e7e98783210acd07be0f7824a864316fc1254027838e169ca2c938b0402080c28b8ffb06aa375c6dd830f247e0be4268838d06ae009c016854529c24fd498c82b91ad6114488991571f3e45748a68ef703361d9c2108321179e08ec58b5459838e375ca488201061e169c9fa82b905625162a48c30f29215386697824b017e0a6ca705501a5aa0052a70c4510ba552462d387bf290f146c24b545988a2170c2e653f584e6092c05f829b2b354f762d3827504ee1504158851b04954dc69ee9576a437430c795821f22051efe13a82770562092a387c4ed0f8d09c6a48921a838f09c47fd85a7271607cc387835506d25314a7594dd2b3e1efc0e352258632489498a42df85be182a9a1c23904ad325e2bc8b7695d3429c7d18253222d09c6387827115d2538464b5301817a17bc878427186aa09c4a75870ea5bf4d0c9b88e62838f2f145808b6d22520a9c0fb81c72b551fee2c18f6e84e3) (q (ReplayFast.packedGroup 6 0x25c49c8949114e48c446b821b041607ec98a8e911d423a7c91a82ff044a29ea27ac3910186030427a8949129e229c918833511ae0c64061801b0056086c1058ebf04423a9a27ac391120615342ba80c3018200ac49e8943114248c419a88d30632086c75f4413a6923a7a206c0971d26069404d8ec506a210ec016801b0932135427a8789255a0e7c1da83bb071e3b021d3c0fb0f2d0e461d383911172393c48180c3018210349188334881b026c49789531232126478f840711f90e4672780c109fa0e421d3ce4f2ae10e4645c809b0132025c1c88e951db239e476d84d508190e461d38390881b18ac16c863d125d0e9e060802902850e462a2890301360254016801b012e39cc71f8e8b1d0a135422081a906a2104c143827b1d1e39ec6fe840d0eaa1d5c95686d9074e0e8436d848d076a0eec72b8e891d0211fc1c84dfd81363a1404a8e3f08421724743441381363a141a880971ce6110426a80951c7e15140458dfd0826103476994be9bfb06a422081691d0e1d543ab92ad0db20e9c1d086db091a0eec72b8e891bfa3a02769c62301363a1404a8e3f005a006c2128e81071e48f41c948b99c9e22e477e416980d203540b44e7fa55a0e8245cc6230c7a48c473f88b91da6204c0e588869da7006c015820b0132025c18c8ed311a522e600d802b0416026404b894311723b4e0fd8ed29cff006c015820b01323b5404a8e4b1d4e094c06180b90052006c110822b1d7e3b8416d82bd0d5239fc13a8d25061e049c7324efd812e0264459893d003600ac10581fb1de73a9c769ce9105fe3a82727ce4f0d6100160d381790009393e72792bf12a6026c04c8ed31de616f42c58efc9da3025406880dd1c91393e2de82d70ad1391e7238ea104aa3b42481c09b0132025c7888ed71d32393cab389530b16524478d867b120624baab8c0c109fd559e04b8e9901323b5c78082ff1165393e04b8e99012a393c06180b900360264015923104163aacab3826d0d5209d4187817903f62162ab3c71b04563b8aa84c575127952fe47e94bd880e24baa48c95b018213f478b84ed1231503e2bf81fb281e4cea9efc5a912e54e76270830d2be14dfe324859d0d99423e2bf908ea01b16ac1c4900ca6f3039493452b984be4ae29bac79d1fab3f542f38530907b168441e5373a74e159a9acc1fb18954c9e2f382caa643054c30689e90c2212d44e94cd799ae15ba98fd345289d43ce2d190f2a5e31a9c4a252b38a1a492a68dc0db1a351d262cd8748a50f13044ec5263823a29a292cc44f0ba9484e08e8a00a40f16fc2e7519faa7e56228c7c62b05e913762ce840709b9461e0fd933ea27b169ca4e90190b9d4406053827699ff18441878cfea1fb0ccc0a150fb86ca499a87bc2ed05e206dcad48142a1e707f441e50dd82be1dea847c1fb1079422e2d5853ca10b2acc5dd8239161d230e82988c31d69414e8298223043e428a829d08504524372826c2c3059940ee3308663032934a60ef8d28a03351c4651921e9fd713ac9aa4fe3864a150a7ebc61909ce481a7e5c6610cca09ca7b0c04b2b350d66ae38359002938a630a8e288fbb115c28783731046101c3ee4f5d80b6120a7acd20108aa484a737c45b250d368e27084889a1f197c32e8192927f05f449f4cc782fa05dc7ac4ad5a27a153486f4ad38bf6563214dc29b04952b3e1b78822959b2b3487d91850aa6467a566cacd21e6152487e4acd8a9a152c8c34a3f82ee05f47b0494b92963d0a4a3c9471e6d28d608f8890936347944b2c0210105255e7a481791fd525460bc8fe2929705e47f2494782f23f6a49fc1771eb924de1118f82926300f403d46798cf2055c0a59042924f086c16e81e8827703ec09d4925a3ce34a2490c0fb02c9246e1868194922f07b412249039e2e135478841cf833e052c0e748ff82963f5a476c35108760e82473c03900f5231e00e88c691c30184ab38e6091b7191c9ef48cd8122023c7ad48c780620e3a45ac0eb1a1d22be027820b040a228e2d5853a910725ac0e58a3890ff0134096487186be0212436c86d039607144b2486d934a070c51946e78dce26c40e18a3e8dcf072c0e289708b6f1b9c2db485b888a10e4284418f8b52063a41ec83d297e18ca40acacf10b62b6443688710af215fc2c18ad515a62aec7fd85a706d20e0cae88acd102a2b6a43cc4330899216e9188aa9039625e2429c5172a0e3fec923805d2996085c102483d8bb252f2279c6170b5e19ca269c4f309a51fde39387f690630c2c98f482b80ba423a413c23504a6422a40ac4a52bfa35ea407c4d520b9202664385a118611ffe01d80f502ee035c0b2949100f51afe0d6848f2bad1af622092588adf10ec1a8839e84d30f849a941d987a6109466341d780761afa038c1ad124901860a8814b1f95011e02388270ffe0184993807080c301c403080c503ae0cac27c868083af0be4023882700e209a427281cb25d2231a09ad32324b63732063c3132a11011e06284f9008d01b60fd85a10f75011e03892e9008e01b427381cb119901b602384e71055011e0ec807100da01ac13480c7107a12ac30c856d25d21f443e78815101e48d43ba81cd25424c540e2845d008e04d4265846502421af4056927b0d4201ec0b78e8a826b01bc9bf821f2201031e1348071018e4ba40eb40c7895a18649748e6f022e) (ReplayFast.packedGroup 6 0x1b32419c3c3076e3c3a410c0e9011120660748086900f36ec1c54803a9a21322400c05b020604b2349c01b00561a4a313c59d29c508c628b85bd0c4e08c42b2442f885e174a3dcc4b509562412258c93512250af622a84a508d505767b48956800b00a400d800502ea049c0ae82bd0386001215ec82d1042101c41d415d8136025404b815d0f7205f47b24005800a025404b8801096205cc45c81170dfa200c40982c1057a47a2401c00509822002258c80709622152400c005012a025c400880302e6215c42f884f0c9616746b1948d03e6541c42e4803800a00a400d8117024e22e44014801812a025c40081731172045c0028803857a528a400c0050afe21623dcc09b012a025c0ae8fe68f5b0464a51475785824972376c0950132329a349c2052a0d0af647d886f1029001600282bd10c62104676830d0396237a15ec0050386210211dc4070b3a54cc26c42319ff6169c13485cc800b00140168231010908de113822f1fe908c6016800523ca48c4311923d0462232c40c88c526ba221a118c095012e006c014812d02e60714403885510a24d7442341698bfa181c2b2406187921eb2002c00500ee030c05c80950052006c04c802b012e08c49188625044e08b4030823725321aa44b982750c7a48541058ced024e05a4994823b057a1a4c93e8ff3128e0bfc4038ff902960b647e34693844e189491880b90186018411b92990c7a01dc676801b0052049c11686a912e648540158099012a09d41058169057a4ca411d8097098a1d5c41b815f079223a215ec09724aa3f6c0a8880682d3006c0148ced024e1284061809b012a022c015809704360b6c16b854523ee3fec2e4836908f649f415e86930dda3ccc7f38fe11fd23f947e1843b06a206ac14281688ddb1a4c17f86ec8d2702647ee86931f911bb604a91fb1f9e1a4e0a58806857b4ea44484237a46202e406182bd045a08bc031809b012a022c00d80990056025c10286ed212a426c82c90991ee2421c10d82db05ae10ec1a883c9019e1514816909707420694142869280c308b411786252462030c05c801b013200ac04b863d046e018415e82050dda416484382d705fe425a030c6250c7a08bc113830f100209943dc801b0052049c04a80971096206408c894705b60182400c01b0052049c1168095012e1ee4425881902324a4c7ec47b9a42a08b498a87150e7e1ee44038079109a131442a931d10a11ee600d8029024e485404a8097106e0f240e0881d098a20a493e8dcd104908de11b830f110e204c0e08846846f08b41178063018602e404d80950116006c04c802b012e0af410286ed20b242647b8908721360b6c16b843b06a2033c01c902d212e22b40d280fb10d20a1411b8df08e03030427c46ed818602e400d802b057a08142e1c227045e08b483c4231916608c4926800512a608b411785c2862f10ec95a423191be08c44a98005045e089c03180c30172026c04a808b013200ac37688b311720af443e8239219244348858f852212086c1e4843b06a2033c18b83150a8a4aba376c953000a08bc18988b311be23f42ce8cd8846322cc002822d045e08c22e1c87d09b7167c9a187b90e010e4622d84da8463218c11881c511bd08c64a982310b3e493443e423192a6193492695e510f90016061802b0722001410d85c3129222841c880050462170c4a489530056030c10d809b0f56089447e94bd1d89170e2d392310c4a103490a823b0b860254014801b0056025c0b988b90ee204b423f85428d17153478d4231800a030c05c82312462189420682bd047622e42e1c5c310ba235c0e088328b87006c01481270056030c10d88030eae0254014801b012e48f40968173100649f4428813510a908ee37e88a7115a204c2bd8889247a225c448888d0b3a51d2118c8b304620be44a982a3000a08c446f80c30dda08ec4a4857b100200ac10d80970b86438c832822105fe2ae498a45c38186026c04a808b012e15242a68f7f21ca4174877843b05fe17242e18ad521ce19ec06a842121d606a434548b9861e33b2401c095012e22ec4018836914302e404a80970f9205cc43188370a9a49540bb89468ddb00144a4802b0186086c05c80950132025c45087c91fba05cc4314231800a25244a9802b0186086c05c801b01324934459887d0472477c45040058722006c0159507040a0e44a8381f323ee145c6eb80050546103410888b904621bb491a9315116522e6a83826523ee17247fd85171bae18ac2a2809b012a022c01680290036026404b863d05ae0b54ae38df529a233b4096927d1cca38f472f8e671cd2396473581a7050a10ec1a88168800b103431580c3018202540148099012e169c7fd95070b7a07cc92b924d04e60cd432c830f117218f437482d51da237d4a6880049173030c0608335012a22cc4ad88df10c60c649dd81791c95001693e8e651cc238f472f80051cb1228676b854d1d7120de41b894a8f573b8c2a68eba8f13391c3c48e43049e39223c4c25104a63a8a3abc85d0af621323aac5fd27d11b6e79a85291e810e46206839089eb1aa42e6440d8172006c8ef439189ea0e4448186db2a1215242a686690186025400d80990056025c95f821b04163a7c75c8e931c8a3b3c0e98253081a3afc6ab87ab0dc1103633482d90cf639dc2068eca8db7030c00d80990056))) (q (ReplayFast.packedGroup 6 0x66c1e484990882003c3c5828d04fe3d1c7a788bb8b923cea335c6db1c7a22ec7a184430cd522ee07d86db1c7a19ac21c843f1e8e3d141af819b1c7a474c7a083e123c919ae07d808f033619aa36dce3d050e0a0479c8f3b1a5e08b479a43a394223cfa0a6c27f1e7603b49d3403781d20a4410d91df1e623d340108037009e014436d814d1e823d347a383cd01d2021c1d183eb1e8610d41a68ab90e861b541bc92670dd50e8e6668f46829b01447a0854501d23d3445a8f4907a2053404383e91e86124445d91ef074508561f4896523a90036005800d04290a2e21f828a99b7067c66d4cdf821a569a66dcf3103420b9c79f4cd99e8e33561f58ccd8a0e3d22664c0051e9902ae03580aa995705d40b64ca7834209fc3a84ca581220a149584adb86ba37e256acf3d05b63cc255cc3a11bc215142a68f4f1e6e0bec8da40e181c20edc3b281da94f73cd41158f3a94cb03a479d822b1e99298e16d8f3c8def0a1c37b4a1185ae3cf24b5c2251e99255e8ec8f388e130f044ab870914223cf41128f3705ae3cfc0d080e105020ab4126843500d24ab4958809112d528461128f3d1e6e0b5c19c8f3e92d71a3c79c470987821c2495689579bc20d2c1a8894fa4ce3d124a5cf4d128708841928f34927f36a4b07493da9f63754a6748a18c92228249cc5a30b422b6a49bc93f1fbd24d606b92e69263060c33349059732047c51e4903a826277a461c8c30232047450848c392f6047c4ae48a18c9619345aa48899c464052375c6eb203a10947a346eb885610747a245f39eee4d3a13ac34d1bc1006600c82b711861bac44482b70be6006432f82b9056216a4450801f0096086c13a83210b99222602789048be717cc00c82b9056e222445083e722e522262e486eb003217c42f682b905620adc2b2821b003e22822f9c5f3056e2224308887f12052416307827c91af57cc2b0803301091bae00c82b711861bac2f982b9056e1d8446b89038c1a0be419289351bc6240c6b248d7a6c6235c45a8de90a0a377a46bc60d05f122ee0cf84910279222600c82b7118521e601083ae8dd717b42fa82f10c1a0adc17c440f81e64a7200cc0190c1a0adc17c822d1bd9036606780d88727014c0974025804a1132052c41d03b6162c012c7631b6a103a00cc0d7111200642f98611056e093437580a50726336c012879502ea05f49f18d028727097445d860f0c2201741c9479f80b604ba00cc0190dd70adc13380a58c1a509200cc2b7003200fc2f980a519c633241e7825d004a22ec03d86a30dea076c9338cde83b7107443c40a58be60adc12688890c1a509401f8611004a01ec3ca869d02ea05f435393e3014a3422012c61102a2386449a401983b622242e485f30be217b415882b70b52093400c85450ace15940378905004a0ea41f386eb1ada381496181df1a3e055c66d80590f2a05f468146eb8336018c01f86eb04be099c6ae8d811af20a1c8fc81571ae64ddc03d46eb8c1a1bac0ef8d1f00b2499c17c89351bc6376c66a8151007e05f40ec46eb818201bc039865f0c2209346bc82751992055c0f38795006a05d4095805e804b183c8f280330042082c6b6824b1b02183c3088d5d050e47e46b9834f0b162fe45ee837302c5006603182b1003201bc8e3821b23b200cc0e88d5d0b9236041438091049a499c4828d730336162c21f92f48033076c44485c905620adc49892c304ba22ec3758937004a006468f46eb875e235c7048e391b4e3704709834d08861e7c2a986ea91af183c30688d7180215fc5fb49378b9222240ed893104ba0adc15892c31176018c1269267120a066c49b8e091c7233a470f8da7007e109421f9194926f24dc1138daa926f24dc1138d93199a36146cd8287069e1094ad6493780c6235c2a583e71b4233346c28d9b02ae239c143937683b7172430785f10bda1844158838b07c215940ed821b281624c66be82271ab1076e3078611003e076a482c60f0cbe0ae42d48d6b086e025492445f38c1a0adc17c89050be6040c690814b0be6040c69081051a86183c9e28d65120a035c498869b24f61eca498c889126117ce01180290bda17d430685f305720ac415b82f9126e04548dc80ca926f183415b82f90c1e4f146b289350216183c3088d0f03f6298a49ac60d05f233f2481c9032641241600e82b9056e2282481c60f0c1a184425184ab26b1235e46b854b0a9a385246bcdab0a92365a450d1df11851abe357844c9113235c4508889076a183c308838b1c05235e1da88d385721142450c60d056e0be445083d51bd9228615b88a11187183417c8ca4917700cc0108e2691430ed440c4889876a22241e683cf103232ea444c3b50c1e18441c583b51c120f6c40c8caa90df004c1cf486990d2429c876821f1df521a6434822704423a92434d07b045a3af242fc96b023a2992428c85110be39241128e4490bf089c1178f7c90a33e7449b8e54909b55d4ac947ab846e1eac9ed884d04462142426c84d1f051eae3d58227045e40dc6928f7c8f571eac1128e771a4a39123d5c8e10f5639240be896a90bb078c1034859916a104a42bc0e708a1215622b8d8909b108de80382371ce2088c7ff48519f3a3494820484d9a4a40f211bc237044a3972209c8c3109a170c209484f81d6579a426c8c3045608b41108eba9097168455d48418b42) (q (ReplayFast.packedGroup 6 0xde03583f12b21003e1868344801b013466e400b8016444412990a2801709541289092800f24543e6400389324082000c215017e02e46718001042a02e40528e3d001e284479f827f029a0a5c79d40018002085405f80b919c608540528e3d00063cd400580071e86029471e84391e9e158416e4007814a10d42218f47001a3d3a001c1df042a02fc0528e3d04361e1410a80bf001e03b44a18f471e9e10d42b08f42800300dc79b8a111e7e085405d80a51c7a001c01b8f37082202440498f391e8a079c0008f4110563cd4001800b9e8e03b41148f3a800708540528447000603ba000c411001600041478f310356085406680a51c7a00f479d80ed1e8e0f3c0a591d100f510461478f310356085406680a51c7a018c3a892b10dbe4a6c20880030f0910461478f31035608540528e3d000e003c7a380ed1e761ecc19c8f33195624d21b2c1df15b5000e05280031c7900de0528036842b085401ec0a50079085679d8f4d000a029471e800f044e4e9c79b40e183d2086a052c00f00d63d3400280a51e9e038438480e1014a08547a740e1886e15142088f43014a3d3c7a6800500d6001c6618cc101d203ac79d8f47086a0f043678f370abe08ac79a8f3d009e077c16a803515722b6c1a583651e820e847a292ad01c11b3e7a680bf000a333221bcf4d000a10dc79b86cf017e3332367cf4d086e02947a7800500d6003c3678709a3c23cea367c96b1e6d1aee02891de886f02947a7829f236a38ec00f8f3514ca477a17dc04f266508567a6800500d6003c065829f05f502967a6800500d6001c21b85450a96152479b8f4323b23ce410a8f4701be10e43678f35009e077c71d8035017e0d2c1ab835f0d763d047a283b501491b3e5328f4d086e15142a48f43042a3d1c66a86bb90f2020a10ac0eb042910de21b8f3712d6252c79d44378d9e22942088f4308863d3421b8f47248a3d041dd834d07421d2c0758069000a003c8ec8f39050e336c35d80dd274e3cea367c4111e9a16b4002806b000e15a4367804f03be00d428e862b0ac91b3e2d684110ad23d3421b8f4701d6001400793a714f510de2088f431e9a1c2479d88190a0e3d242088f431e9a1c2479d83c101be0fc47a083a3255a1d9421b81db1e8910467a6800500d6001c2088f3b044a08ac79b8f35009e077c01a835706c622ba208cf4d000a003c07493a712963cda1d1c435076e1fa216ec085005a3d3416e800f274e03b414bcf4700073cf416d82d71e62000c79f428f800e1faa038c3c91bc100be0d18e36801b38f4017800d117500be664800f108a008e14a8410801b01bc1118f36800f00c40038f43001a10ec4a7400d801a3d2c00784f8801b003479b8023053a298c79881ad000e3d0c24c83a301e22b5497080910d9d008e0068f370046037479d829115a9008e79f80071e8603c45318f3100e24a6c0068f37035a126403283a325c2329479c8297005d00364b58f3b000e3d0c4b28f4f0aa6008c5318f31035a12641d180f115aa00349704023800e3d0c5318f3101e20a3c79c802300e125964b58f3b14c63cc40d680071e8612641d180f1052a2b54970802f805e02444b248458f0a38f2367d30f1e71001e01891e50d9e38f44228f370f0a00bc0078007052233a2422c0370d9f0fa466c400794c63cc403283a301e200c4003829505220a4c1478f4f1e6e3cfc79c81ab0122211495880df1e8e47941f38f4d0a964c4493283e90d9e38f47108d16804749ac988400794c63cc41d180f1004600a400780cb0f1a02ac0668f471c7a052c0cf8139253a47b400086a1000d33a64a18f4f0ac2086a422d2ed108a4c4201ec03d1c79298e6748a631e760a4479b894b006f00dc71e4a6392d6298c79b4ce399c63cda674ca631e6e00a4671cf4d199b003c11282271e7602ac71e4ad5804600a400780cd019525961258f388ac715742b1860a827f04fc8f7856e8747259413c802f04963ce414283a29573156c9ee49659e6e0a0c79c827912af00bc12549438872110c21f8f471e863d1404d878c8f0b3cec01ec22f1e99000e0d5806501be052c001803d0d361a7c3a0927b0272002c00989431e9e235c7a184350f0a32942a28956807b037c003c07b07b63d32001c1ab00ca037c0008007000600f409c8f350da24a6c8e3874b0a8a1e147a185611e9e250e21c828d25611fae0078142886f3d047a1834d086a01a404d83b501be003c3f58f4f128601ac07480ab274e10dc1498f371e723cfc2a981a11cfe32924a1c44707ed1fae223800f052a1b6e05583f685bf0b2408782de8cd7035c0ab807a847f0a1c11f43a581d6021a01bc2271e99003e0078f37006e38f47a683a512863cea1d2cf4d001e0bee1128f36806f3d3400782271e6d003e56a80371c7a052c00740c58da21d2c1d24037818a02f410b81331e9a00dc79d822b0fd63cd2062c0bd01920bec10d400f9e9a3cf416d82d71e6238f406b8f3f033603147a7866b045a3cd48e389650a8a3d0c1e4800f1e9606d47998dff0f66474c36891ed1e821d2c350807b000e0e8421d8e068cd70b7471e40c59c7a031416ec22f1e75031671e80d70cd63ccc0da8f4b088a1b6c79f819b018a03040318cc3198208b479a8f3d03be003c8e382dd05aa3d0c2ae860b02262b6c7a0938523a6576434d49658192158471d400f81ae) (ReplayFast.packedGroup 6 0x9f6027827c9da74f8c3cf854080ab01541054d5f8b42357a768c09921a914c628681fb0a613b2e27584e717d53b1699c86308c77139c22d863b093a056409981bc9d834d8c17a4ebb8a0653e21a1c1b7068617ba753d25302e53a96a7584ad13813a8e048808d1f1539a62d58e6927ea4b6a74fd4eb13d212fc5f44e918bfa181c2b34e8faaa62bdc2cf8c869d1707ec720857529692b3e2b9850d159d3a2627291cc8a6315d42984dfd8aea37f2743c30b061e5282731d2150942398a742c6170af218ca740c579149138de2758e3694cb13ac5324e7f9c12130a73ec09504d939ee15083349cd339a429d4903a826240c08c8a6a9cf316846644e738afe160c5ba4e699ade080c2a14e65a7ea54525a2c15f2a6a4c8a532c15f14c928b6516811f1689398e9ad928293bb277408c926293bb277408f896e9cc304549e94e5f8c9a3dba72cc1fb1725395e1608e5583f637f23ccc11f0f31393e25a8b289c97181c16495149c93417c82d82231d29391e4eb859b13b539162cd8c329c872e542d78b969c7f518450f4a3196fe51845184e3d9452047c5a0428585120a14865429d85f20a72517c1cb145d38e692d82ce9c6f0c643f741ed8bfa17d430186092be905c630385fd0c0618240f68f9e822304440b84e3588b613c424d4e278c32116c27386312a9a126a179c4e708920bca711d5bf1905105e27084168fff06743ff4e218c3a5202419c3c11065387e2cf93429c3715fc8c345c38b86414a145c28b0d6129861118e348be317c453042aba4fe0aaa473c09527691afe06788e6831f0adc0c7414982921afa35ec48d0d79385633494589bbf18b46ef4ddb8b52376a427c3f3109d233604688cc9c13039c6954e078bfe17dc2b286550b9a0fa432784f70b720f9c281858c80d701acaf74e038b52573a0b0c3b702c137fe16495a8855f0c2c1574dfd8b3654e26fcc5a12a4d32a60d38ca89be31964aef45358b4214d26f4c5a327e50a2e995954e80cf019c1454ddf8c2a4dc26edc30b2ba9370616394ac9b770d5c1b0848897eb2f842768bf49b6b081c10581e11f9536ae1f084509b530164915413b834a04ea6d0c06503564cb26cdc1b31c1509d61dd82748b7717ec9f341af835e19c42dd4a618bf2181c2ff8a609b2f049409193d29b2715c45ff49f58da652243a689f509b1177e3ce92e50b42177c366472b88a61814a86846887bf1cac1ef48d189da23426c4c5a919fd361610d91c70a3614f26c0c2bb1ae7169c92c4d6d8b7a4fc26b2c5a9056e315caea489987fa22641fd4d59870a121a0f8c21703e1350e22d922e9a4b187418c81f51dda489a690d04b0c61345e0af95189a1f046c9114d098c1e4e22681c31328950d96185836499fb513c91987d099f3166c2d18ab499d3027c8de825a99c718a417690fd05e1337628f824a89870a6c13644af895e130a66dd47d1ba5336631286b10b7a4afc16b8566853b0bbc178829d01c1335681c814b1d79333622d841f0852136490e920083d307a48da4cc983f614ba226c435089914be36586530e061c5c993852e99874ce46bd4cc1814a159a2b6c4ab0ad932fe25182148d6b0c6435a4cab838e05ca62cd20f001d315e103820b0b524d7a61fc4550c32488a56ac67b26ad1e2e21a878a9523054c49147ff82a21ffa53dc60705920b1c96d939494cb48ec3f987190efe556c1824a639e1210847834a5f9ea64122504ccf923c9217e42f811f0232276217dc25d05f527d620e84230f8d075e07a81d68ff710f470d47ad832a014c0c9431781260c5a296c6c30bbe14b23c0c5a10b3a322220bc4170f02070c4f544178f021fec20b87810f5a282426281c313851eb63d6878114be070c4fa4a6199f20eba4fac4a113ea467c501845b1cde53049174a5f8f5a1e0423d86610386112497189f5233e27f41b782f28f5b1eb43c044178f02105c3d6c1c3140d105e3c087ad0ff6467c4fa841713d51eb63fd859d09421eb2527c57f17f91fee0e189d08f0353145488781150e143c52f8a81080e19842508a7708b6139ca6f922104751e065308a9314be2a0420386610ff6293cafb8a77151a116c27385130f0208ea3fdca611526297c2ce84a10ff5298652f8a81080e12842628a4f29e629da508c5a50b422baa4b5cc1f0b4a2bc2422c1fb108a0b423c0c4ab0c32116c8d484e70f021f4c3ae86310a92126a4b2c4b51ab5253e2d48cbe929713dc0dd86b0928707ec16092d2926b16842cd8c1c9227244c49a89430a0a4d324a1d083044e3aca49ac22d04423b2c2828ec69227244c8628505217d244e4898935043e141488249358a0a3cb2489d33521fd24462d482b70ba9208e1b988229177177c8e14879a94a186430b891118b2244c43c95dd18ad21e630c908f0b36316a422d2970a6120ae08c91e88fd716a42ea47e98062008409347b3823a0464530470989821c223c2c4b5250d002e0058f9d1ef6093c7c943418cc60d02384c4ad096e30fa367c4ed18b110b621689dd094627a22afc0d723a510de0da84f8829f56e40a78fcd02aa39f20a7c14f0292398a216c4b5249d10462fd860905dd0d9615b834085e71674203842d1cdd01be037836485bb16ac2a04297894a0852147c4e1090a0fb46d1421588aa0dcc234414da48a0c942ea40bb8c9655b2052c6070bf20bb201ec0e505e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39cc2bf85830a8d293e2c18a4e9ebb00642f74f57a5d6124a7a6cf5d09093b9656b86cc9d4b185427592049ca736a42444e39895613044f54dd58376032a6b8c4e10c122f541c28d709a97048c6d44d0f89e218648d9877526aa152471a4ce98b4a33a2644d3151baa07d25fcc12517ad2fde10b8dd68e631cc419d4bed8c8e19246444a0d8652032a38fc455023e38e4235471d89da12ac9e746138976343a2b8c31310610c2633085ce835b12ec7a6413d827a48c40d64305a5ee0c064a584f8835b06b41808f6503f6184c3dd43019606072c4c54297a5ee1c0414541ad8a8e2dd209ec3050602293409e8ac9164a2fec5e881ad180a0b0411c82970612057c5f9430197da0c0214bc50f0b461c7438f875b03221ca42998de9084a165209ec305164a2fec14b864f1eca36245f98a4d17a2168409e8be8860b0c14309830506023d9419586b117da15c436687d11d3e070ca2d89bc8ae30c04425832b0d62292c5068a491d4a15c430b8e5323812fb69f8832b052e184432784e1061a341c007484b865620c2182c84b06092f2e308920a860b2c7c180830515860b045fc8bcb0472352c18986b117ee50442038bec860b0b0414b864f1eca0c2c15b8d8917da291c0af87e125b20c14189834486030c0477289c09e6f184c425c84b17953cce7b28ead17c93b9618089bb211e16844d9430183860c02768c2392a753a262d686ab0d730c4c5b34301945e193c14b8d890d720c047728ac28d733a7c14b8f330c9e36247b286cd0fa23b4435c8e8916f51ae68d886b89e67072c5ba4ee58b4a2f2a768cf65164a3b9458d4e53949a13044af4d3b847234ea43bc8771da1298e5318e53083a10ac7284ed1a4e21a02744cf650f76072c0fe89769cd3015c1c74193a4a6064a0d6c1fd159104fe0d680f3027d1a5e98e86970ad9399630c93469cc303940574e4b8aea5142023c0471e6d355e0238d569c17011c7684daf808e39826d4c0471b51366e0238e689b2f011c7324d93808e392a6b7c0471b2d35ae0238d9a94f7011c53d4d67808e4f4a62cc04718b12b6e0238ada8047011c0114d5b808e56ca651c0471add300602395dc97e3011c80c4be1808e44f25edc0472b752f660238d6697af011cac84bd5808e4d825e3c04725b52c760238e0a9633011c6b548a9808e22a2560c047194523a6023920e8197011c0654035808e00d2472c047235d21d62d4828a909716745fc47dd899219ba3cdc4a324111e0e08f81348d73554455f462fa7ca52ac05746138b42166c5e74547839626ea14cc24b05360a6433f43018b46212a14bc297162e2f2c5e7859b1eca1b0c9088e40852f0a5c2a38bd717b22f741808e89080e1e6ca384547808e0a5c2a383730c2618bc4748bf10d722fbc33795d10d6212842d4831315821e0c23485e923591e0e3b7870328c51ae63178bf106e615d43a4462f86e616847c14613963a3e4c591454797da115c2a392f709ca47345fc454797da115c5fb8bf90a26151c74494708a8f101c2ce8f6526110a5e14b8bc717962f445e7859b1f0a15fc6ad430188b62f5214bcf6506022fb45eb8bf30b421b0c3b6829717c10c0658c88750b420c045ee88e517be101c2878daf04722af47ce85a905162f6a180c30125ee139422b83730b423d942a384070c5e1364475878305161ca42d48f571591151e602956f29110c0622b8f650c261ae46028c010a1e101c2d08daf286e189c180854723911e6e2d694368d7316847b2862f1b25184e22b83730b423d947cf84070a1e1f749308f3309ca1e6c38185ad0cfa1df437c861329ca165418086b89f3f3d949598bfe9e67101c7994f9d9eca4c7a43acb191eca2f645fd845717f216742038627239a139497b8bf70c2e144c43a94109ed3011c31486ab194619f258ccb1f164a2c7458c83730b423da4a444f93880e0dcc22b92fb0942206c3b787690e521df4ab1951d09b13e1630c8bc88c5f143c203845706e648243a48627223618bc43a4f7d86260c126adcf651efa356a7c1d47f29113df62528bc89ef7185c9a34f71a30645e426a906e9d4b07f452348239046508410a4e9f9d4a3a7a7b4cb1b094a2c627b2c64d0c922c8a356c64b2395010e021825303a6028435686e09c9b085cab04cdf99be050a531ca631c993d4e2eb85e124453d3e2d08f409e9b04749504f4b8b3a4a3206cd15901b23e827a4c32b05e93d1e2d58cfe9e8b0c3c1374f438b3a4d1a7a0c64b0d853cfe28688449e7b168428691ea9e7711fcac24ec984523b2209ec4e7027920ce4198f272c0e46326a5cbf9235a2b0a419cd4b10663c626dcd44d059a178c2f48db89e7313842454d998bf217ec2628d989e6f1844abf84791b513cd628d81df0a793cce9308dc72ac53cc60bc817700013c7e0be8fa29e37485c2e74efd8a0e468a248c439088a10fc8cb413d88b6345a062c491018a04f2776c08d01263d9276dcfa102f241a209fc499027d355e8d78488885b1c242164725834e355c17f87252516059a76cc2ff16253b5e233804906f522be027820b0a2e22ba730c6051cc1297e7a98a5f1db63d5213ec04f23be02fc71d827d03be3b5c2ad88ae9daf3b6402791df017e3b5c71d4edb8856413a76cc04f23be02fc71d827d03be1574457427d84fa14e40a64ed783be47dc10540c58886031276ac04f0415) (ReplayFast.packedGroup 6 0x23a42df8f1a837b00140d5c07f1061058e0b182b7061616a400f8d6501ce43c20cbc30b1ac9058e15b95ff061616a41908054822318b426740d98b920d12062c4c1095615fc4f1407f86520c9c7ef406786660cc47ef405f80fe0aaa026c05f0b7a13dc316854700ce017c2de85bf0b5a0be43088005018a0c4c06c804d0222085c17083350366058c472838528820fdc2508475080a0aa40b986e682c700147e48ab90bde124c2028325032d0446026862d00be16fc06285bd05f24e7c9f5404d800a18ac2a380670c5a017c2df80d9018a0c4c2de85ad05f20ea446b95a3195e0bc42dd8d7117aa013425082a90dcd036606283130c5a151c033805f0b7a3e7c2df82f90c2218ac2a28005088e113c2e48fdf195e066c0d992d509d24fac10b855b05c2036430588e5070a044425083f308ea4b7c8cf9204822353147cf85ad07f2101445784c315ae1f846a391b30cea38e206ccddd1bd637646a283a71a450316002854700ce18b402f80d905f2031446b82170b7a16b408888e508220e14a20925307ee128423a8405169205cc7ed86e6822318ac2a380670c5a017c06c80c505f2235c2ad85bd1f3e16b408882ef0c06058c250863516921f443e7877f0eea3f6c0d5863b0afe31da0d5cde702d3001458c87ea82c7184400283f528820df46ad41118c220b9455c865706b2124c3e0848881b300142a3805f0b7e3f7c2e2862b0c5a019c17c92d5002a03641778411037a184408884e112620a3a06cc05f0a8e4b5400a85c9018a085c033832111ae16f47cf85ad0c220014099925305ca2ae422988e501b2128431a8b490f9e1dd424e8fdb233e072c7d040d9870a53142d6862d05f20fe4202804f098617cc56b8e390fc246cc76d9354818b18b42a3806700be16f47cf85ad05f21844315800505da0bac56982bf0eaa05c409994c5072e0ea45ea8385018a0134250863516921f443e792350eea127c7ed8417285101361c2804d07f903161c285c907ce3d34243826b1f96045c56b91e880bf017c7ee86b109ee017e316854700ce4bdc7cf82f90c5603641898169018a174c151805f0aca3f3425086350fb61ccc0d587ef09da0cec7e1405f8c5a00142e9854700ce0be40b482e1042e08647038611075215742b1851d09ea0e1400280ab1632239c1fe820708ea017a062c0d90a8e019c31682f925ee05a417082e704320c4c7cf862b000a3f7c0cd81b309d2159430280c509420fcc1f6855f022e149c8228ef9228e41a40df81628a4f5314a1a92a11a8e149ca178b608abf128496f8489233e1fbc20b40c583360ed42a2855f267a19e48cf9045229e459c06291608abf18146ac8dae89d30fa41f383e10cf2467c8228ef9228e058c83441698c56159c2b48e910c0a0bc40db8143020605a427485d282d34e641f0848681b318b42a392f71f3e0be43158cc101b205a42b28fcd298a12846a385990b9905a631682f91982086406c85d309ea05a228ec61111ca356a0b4c0050c56151c033862d05f2381c66080d90752157497b82190ba63e7c30880ab1632239c66f820705de0afc5ea838507fa017c25094c881b318b417c8cc1042e08642a3806725ee0ed43158005088e3f7c5fc81690aca0bbc302851d0282499c1258035070a340406c86e71f3e157a06cc005028200d425080d9009b01342434bf9a5ee18b42a3800505f2330410c8fdf042e019c1da862b07520fa41f383e123f24c3c5fc8de301b20bbc08881bc81b300149298141006a38e406c90091db6445477c914122ea41a40aa8cb69db713048cf40d99c72531408b80531db60934260919f01b23be276dcad70d8648441688a151db61304a9f4bf997f23ce2660c62b198113d605e84f49fbf113c0654fc99f92174a7edc4ed279d157e902857f285d13ee3c08c2883570cec7d0406780ce13942a3862b0c5a00147ed842d099613ec30382e505aa0b8482186b109fa02f40da9067011e03ec2af915d2ad20b5406f82e1227e0b9482181ab0752235c5ea916508720a3494e8679028a0134805455fa27e410c0d586b10abe15942d685c9279e562c7d0455fa0860fa41f08ef70cf2157c8a244fb8c5a019c7ee862b0d6213ea7edc0670c5a3f6c7eec1bb09f13f6e35884fd037255927ecc33101953f3e58c84c29f3b4a541fb4b499f3a3f0c15483190afe2d227e6c55d0ab60feca2091fd0ba5019e31684cb05f2019c216915d0a0a45826f3d4c52719379633185ce9bc75264373416381f6157a033d2f71f3e18b421686350fa21dac26582f922c2151c22783b50c5600140338fcd04324c3c065911302c6172446b9125229a378c17282e1208644fc24c83391f85378e316842d09960be46f38de322c2182c22991bb20ce379c6f19313233e455ca4a84d5188f30dc62341639bca15148b28565050e47e41f09157228a162c1a781630846351a7e6c62b0ace375c2e483e91099019e2a286070a3a499c8ab843d00ce4c3c2ae855b222645348b282870b1616dc47640678c56151417682f121d2494c0db8c9920ce13a46bb91650352449403391129f9349e455c8fc78cb617527cfc6151f3d3f0e2bf8b9e9f4315fc5dc4f9f8c323e762bf8c649f0b2b042e64f839e6e1b3227dc2f905de06e427d4e738ad257b42b3405584de01541394d0189c2049424480570332198c1878d008a8f)) (q (ReplayFast.packedGroup 6 0x2ffc2cf8ac4822355e430780050a7618142ff85f91ca503169fa8e7f0a8501fe0028bc7194614ea01ec111009a169c3078005018a06ac01e83832c0a55e430285ff0bf2352c6d1403d807a06ac0f9807f1bbe0a3c31686350fa248d426582f909ee0abc8b0958f2926467a03fc0c5022200141548911056e01fc00742a9809a04446c0862d099600f46ef828f035607cc92383a7088e0aa21d3c0852ad10abe1478ddf0c6a1f643a794c5055e18d43e8876b246a1f3c6618d47059617a41d38429165a2cac6878b30874f11a459f8564855f142475284ed19862d1a154d4c51a8e2bfc661920515ca2a720d5c0c5007a18b40268111000a29ec2d3860f0a8614f41c186050bfe17e43db930d051e13dc0d5829d05f2132c081810b2016419c8b09157233e135408e8c468357169c3db853d0a3617e40028a7b0f8200149b2807f05ea050462c40c5807a044402685a70c5a00140d583832c0a55e4a8286050bfe17e428d82af074e121c24484a1082e1f0406282f9014a0c4c0db82a9028616b469885cd06b30c241588fde818b06ac088804d0706581430285a70c5a00f4abc95050bfe17e415783a7090e122420b84a103e603142a3883126ca111c8468cc31d4a2b9454f42af800a29ec3078797053906ae01e862d009a044400284cb06b2360415787f10356156caff82b7061632641a2455ba4a618b4265828f025605742bc855b211a2a320d5c03d0c5a132c1ac8111000a16340d589108b1b00f431684cb06b20abc0268111051e491c3cb85f9272a0da42c64359851e18b41ac42af809a169c088854306d2521c01e828f1b0234ac157858c8f83086c8da94ae8f6f169c0028543290e2f1a3cbc00514f6169c1c6813f00fe0cf46e2428f896a12ac14746978a36086c052458d9bbe18d43e8876b298a351ca818db70af2156a147c579187503166c0800514f6169c29d85f90a360d940628327195d00f602681110b4e4b8c31595070be6145cafc800514f6183c316858d007a0be42498df521ee132c216806f2afe043c27b814f233e458201ec5a725c60e1ca8395f9000a29ec6c0828f0652003c418803d040a34c470c8f351d4e463a2c6c04d0222169c971862b2a0e17ccafc862d0256163417c84cb085a1b9c26184f72a7e45822c6c04d0222169cafc862d000a29ec6c0828f065220c421685a725c60dfcae38df51b0234acafc812b070e541c31582051e6a4ca48c783e31a3205742c6897114d61a5c53b458d88a657e42d392e306d2163231dc4ab1671086631585bf0432159a2f9c3e504fa4ca22ddc4b52a0516366bd908d0fa24f0ca8145659af64f3c3e893c3186d157e0e288828ab7285c2d28a588a4f169c094d395193a14f2088c1290c5a013401381110b06325c2bc81c514910fe626183a78206049c02c84f485cf06cc73d42e58fe209ca088c12905ca18b402680270b4e04441fc82e7074e0b64418855b0c0a346429387b70a6e121a293c615009a150c27a92cf020653ac31a815d0b061f3c5218a491a1e29121d3c04d0b4e127c208860f19de149c30286070bf2146ca758547074d149e02685a7093e4e5429e838929d6151c736883119a50b9e026862d004e04a4208811107f2157c9c885a7093e0b942ad86070bf2146c06282e70a4e34c44344527809a146c2fc86070bfe169c307800509ea2b6c293455b8b4e14f4698855b0285157e2d3849f0cf10fe6088804d0b4e127c094841105ca18b4013931907f2151c0958e6d1062156c0a1801d1a6255da2adc6d726c90fe69c883f929b6547c1fc91ff29b60134316802702521044088855b0b4e14f430385f9018a0ca40a143f9809a18b40138129082204442ad85a70a76541430385f90a360314194939107f1156e2d3849f0256053a1c6c005071a4e5402e8bd507ea0bd21c6c5a70c0e0e322a3c313067a4cbc1544527809a169c27a939103c614ec28d80c50626160c2bc8bef1492299459043658c0e0d9227ac0050a8614f41c48ca285df181c17744e98c1e00146518adb2729130e77b81512015127e7e986870a8510462bc858313790316176821b236a0acc06243f99a62050a1fac5a71e6a46d4aff8204874f0bd449391b50566173a1c6c51b05ea46d48e385ce86cb17e409f435985f204ac805857910bd0bbe0f1853c827f0bc409f82ee86830a4449342e58b06300a09fcf352b6904a6316804d0b4e00143158ffb2a0e145c02e84cf29d604a4abc94cb042e09f42c6851c825318b402685a7004e3feca8394eb099e0d0402e85170c56201c1c6835b23fe48fc1ab81290b1a4ca48fb8df50b5a0b5417286e7229a455c77b900b20864f3c1e4813e86833feca83805d0a2e18ac2a285a7000a0d04abc94cb042e09f428e803509ee10541ac855101e216e48f282e70a2a1e5c20c43419ff6541c02e862b0b4e0e341ad84c726320d5c994827d0b1a37d417082d506ca078a19ad20d2afd0aae18c9432841316742039468837b16b435541638b42166c615404d809a15fc2bc8b5b190a19340b1859d1d5a06f20dfc033004208220dec57918c1058e2bc8c22818b0d042e7404d809a058c15586d7037a03120b1c04d055606fc0b18ad71ada293ca6294eb20f90c8615d85d485570134488804d018b2b5c6b694c51f3e03146a3428f800a23a490380ca837f001403f80051fbe) (q (ReplayFast.packedGroup 6 0x23fa1ebc3d917f20f741e883d71e110ee678a8d3f27620ee24a8c83711aa0ef4444ca3f12a20002375c6eb1112404a1eccbf907b20f4c1e58f2687b33c3c1ec917e97f32fe460183cd079e3caa601cf2307aa46825ffc1451d192ff62d3851b0a812d6e5ad8bfe8a9b2ff475e44bf9d3e53ac25f454b9806152c2a691529807438c2a490ee8d171a2c76185491d9d2ffe8a693ab1ded2ff687183c321cd2fe68c0917b07b63c2a5facbf51dd23ac4111909e97eb436476490808d17152c3454befa0f63dfc12990ca8a6b276c4fc89f10a6a27325b0c03d22c520ce7658bf480c3018441943b99a7e0ee25a4cc6318ea13c4645404d809a2d2225fc4bf095227a25adcb5b1dea0efc7784b5b878e4e925a4cefb22be0f0c8a84b3f93d2070c53a4b2189ee37aa178d5b505e121de230887695b7139c5954ad396de4ffc5c34ac79bee359c6ad42e58c2e18541724ac58c2e18645d04aa9a4ea2a8e0bb93228a5b18cc3e887d30f3a14b254ec5e508d92a662d4929e8ddb1bb458c9101019529ae2ce8b2e94cb167454c4a598b3a3dba527d37f17092916324943e948713b4a5349798b3e16744bc4a178b3616744e44a0f8df64bac0cc4971824a048c65149478b3a2aa24a1cb0704722aaa498c64f1b1123de1cc911891d3167450748e795ca2a8a022c0cf008922ee30e8e34915f12ac71341718bea05c20ebc5d703ad217e2558fd68f17035c3c5455b88f2156a413c51f1c99205632b8df0900f04f45fe47ef811e3bb23f5c64d1a2d15fe32488f6862f01a418b41d98afe250a01bc051006d011602281d88f6f0c2c701416181aa05823cbc2911b09075e32888ba82ab05540eb463b81ba329a04ec09d104d12ee25d81c5275d12ee51b81cb12d1129631d84a509762642398d18323260ef479646dba2de3c0c1de916c8d9f10b48b146ab807a22847b74699853615a2341c60b06ba11e4ae1467b828e4152309c4cb22c5178601e864d0bae17843248a291682184c4cc4635870654122e3c1b9036e1a022c1c5a9000a2c645ec85ce865f02f4197894f001e06d42e386828643113c19044f5906e1534222ccc7128d104627586ce87f32f1c9ca438d896a314a172c4b5189d0abe25a94fc835f11140d7429d99f252145da428f86e62e320f1c2e504dd04fe5ed9356822357c4013406b80d643c2058c0b11576167456340b18b3e16945e7406b81ce09ca030c0611a923c141e68f12809b569477a83c9229500f6035803d009a02c41c180050b4e300453d95052af20214a958067051d02c6035803d0c9e013400280b1022216ac101957917aa362409f41ab8a2e0014abc853b2996085c1544111816200f402685a700d618b469881e3027e169c314864f0c1e00149ce84e105f204440378ce2827f001401e804d1802104403585a72af23f4c314862d099e53ac0d582f907f204fa0d5c005180218a419592e923e60e32058c06b007a193c026860f0c5a001415785a7092e06ac27a86050c0e146c8da80b11b120a740a0816916320312058c04d00d60abc2d384f50c5a183c01e84970c0e181428d81ab236a0a740a0810324a654141c49579000a133ca758bd70b0613e40588e8125d20be48f1458d8c9a19245514527861e3422274cf610331118e0f98d6287eb34c4923820508c6479a1d3c6291d824ba21adc0c919bd0a3e0028c010c52193c307952906621a041fa84e903720a947ef86db1ae501ae01e804d0b4e0cc40028c01051e07cc035805d06b60e9c27483130666019c2ea8169054602ac44c84a10e6216346b144e98c1e193c3148537000a29ec305833118021a041fa810f26c50fd671d82f4874f001453d8c0107ea1a5a1adc28f00d601740268537007a169c0d58005180218a4327860f0c5a0d6ca6d8cf5040a0e9c3408333192a0b4c5ec816901d6131c33c8410874f00f4035804d051e001460083a729b6169c3e084f9007a01342d381ab0c5a0be4ac1406b807a01342d38331000a3004314864f0c1e18b49ca86070a3654a43e0806b0d2e13a419980670db61752274c635272901ae026803d051e169c0d583a700d619ec29341ab800a17347b485ce80d700f41478005009a3004a7f95db074e169c1ad8527066618a433e8bd9066207bc9ca85f10c5a131c0358d3102d22c6407580e71e2a09cc18794611d0101ae002803d009a30049ca85f10a32181c327860f0c52479c274806b04063c540d586988a4f001401e804d18024e54198862d0c6906ae2bc81aa874f001460085a70c52193c307832b25d20d6c8f387c1074e149c4189246874f181c76088311a610a3e01e862d009a00146008331092e169c28d87c1051e181c34b863500ce175419980cb01d2013401e8005180218b41d34697866218a46c0832b25d216c4065463585f21a5a147c04d007a001460095052bb6169c316957723fe015c31a90fd000a00f40268c01092e146c31486ab0d0206e42c1828f0d3216942ce8fcf158d1a667b2948d1e6518d62d380051802125c28d87c10c0e1814307829c8b1b568440a859d15690a76314864f1e920a72198c3310b821aaa154c3810551159634c8e208ab70424ac2451d806614722a3c5ab1b2d14760188021248e16ac03f43a789962262157c5170c56001429e853f0caa0e241c094cd0a390aa628b83890a390a3e2bc8bcc8357) (ReplayFast.packedGroup 6 0x53ac316800f05f200f415942bd8c6e4f4435541ed857a0d1c0f6800f007a17820f6c2bd03da0d1e31a94ea83db16641a386290c9e0af4007860f0c5a18d419884cf0ba218bc17c95d322ae161c88981ed0496476428d90f68bc318dc6a394b88ba31674a5c4347857a18d4a7582bd0c6a003c01e8ddf0ba20d1ca6293470bc230bc5e98399115e30822f0c59d2965174601e8ddf0c621f643a787cf0eea46cc3eb87270fa21c6491a82bd0c6a003ca0c85e10b3a292c2e887850f6e0e6445d88008bc318bc38385e10d6a4ecc710462f8c5e2e222e8ca430ba120060e28a7c8bc317845548a528f6f1f4438c923515122aa45b1478594e62aa42f047078b3a2b4c2e8462f838a296a1b2d5a1128e2ad21a3cba705cb071453b42bd857a0e3401e834706ca0b921c6c64d0c922d021b2c4ab1812167461e4347807a0d1c172864d0c9238f464a4347857a003c01e8346857b12d415e431b8c9a19245a642bd807a0c6c1b286190c621f443b582bd1ede19343248e3c86cb397c1b2431b863616ac01e838d0c6e1f443e7876b0c5e186422a920106d215042859600868f0d1ca24859d038a2942317c62f0b3a5174529462f9ab229ca2f0cb2b0b3a2d322e8cba30b3a2e022ddcb410b3a2ca229fc4552c010e361b28c3f1c7a167471f43659ab228821a3ca310b3a28ec6ac8b96863700f431684cb085a0c6c3c2812b0c924d2c686431baa060c6ca0e8d5912c10c6e2ce85a5283a2612172d3470c32185c5388d4b1875029617285bb071a4d1a007d507001e18d405242ad8c0a25c46d140a586ca0294186800f068e0ab419e8ced0b4e3604a829487063634545e381031d4d0d1e052800f0b4e125c6c09505290e1f0430385f91a2a0bd44008ea6855b00f431684cb085a169ca4387c1226e440c10e90c2814b003c052853f07064e2c2cc82ad0656531428b908b143200f41a340a5801e18d415685d1067a0c9c007803d0b4e34ac15b81ef0149174600785a72a0a521c2ea87c107de104a156c00f0c6a0ab4268c62d08590d1e15785bb28310ab6156938b0b32178450c42ad801e0ab497486290b4e125c6c094870662181c3e082f503720a92156c00f007a34ac6ed82ac814b04ac57480a4857716bc2898592814b230c807400fa9d618b4052830d1aca003c15b80a5068e003c314832b0b4e541ca4382bb0f82541424b8d152bd2181c75382f4868f02943168026814b541c05241f1aafe3b4a052c00f056e07c4007803d0c1e169c15d8087068e193c1959505092e1e5c052833f08f6486a1a3c03d05590ace2679162855b5314156861514c907c600782b72a0a536c0f882b3007a1342159c32b27e246d41a341f1a3fe536c007833d007a0acc10d81f109a353146ef82ad8c621f4491a8f6f055a13421a3c0a5092d07c668b8607092d003ea83800e81ff0b1c0f8400f8c5a003c6b380ff06161c1c2d5830b04ee1edc00f8bfd24d238242e840ff81fe18bc195834682bb183c6de853c81ff003c307862d0b4e03fc317864f066218a49748c77099e13e48fa81b9015e021c7bb8bf502ba249c10d847917f91c1e19583448c5f169c07f803d0c5a18bc38340ff848e03fcaf14707899e377c7bb94c5268e134647488e72b7a206a156d5ab11cd05760ae8e6d12b9003e156862d004e0cac00742ad86ca0ab2175d57d26c60baa1b2d4870f6d0c6e1b2853c855b169c31684d1066e521c12482ad259e150a156c12b007a3ddc46180011fde400480281d304f6034c15687072582324c18d4d71943e04644c64d67861a359243bc5fb10ed0b7627082dd12e24e0a6b2c4e10c6a0442695cd811a5654126acc11f0bb644743184a19807a3dba474c8e91431352e08f93369a9303a413b4d478fa2351632486cc95ff06d40654ae585b20052525ca4b038a2de2317c0af2b2e18ba532caff1edd206e4bc8984897312e440d48e791ce2b945324d018c52340269fc06107ee04f23c2c7851edd14861ae85209a43186469047859ef61e12691cb35080e2d5a68bc6291d82512a687d30529d934261998fd89a030ccc0a082f499df1014192827299c73f7c44c4cd3984e31d42038c8690bf217c20f91a8998f2e2c5e08407175d14868f3852099872d0c2518b4e998308e48d692a70afd1bb62d486ec901351544044cb783f250e2657d4271895329e1b98f3c993b13042558990992f31b42518c50992b00f432686491ea62d02645d03502963ad21fccca307f132161cc89c098fb373462e4c5998b2321a417c82f234d083e07f820f0cfd31de94081b3036a1a0256dcadb165931ae0a38000988f052c7e24a5f86ba4f02367c4cb0d9d24e649c8a5e97ff16843294a63839626ba52fcc290b4a2be251eca11183126be4d781c314791a6698786988dd71bac531814714bd25be623896e87b30f645ff8e708db71b6c6358eff079245aa635c3d507763c0262ccb5f04722bda629d59916d91f2e32387ca86db314c1b68c4a91f723ec952436d86da0dc46134c5386de0dc46074c4f90fa08e44594c47838a26ba61bc1c5133d26ae2af89aa9857139c63b47b98f72243425189189407280c4f28dc913b110462088c7d09ce31aa601d5bf1c46139c6374bf989ce305a51fd13521fe087485f4767875a1d9a1d5c19d033e0eac92984188cf7409c33d8f2a91ff135479043d982a2)))) (q (q (ReplayFast.packedGroup 6 0xd3c21287fb251e028a617c6050c0e04525fac5a91e892fae32795288477116c11d4be989ca512a5f3c01f199d2f960488cb297c710847d14bc983f62bda5b8c4cf2c0a132a57bc1f715ed2c6e0f980a48d2b4aac34a4abf8ca6523c9a349b7a46a1dac617400f801e54b45b88bc917ca2f9c28993f10b5a0cac58d859310622afa2c9c59f0b2515e60f9818e801f2c6c5f589b717d22fd45f18bc917ca15e499f81f3001d30be16685e929290ece2cf823907664c8a615c2a709b530263e881f325212f265e48be317eb2f9c2cd8f650d8648447208b1a9793145c5fa8abf211607cc5e48b1b16b216745f34bf5849a214a4dbd231136e072c5b844db83ee136a5f8c7170e462aa256ec203040200d2563c62505f1206e2768d24857b17e430382bd29c11efe3df881b1e320894761481b845e088c87c47bfa2663b8c11390d28f6f436c3db822f044e43423dbcee1044a3afa383c41d03b60d3c6ba46f780d2024c21d92b08c2706640ca810510fd18060e581fb03ee2ac2296c1c3110511e62f992e2856707dc56e41d3807a00de3158036832f017402b87be806f148c053830f03a600dc0c782b700ba315c6c4840506a500de01b80a7032e074c1b486370fa21e74930852d0b422e240e589cc83a7029c18785a9006e138430895c10911065e49884a11e720da471c8e29068d029e29182b2806f00dc187830d0c5a0be4291820717e100de09286110a4618b40cb8479014e0be401b8bf51b82082c20a8545214e074c0b887b683a745a48ad843f222e4f840e990f30ded00de3168523032e11e405382f90c2204942708def1b82341c1058707024a477c91f80b9006d029e09181250c22184c2df80a6832f1384291862d032e120c300881b031e3624103481b89c2120c22f8601024a184417c881b042e56bc5eb4197832e1384ad74197824a065c316852308ea184c17c8bf50246184456382bf0942045c91c863697eb381c7ab46138c26063a0cbc611024a048c23a85230c5a16fc05382f90b7a16fc29181970d562fc60fd90a68e0f3bec8538229224d065e23a84e12b5e048c09286111ade2f5401a8d5b042e571c9cf947a814f063c92082070e0e1aac0cb95c7014e2832569cad3285e31925e9c03d27ad2d8e25184ed08aa388499287f30ed605149394b4183ee4ee259fc1f316b12bce0dc8cde889b0edc226486fa4f61d0424c844110de43d2574d51323cd2b4ea178c2a951328241dc4a2f8b922fc24d7d1f508a125262d488f7880a352404348e5817e11422afc8e107b208dc1178225028a39da261c1c3145d0ebe25f84cf075e130c4b743af897e133c2af87e9075e45322afc9af167e072c642855e890b23946ab83f10909206e2fd881a89ff438c22090ea8963030432784ff0136025c2dc8779096123ae0168085000a02644a4891911d623dc539cc4f12a529c604c93e112a5290e3e58a4294db0e0c156853a927324e467f4a659e623d9c7f44a57ab6a46d490f462f89d618ba529c605201a23923fbc4ed0fed08ee273823a8e3f07dc38f4a518a2608ea525c59f058208e48d693ef0b21290e6489129191e28ee289857e90a718ac42947f78c3a522c3fb93fe84a7094c8854a318be20eb429d4a219956368a50cc21b2a2603824c3c3690fc52006315880092e34b647444947827a2df249cc4f70b7123a63f48dba91a3070c54748c3930e070c50d48bb89f24ba241cc64d0c92266240dc6050c1243da1efc36f07be2b3a387c6470e1d17ae22a861f0bd520069b5947a8f6f572c98782ec8f0b026473e472787da458a383c6ab1b5117de2fb94028d5700cca0246318b4632da317c4ed14d912e61b884b88c2757fc10345d9831e02942ec8613170a071452b46138c261764052803d0c5e18649a385e30c922a0c95189f88c5f02940c785d90c2618bc0e28a6e8c5f00f45cf8e650c922ed2309c59d014a063c2ec944488db0dcc23645d9a11e17640c7859b0c5d14ae08f82d10a5636922ecc5a1211d14b629685d90bae492a2f0c09f080e3ee22e8d3370bae178c9db45b38c9e2f2a164c2c91a0103fe28f80fe8b0f366491e42098c9208220d5d5f7035503162d580c4835f0a340d7455f866e157a1d3c32b074d15c630e88d086fb139475d42dd858e364a01bc37d006d0af61a082f4835b4c1c0cc418f807a06b4425818e835b0af40c780a51ada2b5ca9b93470ca6177430b8717299e2bca0c7c03d031e02940d6908f0f0239120d6cc2917da1e040d641ed83f62d620d6ce6518c9063e0c7933b0fa21e74b0485b2831f07b40c7858703da16a415b933b0f9e46cc0528c3905ba18545a889ed035a31020c7c1ed014a063c11a85712832168470d8d71281d15c699d87d10e321744512857116cd174699d87d10e3248d42e893231aa2046441c45d1838626522d9ce1b03f64e3c5994587856e063c6ed8d89261e1014260c5b309ad0d1e25584c113cd0b767f5946d1d4907b60f682bd814a0ace56b908e83db02940f6893915f207dc6b184ab18c907b6052803d15ae5062052d507001f07b415980a5061e003c1c18ced05b9003e316842d001e00f431682f90c25029615986352a0a02941598369001e00f4a4382bd0942125c2d383870f820d1c38d841307de37121a3c6070662328c68080cb1ae603a467140a586d200f405282bc8567) (ReplayFast.packedGroup 6 0x11fc870824521ce119400980ed0696438c006866d1d7a43941e7803f1a3610741a7835a869711fc870847d048a439c1db834a86b74e0434e434b802603b46c789b3099e10ac7bf8053195a0e54968424581da114412292d521ca0d6c87490e100260d2c31f835f06f63dfc21284ab139d0dee1a580ed00a632b449887cc86bf53a44f0435ba5aa131487690e5002600f44e78a05080e27ca1a5c01309ee467c875424581da36ac17183ef08fe09141a1c5c910990b8e0768450848b43b432185690a9600f404f413b827641720b3ccd70d7d055e2e490ce82a709a4871412d84a20954865952120f5049e2108038821b0f6c876404382063cea01cc0d50d5e028a009c0ed00263af401c9039028a1f247fb403980263af407680391fee054c02190e8816f03b4021ccbd26c643ac02183f30f85010e07680868073004c75e80ed0ec1004e039815102ae3fdc87486dd21d600e4009880107620f9c3e1401380e6055c87486dd21d605447fb8cd50206035c021905d021a004c095847f21c200fc09387e900a63dfc0bc80b6802705d482e90eb0206035c0398f3b21c24b3401f80132856548c7bf80b78ff6499c8724013a1c600fc0ba81b721be032482e84ff21d6068c06b806308fa004c7bf8195025a1fec18780b70f6a4392009c175036e437c06481a301ae018c039818b002602dc3fc807303c23b7c12f834280271194871834d007e437c0d180d700c601cc64f80130e861fe436a81e106f607ec83d410d80e61b3a021c07324a6335201cc07302ae43a436e90eb02a23fdc66a810301ae362c6c786090bfa181c0868f7f00720b8c16390df1e7643841a5804321c613fc1ad83cb21d6068c06b817902b2437c01c90eb00c6059c12280b7a1960a1405b4245811a091414d824d21de028414692ba8087040c6c58d8f0286494c060905d02f21fec872835f10e236a42b3907b0536010c865434b82063cec870803900e60ed4966866d23ca494c87287e920ba05d43fd41678ece04b682e90df0072023487580630ff6327c87292ad194a4ac4865828d1b8643ba086c07302ae43a436e81511fee335406b8063025a0432009d0e3011e432c1428cf7194a4cb40098011255a4db4370839f049a1534a9e92cc825b06c482e808f036e437c0648053012a43ac0d18103058e2f54093812d069605d423f87f921960a1417f80b7168e1354872835f21c613fc96691f0816f0bfc04780b705fe023c0b387250db2134a3fcc24504be098476f47c38a0a439a086ccd5021a050a3c9c1a1033e437c17190388f1f141c87447778ffe41723b9c50721cd03b68fa80ec8dbb1b7475e40ed81da439c28290ea8ecf3cec87043cba4a641721dfc3cb077e43849a990e28ebb0f5487643dd87ba43b2395c1a3034243ac3f290de8dbb33540a893671fed1b3e66a81510d9d03b607690cf01d6298475e46cf8f7a3fda2bccd131a22199a296c6291d824e5a274c03d21e513662bc931489370be436744239fe239c410f8ffe80bf14b44d54015802a017c16b849287af1934329872316b207cc8e78b67054608d45fa409f813e2ef40e58a00822313845368110859f0b3ca2b87150a6605fe39f8a9c813f027c0bf942316c9027e04f830d16ca193408b9213189a138463d8c6902fe1b4c3a6954482ff30b42ce8c8c813f2d941608c2d1516280408c93230e1a1c5496c86dd013e057c63d409f9efa05fc04f883115f50e6e3b383d6872f00e40208e70857b13b43e18e2082670e5c15e813308450e5e4f3839b140e13b430e8647098a276c22a84a109b20e5c24d87770e8a1b343fc859928de388226cc4a1098a279c4ed839b140e48c44d68133017a191c26c836908aa0fdca04804f2a0a30fa26cc4e909b10af626289db13ce128415e8c3b09b30e6c50342bd939a0f9c1f68447019213144ed89e709420dcc4fc8ffb0b4e507ca8289ff1c760af4ace839b8736108e91889ac857b20ec5f08acd140e108c38741338736281c274836913ce13b430e84c513b61154250860d09b2111c1f984fd0ae214244e685b906261e443c9878f06e61dac3ae91b313f212747108ffb0b4e4e5439581330b5a0af42e744e9898a276c4f384a1187513661cd8a07098a276c4f384a109d2527426c44e986d213b430e85ad1c421fcc3fa876b0eba37349e381c5022e0e5c4b683f70ee6198433185a909d11dce1b4952b0a8613664fc837313990e6e41d839b09b21dcc2de85c110aa27e46e280ab187a0da41fb8cfb06c64e5261ec83b0736136442a89f91b8a2c644c289cd0b4a13144ed89e708aa128441c920890ab1dcc2de89ff098a276c4f384a1139a14342ba88228ee713144ed883b13ce12845f08773073b0e744e644d9898a276c41d89e70942113c4e68bd917c21dcc1cec21513f10e6e31084c513b60ccc05e80c913ce1284358868109ca06d44f8839d0736192c22a84470a1236743e389cd0f22108cafd439d929e50c21cdc64b13ce27fc30f833708aa12841da81cd297221549008f5924121da43b5839d07361df43c884d90a12333401248558baa192c4f384a106d231040b981171b0e30f442a4c4193ce11549618543187f2734a2189f8987b108c4e647738942487c189947109ca1dac3c887730e66142422385d305464c6c19d89ac987748043b584550c8e4a142cc92088ff7)) (q (ReplayFast.packedGroup 6 0x347fb80ed03762c74865804321c20124233834f01423af403183d301ae04ec34e869f0daa0ddc2128f7f012a22a48778be5033a067c82e9253207102860068ff7002e43a402190e108ce43ac96a90e5002603b405090ef064622a47bf8097084a207c07a905c814300347fb804321c2012487581bb01da00e458e90cb002e4b54872828701422b0404b809520ba05cc49b8f7f0ffa10943d040a1a1960a1c96a90e50b1616b40068ff721d2438423390ed07a2028487183e90612122c5ee40a184ea15242db4043807204b401c801721d2010c1e381528087035c0068ff7007643ac0dd80ed00722c7400b90e90cd61a7435380f71efe05f40508bef008643b207bc69b0de21a7c06b8063037603b458e90cb06264b5404a953d11523754560824d21de4b2c13c90cf17ca09046f9819d0ef500e600b834a804343a41da83be802f43ac0108017007203dc08681010a9903de875801705c500e6875801701da1144009800d1fee43ac0b28ebd0076035c03d869b24f600e481c80f3033e04e201cd0eb007204347bf8057012a005c007802121c64b54872843b06a2004c0068ff702ca3af401d80d700f61a6c3a083a10c3e01a4250809301da362c6c68d8f0372076c0ce87930342417486f810b11520ba4877835d0a9e00d40e8868501ee03e43ef845c83b7025496a90e5087601a404980ed0ea2063613c80ca82cb00e400b80ed01110436006810d1fed00e60768039002e114201cd2d521ca00848718351002e438401c876321ce037c0ed41018df63dfa01cc00d1fee012496a90e501da00e406ac45121cd00e636a841d06f2148c09e84f6802f005c1da92d521ca00848718351087601a40068ff7002603b41f683f121ce3af487680df007601ec002818d0d361d0493d83a10a9622a486f81a1194a432c70581b50372417481c80f50271005e1da92d521ca0084871843b00d2024c0068ff7002603b4870801707e63af487680d71a3a4e14002854b0d361cac3a88279019606d40dc905d207205dc0804017804243841da90e321da035496a90e521ce037c0068ff71b1a00e40bb819d01ea1074024835100d2024c3b28763255a1cec00b928b0ade0e8c1bc82c30a22059422d861f0a4a472201cd2d521ca10742264021a5aa439400980ed1a5a438436390e701be00841da83eb1d7a346c35186f503b500861d892b723ca0d8401080ed001a1b1c69684c71b4613e493481b51efe24dc01c40b7816e40e2180d0f509321b443a58c9e821b05f401c40d5886e4172051c50321d101c60068ff703621dda021c039025a00e400986bf0f2a1a6c3a08043219e1724877841521ca01c487183e106ae53dc8eb407186a201c2021c24d00ba094499990ca80730d2c02190e701aa00347fb80410072438c1f5866d21ca108405186a50e6a34b41f5866d21ca439c00990e1143a043487584e71389043618083b08073439c0068ff7008210d408690e108560edc01c410d808603b41f880888087439c0068ff70082004c75e8ccb21c204340218421082a4392086d0e7021a3af21a1c00d1fee03b470786c90d4e251421290e1063b0fbc228431580260a5415090cf21be091606e8ce4839f1af4509892283033714322849682cf0f44876413b807e19aa096d2451d79040e1f29352819f49148704053a70a43b2021c6bf019e3312006d0ed008600340298f7f06f605d40c090e1048a0ed400991f921c60d341ad90e9109e3af435f87950d3609343a08de121de172409690ce80a70dec0298042808b2e842ba8b9e801b04ec00690e921ca010c12283e721c610ec87680ed0ec23af40c090e10026035c68e83430a9500360228f7f001a04ec0818043008a3dfc029c0531a7a09ac6c58d8f1445040e0818392808b43b4076800d02761d840c082451d7a4384872834f076a004c02280cf084a05d49c9852920f601648ee413ba072439409d835b21d104ee0218245076a004c42783e71d7a438c0e781670ade3dfc3a3884d10d247b409d831c839f010c12283e721c610ec4278ebd21da0194049818121c20ed424c90eb085205d4080c03f21c60014032801301da035c0cf81cf270a347434d854b02021d443f2827921be032c18a81b51c224172214c043048a0f9c871843b109e43b404983b508521a6c3a088ed0a961f9486f863b02ad0d6e250800d06b510a675e80130d7e2134434831d1efd06060218245001a0fb4214413b830204ea214d0e906b7190c2164043a1ce010c3c7418d9d7a004c34f84288087439c076835b06f6004c02190e1001a03b46c7817519963dfc0c58181031a0d7c2654043892a010c81c4495848a0f8c87183f11d7a00343c58499099643ac95f84f688531afc7bf884d194221a21e5cc3712bd0dee006812a86bf253c4b94245848a003496290e8848b1324006c00d048a0d2e3b990e8801b0d2c006435b8f923af21a5c34b08fe4384250824521ce004c07684c5138a27a421584291efe014c65692d1126242344f5434b88fe438412290e708ca004c00683b50696438c1a6835f06f63af401f835b1a350dee07687c886bf11fc870834b21c603b4215841d08523dfc0298cad02ea060482e835f23be3af21afc19d0026346c34d81010a0a43ac9b39039092a1ab4490434b898a11fc87090ed069610748fc90e48697004c01e89ce801b) (q (ReplayFast.packedGroup 6 0x6040f9863503f627ea0d1c6472a3506860c084c5140a16744e7419f96b2266a0cec50f0fc5060601e81810c6a07cc25086370fa248d498a899926fe26320c0c4a10c6e1f440c089c926fe27e20c6c5a714d9060625086370302074c3e88839108227344e5898d0b3633f20c0c6370fa21e742ec81f3271e075c42089cc82fb04b41fa416797e2194a0b2c02b00364a641024157980a0e646364155828a3a0a0a9c9b9137e101c4d94149951e29fc2038a5c827728d4423412dabc214f2090caf50b9904365928c051592042e289859282072d644534101800a21f4431895311fa178449740fd9a462da207cc61b26dd03de30d861f18dd03b6513933f1519037e5268b2521ba2fca06bcd31092d035630a86330fa248d4067cf8f014902de0f0939a816b07ec0fb8af8804707ec01140b3a35a4a9c76840ada4de4c72054c61d09da115425186471b0e1c3c36987cb0f52068406f874508720a34207849c814706543d68d3c81431bec309407b9b8a0c942d393952a560d8c67d4071999a15c2032d2450301014e30285370911012ea2f8c9680873f4c47b403ba6761f4491a84d880733f7c58c8dc4805f374c3d287170596178c297402383ee2602010c1a71949005e20981e9002e00847978229218d0086117822b1d6d005e89d8eef045a4292009c37d1dfa53e2008c0c1036a30bc01a400d817e0a549b9400980121f0c00481a325aa43940068ff7002600448708049002e008417183b507e60f9c75e90e301ae01ec34f86f6804343a42818008802f00240768021002e3af4011802f1362438a017c009091a126405b90e880470fa41f990e3091a43a200bc0b304f200347fb801121c2012496a90e5001210f4009801705c60ed403d869b005e008c871402f876a00347fb80ed07ce43a48768149000a40e401780ca8047347443790390046433c2e4854b21d900be96a90e50362203c03840218166004487080211d7a00bc3ae800e805f00347fb801121c2012496a90e5001210f400983b500f61a6c3a08c9f21c60f9c0514021804240e40068ff7005e03c407a931720b900be01090390046433c01790cb050e1724877402f804240e401190cf04f20044870800925aa43940068ff7002602642e490ef051a437c0db878d21c600bc0e790e927aa3dfc21290ed128a349c13a402f801a3fdc0ba817d25723dfa011c0ed04fe09ec14090df219643bc04c8c9880434b54872801121c200347fb80091c1e005c75e83431efe1bec0068ff701e64b54872843d00260ed41f4830121c5005e8f686a101660044870801300a5004600892451d7a43b41e481528023004482e8097002e06c409692d521ca00240068ff7002603b4031803b01ae01ec34d818d005d005e004800d1fee004c81c92451d7a00ec06b807b0d3621bc0a9401180124b54872800d1fee13543ff812c80134b548728009087610cc87190e7002209a48704011a1d6005c96a90e5001210ec871843321ce10fc877801121d200347fb80211d7a00ec33586a10dc61a7436a869b0de202d40768467069e0ddc212840308023dfc3ff809520ba06d470580cb0046432c18a90cf02ea37cc3f8907a8043005c96a90e5001210ec871843321ce0044874800d1fee0fa49a990e108ce0ec48f286410eb243b401e8bde802343a41da935302ce4382004c0170012004401090e68023005c874800907ba3af4067801721d2059c004c01121de010c86f81a1002e43a487592d521ca024c0068ff701da002475e803b01ae19ac05086a104fe0a1437190cf1c1603540da8f7f0a0e417412f90e702ee0554a9e90e080130044877804321be005c87490eb25aa43940068ff701da02a4004804b04fe0a148678e0b05f606d483d905d01ea05dc01c924521da4384294834f15223b5c37986c48013005c87492d521ca00347fb8065001201a481c90e301ee439c08190e108ce107405640f780d2438c874800d1fee09a41f491e521c21d6423388e28153037c06e80f6809743ac00890ef0086437c0d0801721d24b548728093001a3fdc076932d0ea21a4436f80d51efe025402580f902ea05dc054905d049a06d4065829501fa433a07cc1a125aa439404987510dbe004c122850701ef433c2e490e681ab06840068ff7002605f4086824502ad028603180a08023005c0768011076a008406a40118086437c14681a1002e43a496a90e5012600347fb80111d7a018c01d80d70143494433540118022438400b90e901da141c18e90e68023010c86f828d0342005c87492d521ca024c0068ff700260da423380a11d7a0044032800900d240e487180f91efe03dc056841d0fce439c79c83e911c502b696a90e5069e00347fb804900260ddc39e80ad024205d40bb8d1920b903e6212881e80234b548728093002e43a402190df03420a340508ebd001a3fdc00880f71efe034421292f1266103de1da86fa80234b548728093002e43a402190df03420a340508ebd0022037c06880dd21ce3dfc86790ed01ee1cdc3a0827521c60fa442b40f7a5aa43941a7800d1fee3b5c2948ca120f5004696a90e50126068414680a11d7a0d3c0068ff708ce012400992b1266234d4360873b25821b7c1bb84251efe012c3f38f6102ea09341228923219e0044718823f2195028603183d301ae494409d4043802e43a487592d521ca) (ReplayFast.packedGroup 6 0x6ec3f78f5b1b86487c27b444d9192247418c889484c71134439808f0126024423c849519fe098c96a9062892b023c048849d092a23c46af889a892b023c049864b092a34da24ec08f012223bc6af888e892b1e1c391874d1b3e52ec4454479889a21cc047809308f2227c48f8d9f041a1c8467f874d1a6e242223cc479089a4fd4310808f0126024496a829920c511e622688731b12023c0498479116e24cc4878d370f0e1c8c6cf4479a7f211e424a88f10fc216744944495811e024c6ca87870e4612546cf8884892b023c0498d950f0e1c8c0488db10396204223cc08f01224b6423c88cf126636c444d4479a5b21df404780930122365426f8d7f116d11360c4844d072911766c1942d2485113643995c926fa572ca80443fa46220fc918892d011e024c106843f1216070c43085b312b236543c387231b3e22c221fc11d096e364221dc59d12010c9e1938a0c88734c8c06a44218cf21082214ca5d038a2e2a0a4c9370292293452e844922a910865ad800c88074d7c13b425d84ba5732200cfd306a50fd6a4f820a87df007402e8da302d90f7e531896e87bb086c71d8bfc821b043404f40df807a027c2bd80de87a7136c06a41038dfa001405281f3268e185c08143d1800a229c45988ad111a185c7a143cb8ca647a438b82c105a207dc55243c78a1a15d4318434999e20d221bcc4ed06f10efe72e82211cb50ece25484ad00190e8e2ba8cda859f07ec2d08373059d0e8613b804f1b690e4e9e28e1886fb04749d1437b91d247921a3c3470c920dec268803d2abe02940f98abf29d60e0c25080a50c5a16642cf95f71a1e5814101851900f64bbc22791de86f70d1c01e8e5719390de62738a8086ef427486b8221147d0d6e286882286af0d5c1ad436186c2088410f8edc86c343341168eb886b725740e2897486af072c0e18a0a86a30dcc2f5434d856217042e743438ca61f8c38b932685fb04746dc42f39546583a178c4a90e1d0356178898d04e20352178c99504e2267432382f31cf22632138c99904e20bc44cb42719322204c1388c01132909c6287864901f61884179866f04e212844c6884110461e444c794a7247a0032178c0fb0c42264c4c882fd132a26341788f93001a48f44c742fd9326144c4c880fb10262f842d6823b13190bce07d82f305fa26542c3800d068615ec4cb434385fa2654409898d180203564ce80d513310bf617e858100190bf607d82f30d6615d44cb42f393220bcc4ca8999131a0bf44cb851301f6204c06a899d17c216b411d899285fb26344098c0101aa2672179c98f0aea265c4c880fb0cde128422a883928862632138c4e509da4bdc4ce41ff807a18ca07dc991133603ec4ca803d133602940f9856d0fa21dfc91a82cb0bc626344c9885f1d5903ee4cd8c9d132220444068993007a15b43e8877f246a46a42738d4108b622bc69083510d6e03ec364928b05fa0b4482681ff0d1103564c980d513361674275840724be265c3378ffb09420da4138898f0b0e0034179899081ab0d0c2ce859b007a272406a898c8687351430a803d282d0a0629181fb040e42da0bfc1fb05a221140bf871483f3200c90a400d801a26fa0a9d1cf16b2194c15181f30e462ab4137400d82a616b400685a90b9a234c2e7400d82a616b41a1881d03f209e42d3800c83f30d0c9188523027a270c4bb81f9133e07ac4c5400d97c252742e789c30b5e0a044de8af50bde188c28b800c82a7054c13c81fb0b362d644c54153801e054c4bb83571386167c7b28564850348c41a14153868648c41a183570b4e0d3433792e309420da41e589c3093e26e40a9828104e226d21abc81d18020d364de85131eca26cc2ce87e10df2054c2c7434b8b362f4a1a1c9c1007a20741a589c3027a30044de8617068618ca1a5c03d26760d0e3e8937f13650cbe3ce81fb1fa90c8e2519558863b00f431b431588aa4fda184cf470b563864ac285408607051c449430188f24e2a178c57307bd0ba628e86aa85c7147c5fb40f78c2e03da161c1b31bf506ae31581aa852b191c2b24287861e1bb2142c59d2799031e08f845702be2d14063893e850320cc49c427f949a07145bd427b807a4cea13ccb1f04f209ec9188b7484f709ec40383191f362b0c79b83d684f7291c13d8b75038226ea13dd23104f3201c5fd803d267e07cc2ec880717f600f499f81f304f2063c5ba4279900e2fec30a803d0c661f6c39987d10e324cfc0f98319243207d434a823505462fd456142758b5e489212fc1f321b909162898f4a84830cc46cd82c90071069e2ce926c82f7169c536802681a70dfc971404983fa143c2cf82c104724c54a0093870e261c3402481910e524b646f48e1f0b2216545b380d302f61094146843f034e4af211fc23926460ecc4b8870c83d3471473741db9da24a9c18141d183e617620e7c625247901ae18582b700d62442001d01700063f420d0c2f905e106364158a7e830307f45ac40b3898a06040e794e71262072c3f0877d0df2068448c8b4f15ce0634160862918c602cc63641a183a213148d481a1198d074626281810342072c5d741cf898a06040e7884b14c5073e262818114c613140c094e70fc21be44618d6d013e234426281cf0b5a4fc20e7c5130b22163c11c8d22834316cc19788ba833f030445d4181898a06040d0819f098a))))) (q (q (q (ReplayFast.packedGroup 6 0x31e49f68aee83ff0bdc95f41b5838607144d341b3836606d49cb417d83fe09c4aa4866901660ed495f82d702fa10fe31085bd1ce505f6334817d016509c633480b3095207fc0bec1fb02fa1e9438b931504e2072c58543a18df60e8210ad5f52a26092a0ffc2f7272105f649a952f02fa0dbc60d417d91f254bc63c40b384c607fc0be813d087e16640598621242a48f4250845d0c92120c10a92311751120e310923d08ba07ec310923d242a12849188649042a2e745c8849f170502ce63a85a915e207f460f8c7f0932166405984950b522bc40fe8c7f0a1e539c33084f9095619f42fd8987090512ae97b809f0b8a15d40094495892a12a64a592f6893f353465f44999bf2311221fc26303fe05f409e843f125e31d41458495813e31fc2cd81fb1c961e9438b931516ad10fe918843e88f307ec6fe445d98b6310c4f8935d16a910fe23c843f0b362ea4226c1cb13d910fe310923d08f2192490a84a1042a188491e8b9d134e11345c842158d86072c3b689e113da271c10a89d482fb05f421f8b73039626e221fc43f086e11742fc8621272a581462e949729ce53741b4879b1889117621f843708ba5552247c59f0582330222ecbe10b5a117423ccbad039627c222ec30508ba27bc4bf8979147608e406a445da47a11740e58b9088bb072c5ce844da6ba2c2a21fc92f125623cc310923d0c9216744169543120d10de182831c85634fd42d381ef05360ac42e7431da7ea169c3e0824082fb10dc18e817d273a48c462e8b57188a4d74047417d82fa161c53f843b8386023a0bec629060a05f42859231013e29fc62e8b57188a525c30f811f2c021da463e417d8b4e183c327817d092d10de9188bf288170cac3328344863b36049268bdb10610c260c7884b040d07fe0ff8b2d060a2d4c30b803d11423d0c5aa41ff861219340ff81f3014a306401e8c730b3a4d1c30b830518e107fe98a87170fb621e40ff4309807a0c2444e8b2d21e620f454f81f310ea17645a989310a020dcc59d4309807a193449a8879268d0c1e01e86330fa248d498a82e796aa4dfc596427b96b22d5a131c27b04c6320a13dcc5f0ada1f44610937f1901098e918840a84b304744db420d84a2095484441bd807a27720ddc4031da9038e7668f190aa63cba049c1fb190d024652e8c15181e1e0c59a4049800e0122047c9cf13e62814325859d080e1b4c3a691a913d102365e88bf304763012045c309248d001e0458007007a023431b87d10e320c72045c08b000e00f40718db2811b0d1c003408b800e0234049808f0122022c4aa827b0fa21c646d888aa8127001c01e809301c71ec43e982628127001c04580e3114a1924049894111ea09ec2ce93448127145ca838219000e00f40498091251252dc88f40e38126024428993fd08761652045c08f0126024417387d10e321ebc04588a501c60c4c18e85130b2a167418340e38116229417387d10f5e1c6418e81bd0126024421b408b85ce1f4438c808b1802038a046c259000e00f4226808d0376083413d843f12a911360fd8258887f35b42264259800e023413d803d04b206ec21f894084b30234003808b04b20234003827b000e023c4998d4112391136a2788a4887f35b41a392f3114909666008e85114902360dd808d0fa21dfc3d78259011e024448f893b11ea46dc2f281a684b31ebc38c8db30639038e6cf889e811b1f443bf808f0126038c046884b116e365444d408d800e029443386ff011a02440f982590b4a222a21bc5130b2d038e07187d0860f0c1c445431d9b3e22aa173c007058700f4131c3470c6d08369c78dc71b6506ee00381bb0fa2083425588c8841b0c7400341bb917e4dfc46c4007800e06ec10681cb100908360e281bb800e10fc42481c3102d06162519284800f001c21f88dd039620fa003c43f0376001c0c2808f012206fc1068db106321c64397833b054e072c405420d811e02449a08880837f072c06a41bb830a21ac442808f01224d02071c7191b3d001e0c28621041a001c9cb95eb041e0ccc04580cb011e0244466906101c6039416b8e48800f08340dd8185011e024413188cd1fba43ec0039061080a3a5490f88cd0c9e18342e092ff0baa169c358892724ce06fc2e142638c42083a106c621030a083c0dd820d086e1884327860d011a02449cb8f8705a64c4a0ddc1850c42023c04980910376083c83141bb830a06ec106c64f0c1a061c0c4820d0ccd06ee3108093011a02441078f8c830b024c046809104c606ec1618f8d0fde06149cb95eb12ae49c20c2c26305861fbc046809301223e340c28fa52b4635aa0c2c0930586023413181851f7606ec23c8fb6830b098c046809305861fbc1738fa524a63d540dd8fb7089a12642478faf1f6a34b47d4818508ba210c56941858fde02340498ce1061e0ec49ef83eb030a467c6358e5088bb023404980911f1a15847c08fb90a523dd469782251f310b0e0dd82630c1a0234048845d19a2233424a849f0c424e5c1619312893f2334046809105ce3e24048808d119a494c7a88f9123f23a8c24c844c892b098c466808d012233443068495058612763129312892b023413180911f2a06eca388f9108f23e2222ec1bb1b8651c46c18d7708ba06eca388263011e02347b58f6d1ebe11e6338844d09ce24ca0ddc263011e023404884f9036a) (ReplayFast.packedGroup 6 0x19f2010c021024e169c65885cd0b7a16b40468047099e0e6c07495e6808f003c7b280b11d5a01bc04f40218b4e18a465885cd0b7a55e4046864f0042049409184cf23b60e6c05881031946125c023853a8043169c026802102e5013665080e51a2a150a010c08d0b4e55e49338cb102760404093811123ca061c9298877009a008441094ee824f169c046957923ca04ec2d395790c52499c6588e61009a31dc0a4404d814a00f4322804d22a2457c8078fa31c56456c21a8f1f024d040604a88fb02020b3e052834708c5040e08188ea852f191441085428277004404682f88203025c0b98100811b18a400885a70c9e183c91e8297257e4854046813b092e150c302847f2b3e0b3c1a08819145e17bc27c891285bf20bc1ec83db0782055473342cf8c5202342d3813b257e48f487885d5017a03acaa482d7082504ee27095f10c5248f4307813b07125344150413b89c2169c29d851b055a014c05c93a121e1023631492150b4e0a5c91e80110c9e183c046897308f611f4238853b0a86146c3e0946b059e173c87885ad017a4afcaa482d9247a3f4c1d882a102760fbc4a883572972220c2af810b01a90b3e7e982970762495c51782a980c2067e261800c811b0044188407b817243c2037c00f180a144c04640118c520cac03d8383033e30041d685a700de0e041c4864f0c1e1a048fa89af09f243c40dc88210542125c28d8011090211fc19f842080df169c327860f0c0a1824230853d033e01bc1d341dd80b20a8203dc32b00f504ee2af800c80f7169c9f8807b0b92102c2a1853b00a6146c3b8407b9ff604ec03d8634827704ec7fd83dd0b4e16cc154868123ea02bc27c81b906ce067c63b864f0c1e0ec40ee95051a62491c29d80610c0a36a400686eb07b2290427a8bcc83bb169c0ee85428553169c2fc853a8543193ca6341f19d8a239c7b741b7814a07cc47381afa62a48dc161413b81920cb42e092a881a70b0c3e89235014a07cc165813b01f6034c315862d057e145c30785a71ff6009c096864f19e905c65948d59143d04eea3380fb01a60b0c3e89235262a12f43b5803d0c5a0b2c16885e9027630047fd8a2d098e13dc1b491a508d2560207dc0d310a60b0c3e892350a2e02940f9931502e2183c315820114a603ec32b94d50c1505c601e86fd115a22341a38a5881f7029410081f301a60b0c3e89235007a294c20085170c1e18ac154860b0c120afc964848881a757e406980a505861f4491a81f3262a129416187d1246a07cc98a862d059603ec2ee949303e60b2c2f1931515362ce459485a51d59034e16187d1246a145c05281f3262a1dac43288a306d20d1c069889724022242069c347007a18ac2d5830106a6145c06980a502e2219416187d1246a07cc98a80090c1e356c2a3902505be00f431680fb099619ea0d2c2c30fa200f43669419154105c610180a4829f568ca804147957e175c2f192d28273183c0f84007800e103a054c0070151043e00381ae81e3001c6d040db800e1a2203fc0070e1500fe6188ad904722cd2004c51700124e52010d2df011d0026315863d06fe0024002838717aa18ac307851700420b8c01e95070be6124c6fa853900fe036c1c184ca80430024002862b0c1e145c01e83e30c82541c2f9849306fe0e1c5ea8df501b62f1c413806f05da0a84a3d81b7019616f46c095a28013145c24b85170012375c8a8803f076a151413e8efb00423fec1c183ed0e4e1054320915b11da1d2c35180f1012a24644868fa3094e1afa078c00922a20ed42a28ffb082a456c476874723da0e1c1bf85171bae09f477d82e31bde183c3158bc701e2356a010c5170012375c13e915107f600841fb40098a2e00241f19394801300fc08791f922b604e48af8def0c56145c30785611bfe19040048547012a2f8c47e40099ff615141f28efb076a043c2b08009043e429c1c191630c82145c10c87091a9e213488b8ca126223e8c372869b0d7d04e628b8138821f00fc28b862b23ee209c087813987c24e52087d15f0752145c2b391f902720f8c1f2810e8273456c28b88a322921a3c20e93e1256e30c2087c5171bde183c32083fd070e29c46ad8bc701b7043cabf814f011d00fe01f8517014a375c8a8834722c64e54010c27d1df60fb429c915f0042507c8ad402181b610d403483b50a8a23b43a392ad23da04e416e817105c2025c88b9143004241aa09cc3831bde145c307862b1bea297c078cdef01e2043c089957f208e41ac80781a5028e04e201fc3a9059e457c1a383b50a46458c1f183eb22923bec933803f01b61c1c8ad42cf87ce0b3a22ed011043510fe33c808f007a0b3e1a39162851f1c6c209428186e607ec2d082cf0bce17a4299942108d909c65dc828f173507fe2d1852e82fb148c33480b3076a05f4103827103f607fa138c6b1256e0b5c21f41ff84e219a40ff817d0e3602cc2c08483145e0ed422e8280890719a468280b284e319a405984950ae6120c0ff817d03f609c43d28717262a2c2c0be81fb0cd202cc24a85730906148c10390a3076a0ec485b8399054e2b8a24ac483092a07fc0be852317562bb40fe8207054e428a24ac6690b0202ca241c48309f24bda241c4a9066619a4059858102fa07ec291820703fe0ed41d890a3216e42ac19c8bab07322e7222ed0bf10320f0c75a4271a71e)) (q (ReplayFast.packedGroup 6 0x2db45a78c5305290246048809681372da42ce8b34812f01ac2d58009012d02460c393f50b560d3497b944b0f82027c00980910666032c58c82410b3a0104518815701d61efa04cd4c5058602943e881f3246a1b3401e931505a238f42dd859d096a05c204bd4c5013e03dc048809701322da462995b10b3a1f2a04cc099024e167418c8c6d151e4f6462840998ca6508c38b8723120a2aa418c8e8702a5025ea628b6d02222a4c3cc8c548113025c04480eb0081025e004806b097e0be45b0809585f20eba020c2b91b89004e0c380b9000a0104267845100250106004802d010a4fd4014801b08ba01ac0c38041114617e43038029003600b422e80c3018202e415281a129e90106002809b012a00a404c809707061ee43cf84cb220646447df912120ea46948cd902701a2010414181d5035203d418b4009830e01ac17c80d325ee002401383de830f13dc0aec23102ba13e209ac02b07b249f406a8829026a20920aed3f50b561f04010815d0e0230042d585fd02762b549fa8607069a086c096806b086e2f54175957928f20be20aed5710b56181c09688a300d6183c12186bb02ba061c17c8a7b17aa55e4a3c41878c0e17f431e8b71087d057630385fd0c062bca0a4c6230cde34b42b541478b0e138a09dc5cf0cfe3e1433e41338c921674a0d412985861f3c3ba81290b3a02aa094cb17165a2b6c5988d431655049e5c5859d1781044661a859d192104366188c1517a21fdc61a40218c520082081c61b04e904060e28a4c81cb539c5e88b7b180a2c942ce8152818b078c14d801f24d2100a035d24d00d63604193883080d757fc48893f52462212c15b830b004e01ac12e80c480d716ac03540b1839602c2008c931002102c60588b0f01ca040416085a7246a1d4c98a932303e6046431a8a3916ee2e1c27084492a0a05745dd8369061e533c1428aae820302c425685a70fa20b0c04f9285177e070c00b80df147103969ae804881bf24c4187947919da0c72058c9e50162072c5d040b1a46202c206bc84b002d02c604f80b118c20b0c3e89235014a07cc98a8b4a8163027c16187d10f3a00f40fd938f18cd02ae01e8146811b07f40ff4049811a2e4c0558049118a005c18e9547173202345c982c30fa248d40678b06811b07ec04640ab973602ac0248b95172e2e6c721861b01621f2a055c4ed171d02360248b950aea50ec5cb4049918a02346008b93160e01245cc82c30fa248d47204049960e23146008b9311820a2c66c8b970b52142c5558049047d02365cb8b9b0c8e2c1c0468b99007a2f4c99f859b03e602aa058c59d16fd02365cd866f09422c1c0588aab0b52035c046931481af07cca838e588163167c5ac81f303fa02aea838b92811b48d49428b8e80df00f42bd809e808f032c5ec85cf052619fa015c5a70c42485445a8dc51c2e3f8a00bc0110b4e0cc400b947925f60434177802b01063f7c0378dc501d2005c008947906624bec015810d0b4e0bbc0418fdf1b8a0a8c30780470c52193ca94808d09420fdc1b480ab01ae142c058813301aa136c160897b12fa17ac4c140b18396004400b923128f24bec250810d0c52183c023864f0b4e0bbca9483310056020c7ef83f706d2371415180b115562c1c26d8b96816304749d4846f058207dc54a40ab8022005ca3c860f008e18a432785a705de54a419892fb005604340418fdf07ee0e1c1b483f90022005c918947925f618a4a4381f30156183c32791e708a6023425080b12412072c1b240ab826603544bc8b5881070ccc164852c802f040c00b406f8662032a00bc6290b4e0434177801700430ccc2d8944a802f01bc04185a70662032c00b80ab2605005e2d3806f0022037c923812900de22ec06f81f30b4e0cc409082ef0c52214c1d880112632193c307853715120084007803d0c32005a06fc5a700de214c00893190a8602941b494e729ba525c90480e48107043400d80290172495c0418101092d01be08686290022083c037811101be169c16e869681bf01bca6e80110c52083c0888c01013e539c19885a70242037c661804b01ca144c247956a824304842e740df80de53740088629041e044460094e70662037c65c8af501d22262037c03d00dd044600287b914e64482086c5a71e6a011c3e041038022132a015c0470b4e00ac01492570f82150c24b83f10203181c1d3828e81630044a3c92fb2a0612841c681030162037c15180112a0648c41c681030ca61c140808257021a072c1e989da821b250c5cb4103802207cca8380e5246207dc080caab039625ea072c6cb0d9a1ca43e882c315c2027c6288b430a26292a06fc5a70baa111c0338be90f8d02c65ac8890811b178c18d838d28e620e2023c693180100862d683b90219005e0f886511ac500462d386290042005c31a85cf0b82581430395f7011a00446988e3b05f24da200bc0210b4e175487880eb0b9e16f42d686290c9e183c02384970c0a005a023c5a70042175487880e7017a18a4008864f0c1e217402383890a6e1a0c1508cab08ee0c44af840478b4e00842e785bd1a6202340f986290baa26bc340831321e203ac07380bd017216b4abc91e50c1e14ec30282ad03ba05b4023895101be01bc3988a7509ce29fa037c8a1068e06dc7b740218c52169cabc80212bee0e0c31a80852a5601362e4867f1fba) (q (ReplayFast.packedGroup 6 0x30c0688b6f01a2033c55d81fd179e07ac58b40d1819e07ec29182070b323d9436586c319924ee45ac81912422045c16585e7057e1f8c06f80d10b96038c12d842b084a4b5485c40e3819e2a5a06fc37306d2033c0fd80c324220b2c15f8523040e04f433086550b32026c306822f01c6550406f85fb09ee20cc20e93132175038e55e82a70091037e06781fb0a46081c09e8661091613dc41990bd116a3aca068c5990136034484d842504b62a5a068c6550c1a1272067c6630136195433093de818748c404d40b9a9a609e204dc09b017209e47b282c30fa248d436680c30b3a02947c78b168187033c59140b981360b0c3e885231eca3e0a058c2fd011d026e0588ac9013601ac5bd80b9020103060ae944a8173026c0588ac900d616a4187802702ba340c072409b84f2026c5e840b183ee2c945ac85a517a1026e2d081ed1649025e0448c4b012e48c402440978396275a044c03d05861f4491a876b012e026c044811f0a561742044c097016207ec04440b18072025c16187d10d9a166c2d08a5a8137025c16187d10072026c5228a66812f00e404b80ab8026005a04bc2c30fa200e404b945d0137019404cc1c50091025e541864928a61b3204aca2503a24c52044c651015500e601c807b014a08040f982c30fa248d431686290662061c11882991142512c1998089262a0f42048d5370d9900e616187d90e9e1f443bf834701220ccc254944b09ca228428480390d9a025c59782c10129025e20f859d1892339c6394095807a302c6118c25287a4b5a01cc2c30f9e1f4436688410b36058c6068c131666143401c409180f60cc4143807b061e2a64198928901132c64041c5a9061e55cc065407b85861f4400b8ee50b1a13a4a9b406f8a1a144c6434065861201ac00b8308808f4f140c74043861a06b448d402ba46200aa01ac68b01c500ae01a802b0b4e010c3cb8f3510a64b8ca8383870409010e2d3804325c6145c0a440438c4a00ac2d382ef006a17bc00b80431a62050c17a82931c1a565c09040438c4a485401a802b002e169c0218cb126c9010e2d3854307da4d92020c3790c5e29da01ad37b0056005c2d385d50b9e0bbc01a83ed0a863fec29d8d310bf207949ab959d02861f0417a40358056214c01580170ced00ae020806b00ca145c01580df00de00d402180410a2e01942ff85f90b4e061c18780df26ae149c15885c904e6062490a88b527ea1f0402380d51dd61edc83b82ff2245011e02085ff00ca149c02185a705620c3c01a85c904e609ac0c385f9242a22d49fa85170f823bac11b81511e5900d602085170bf2485428c85ab00ca061c2ff806b061e33b401a802b0992021406f839527ea1f043038605008e05ac0a082f5022a0c4c08b806f220e02c4501406fa33e072ca6c8049162a4d745d34065808217fc2fc92150056138c2d5897300860194132854307da51e2032c5ab0b9e16b40208043088e17e490a84a100d6019443682bd0dcd019601580410bf248542d584c90086113c31e812b030e4fd428b87c10c0e4e5c18e80830b060b6409a402b808217fc2fc9215008622d415893f50b56145c3e0860500d6161c7a381870be200ac03285370faa01bc15c85cf1f961efc4289597091221b49cb8117062624fc0bc88830732067a037c58708a2010a032c0410bfe3d1c0218587056216ac2a18e0911a609b2021c04100ca061c2d58dc5052e010c9fa85170f82244a032c0410bf248542d580430a860fc49fa85170f82061c48940439b8a0ae402085170a32080c29b8043010a5022021c0410bfe010c7a394788087010429b85ff1b8a09946df85ab0a2e01ac0a385f100860aa2020c0650b5614f4020826511461964037812d0c1e1894a3c860b2af201ec5ea406f8bf607e2032c5ab0a7a010413285d52b2a228a020c065008216ac09688a30a7a189490a814d28f20fb40a38dc512e610549bc801480cb01042d5853d114655e42c394d100ca01bc2fb8973242a18f430184b110f6499c23f8add15ca0452037c8a308f64dea023c359293901062d5853d025a228c9fa814d19da0104abc858700222f5c7a384e1277a13dc2dc84090326467c0a28418808333b42d5853d11460534307862528f248541bf8d9b14f60fb46e2926704ce0054305957f022605ca01cc61f0a7d00d628c93f50b562b7401a81970a8500ae035802b0112167458281c5143d00ae0098009030e00e4a23802a807301ac2d58447293a37142d682b9037e00e458a8295161100ae009800900d6061c2d5802b057206fc01c8b150e1e2c2201cc8870c424e5c19980468057004c004806b030e4fd42d585cf0b5a06fc4438b09052a2c5497b8a5700560c745188b0f0f7e0e645814013814a07cc05580a503e60b0c3e89235007a18b40c385ab00de0d3497b86292896004c1a391ab066600e40238041088e481476282c30fa248d48d58347060e04a42738b4c80df002403580a503e60b0c3e791b3007a026407d83471bbe3b14048806f01da0714587409196d62cda037c06f01132c440e28a2880df167455384f2801301ac04a8089024e026c08880910012027c04b81f30c6a09fc037810d0b3a4b7204bc10325b902560c393f500d616ac97b862928961f0400983330482011c02080eb012902262d58009012e02e45ac81f30a8618d426780888173) (ReplayFast.packedGroup 6 0x3c2904115801e2faa089c00f15d1038600780e08223003c50c410d801e1fb2081c00f19bd04060078a0881f7003c2b140f7801e2ae207ac00f068103c6007892481db003c48b40eb801e55fa072c00f2a51038e0078dc081a3003c1ae40cf801e479a059c00f0ccd02b6007860a81370b045b6408185aa1d52027c7bd02861184244403983ea093ca8b4025804a48c401c80250136013c01c800d175a160472b8b0a809f00e4012804f2462269a027c3b50166013c276803901020092027c039004a013c040d2311739013e1da80b3007200940278081039e0122040c4ad0c3a2d8c98e80ad023a4d743b581371b921e44146885b063e072404080f0809f48c40124047864632fa01cc1cb004a011c01c804f12fe07f4153806799120352027c24d138e25fc033804f13e2167406a80c386320f5a033c025008f098c0be806680770c640a94039889a00ac012c04f0186011c1318039002224c401d82c30fa60094a9b86c2807700ec02380b30186185c2bb86330fa21e74567804f04c600e449890f315a100ee027804704c6030c01c8931016600ec2be81d321e62bb201dc04f008e098c06180391262004401d8ba915d631c416186b10fa21f6c18992350e321ccc19d946516a1011e06880c3008e038c06182c30fa248d498a81f3014a033a071c0d10186191c1a540d181c631cc06182c30fa2191c06840e381860b0c3e880a503e648d498a8b548077030c01d82c30fa21e7401e806504c6191c0c781f3271e03464208c1c8077030c0328263007a00ec061806504c600f4068806b0c2a191c027889d16aa2a7c0bd859f12ca2cea068c0d101860194131804718e50346061806504c6033e061803d18e64cec3e88c190b3a48ca061c0c318ea07ec60f80c318ea168413d40c3983e030c2ce8c7e81872d5c061804f00d6061c5d783d706260c64a258262818725ac5ab80c3013e2cfca8340c395e22d5c4b5801704c60aec63f40b98b4654c205ac37100190286a4182c2813700ac5d4404f814200ac04d8a7903f602d41318647009e4ee42cd8a7c809f026c4b380a1005629e405a82630c8e1ecc0e7804f0019026e04d81b4816b0284015817d14f2070c4f640a1813602845d7809b175a0b0c3e8937f1705028605080b505860b9c3e840b5816a07cc0d78b5918fe167460f40b58bb202860e28a7e813748c404d806504c618540e883068137026c63a8b570582539c047818d0b42307a04dc06b16ae2bc40fb896b16b1019e01589ec809f29542c08e78808f00f4a0c859d165901063c08c29271e30ca012ca3d1422168c5684019886610741a78024801f038c020860f0cbe196c007804f040e347c0f08cee801f003c02080190cb6011c1f985d4808f030c02380410032183c32f860d0cb635e45e4840504ed003e023804100321974307865f0c1a184432d8fd30df6028413b89dd01a2003a023c611011216b403384e5013600f49fd80471205026e01e804701a2197432f865b0af1019e03380478c22010432e865f008d019e020806701a202e41f983e9013602d47198e2f1c26123499040b58c2218340de409b8c220224307860d1a16026ca0782ae80cf184400684af00ce4f2c7168e2480cf0e94020c0e50bda010406785f50172113c380806701d619fc0108bd880cf033c07280b90e02019c91640418032196c2e7829f0082079c1254041819e02e4072844f0fca0a7c2d684e50032183c32f860d0cb6010413780b5000a00f457f8bc9069234e46b08d5d1ad20ce476c40b59afa183c3068611179202249fd80b481cb030c07293cb1969039607280ed27964d4c70240ed8c22183c306800d06da0224075c4f7019d0396006860f0c220e2c9e48e00819f183430884cb019d038e00c865b0b9d033e00c80cf01c637441178e3281c7033c00c85031b9e08bc71740d18c2204aa067c60d0c22030c2658cb481871834308842c817300647e340418032183c32f865b03be0154103401981720104307860d103232ec01e8019040e2f2464d40b98c220104307838b0082003430686112632133470283d51c5d026e61c8cae808f101430940418172030c02080b90c1a0ed417c833d007a0b0c3e887d7246a1bbc0238d33019e026c21c40478c1e0b6c0a18da7003a4f148fe8d7d043e32ea020c611017202241da865d0cbe196c7ae80c3067a00f416187d70dde011c0958579019e06c40dc8d531c6605dc02040cf854617b42fa8d3305ea0c0c1088232808f0b0c3eb86ef0fa248d401e8f5d067a0a8c32e85ed0bea197c30880472a4a06c469982f50136084421c83030465011e7ae860f008d030e01e8dec8173183430780b900322f2205cc0190c1a183c3088207085a132c6bc409b8cba197c32d814b028a32ec9a88578801f2f24679400d819e026c072800f16ee0bdc006864f08222c82006c0cf001e03945bb80e3001a02e45e581c31491003e07280eb013648c45be80c304f2034400740eb81c602e404d860d0c9e04f4918938b0a2e4b8c45e805d2af253446ad40e583960032071c0e30fba026a071c09b01c6003417b80cf03962dda071c1310135037e759814b2065034605c809b0cde12845bc859b0345033e04d802b04f215d47b28f371991030e015809a8173198c3308655013602e40678523027a034456580c3128e301c6158b2681a3)))) (q (q (ReplayFast.packedGroup 6 0x4fc41840718b520c84aff85bf249a2444065830b06520362032c2f10019010e0e5808e8083002418780408033010c0b8813d0032012c0b1812c80330604008807b0032010c0b880910b4201940bb80c301ad019602181c502e1012e012816b0096010c0b8813d003202440d7804302e202ec0ac80650632035a032c019012206bc0d488db0302045c03281730a0e119c218404b803202440d7816b008605c406b8319030205740258070827b07140bb4011802204f204dc011013500260088008807f004401f41cd802256c2047c011011d07260088428838700441e541c18022290a07ec01101f9027e008809e837f00445e441bd8022331a0ddc011180506de0088c52836b004474741b180223a1a0d7c011280d06b6008959883530044a8841a5802253720d1c0111231068600888de833f00444ad419380222d3a0c8c0111625063e0088c0e831b004456c4189802230520c0c011186105f60088b8a82f7004452e41798022286a0bbc011151d05c60088bc082d7004462841638022254a0aec01118d9055e0088ae0829b004455b414980222c020a1c011178904de0088c34824300445b640dd802231ba06dc01118a9035e0088b688183004459a40b180222a92055c0111685029e00888b2814b0044515409580222a4a049c01115cd02460088c908113004453a406f802229a2021c01100f601ac09e806f151e010c6c48c51186220241b980b080f7004457e807b027a07f47478b5916d101ee0088c6d00f600646488953025a169c02594dd034501ee00888d1011d01960088019192254440129407026d006600880650032035c5e0406f802210ea032c011012604f400c8bc1007a2da498a87130e06392c6b6809e807b0044404401980224b7400894e716d20b040328bc1007a006409e831301721ac457e809f126201bc6188c5118da012c1a840658022019403d814918a10196008806518a201ee0088b690582023ca398c6c80cb0044a6e8afd16d2254c0968181027900f60088b6900320c4c0608016803300444a98019006e24c46368809186200946288c0109ce0c740a140378022005c747401980220f5c5ac8afd002e07f409e40138df619140dd40118032004c008806b05861f4491a80a503e64c54a6288e70d99004e00c8037007a0b0c3e892350026019201ec0190c5a00dc16187d1246a00f403d830f008202947c785ba80f723ec096950280cb02947c788e6807b1194316803d09350106676812c806f0b3c00cc2c30fa2004402081f30f3a006401b80908083004400c818f05861f440208b5d00ca2cba020c2c30fa200640208a4f176901962ce809080830b0c3e8801917da1b3427d803d063250340124037807a0064020933f14d62d72008c037011200440554037811201ec16187d100ca00644988037149e006416187d1246a071404a403780320194a22401983f6036c06e80370032029c09081d3029200f45c68b81170e4cec3e791b309da13cc5c4414980863622090c03d0bb207cc16187d10f3a4e3c0908b3281bb00dc00c80a700ca24c40908b04806f00dc06e803d0032029c59589310c3217641a381f323822cca01bc0dd006e2cda06ec0370242037460b861903b104862ec8c09058503760538931003100de01e933b0f9e46cc3e8879d003203742cd938f03e6176401b923316564eb438e40dd98261ad459940db807a20f200cc0dd05861f443b580890032003401284b9009212bc06d8c111c6e2ca206dc2c30bbe1f4200cc089076a0b0c3e892350fa6009406d8f4f0b3600647208b3680330b0c3e980dd1e9e1f4401e8e1b16522c147279189065e073400c40dd831e0b0c3e881f3007a1e749c780dd181a075c42040dd83e600f416187d126ea0dcc3ce938f1ec604744e6401980323a9206dc089034901fe19883b50c420ec401593970cfa0ccc16b82d900fe22d42e48859040e4f149209289049a020c37487d50f5501fe9cb82d305ae48c41da8621076200ac327807f103234fc2398121122501fe01583b5129a175433085a9040e104c2028e17141e036c1ab40438086195418682b704ee10140218655061a0adc137930f0981010e03f83250cae0c341a28405008501fe24995010cae093419b8043067a0b5c16c83ab04c2135c15a930b25f203743f285b925aa01fc21e85508283049c43f413d990e009409e8c631692052209ec141011e2a1409e81c1176d05065af8141011e0b04012925d1262312a09ec84b0279052622d91cd184d051e325845b0722187c3e24143896600320a0ce8f15ee2d6209ecb5f18b2318c6138c870c52009466984e7296207a43c385ad0e461ae433f413788ae27d206dc13d01b60f341db8fb3216e095489940db81b604dc1e08fad04aa42ca09ec13d02820eec89690af04aa3eaa0a0d135217e09547de413d9f6244c412a90b4826f42b412a8fa6826b3a5c26a8f068253018400640dba25e0f0489540d392da25a44b18f9312c1028606d8742808b2e8c0698b9f1702192405080451cf1028628786490b420284311812903f61f8a094c37306de012491e800c81a700ac050cba5134a02840948b9e8143034c05088cb0c5a04b6008817a81a7034c562862d0092268c08e8b1b286904a601e8ba305861f443ce81fb271d028651985d903e60282007c00f0429049e00783348243) (q (ReplayFast.packedGroup 6 0x47c04a405d83ee055a01ec03d07b1016e08c817a80af3cb447f8e9c807b02140068154803b14540068588802b005401580150186188c00e803d256e48f413482e30102082c34c80572a7a0e3c40a80d080af32c45fa401b8f12020c00d405193120af44be403d802a030c311923d004a00f436b88c702d900f600a80c30c46000427b9245082a1de413492b7003a0e3c04080d0803b0054061862306d200741c2805d00a2016c02b86d711ca000495b826909fa534420a802524620204063816d0ef200f4056850b19ba032c13682a300c229bc5128a87103628da065c64b15ae28543f184ba818f007492195b6807b23540418836802b0da400a8001004200440d48019007a0672010c1fb0021005606195f9004238242d39245082a00540d540c587660af2061c0c3013e01ec061809f070615d400840c38186073c03d40c3a6f613149188061005627dc0e58bb2817313ac27380dc811b063409b86470119029e1da839e801b0f0400640a38896003204ec3bd001902661e1800c812f0f3c006407580ea0032042c3db0019020e1e4800c80ff0f14006407980f2003203dc57b001901862c0800c80bf0f34006405587760032026c3d50019012e1cc800c8053198c01440378c9e053a016c02b025900a633080a2804f00040908853039a06dc70a81c080430004013401b8186006c7c5824f1f2d006e1068252802f05e40e2814c801f004428681bf287100261b7800c80030c140128009005648c40008017001e52e200bc64b002e006c0e58985078e27fa00dc29d156a2eec5888e4b252e56aa00bc9f903962ed2007c3310c52193c00d8931001d0006004923100560cc400b80012512081c00d84ba8003005c01480210c52002431e9215246200ac0008331060a193c20980e123b20b5c16d82d50036045408881cf08e611d400686db009a0f64470802d0af60ce4842402d80f218047504029801248c401584ba804318a40049215246200ac00088b50baa253433084bb080a283c91e86128037002431480010b5200ac327830f12622fd40898054802f000400b85a90baa111c2e785ad0a1e166c3148009242a128491880250c960c147a087c70afe1d6c272823528960ccc00d8e4b00bd006e00083311172020a00bc59b0c5200249188025060a005c065864b0d861d6c00d81cb1c962aca00dce4b1305005e004802b040e48c406a801703962a5200bc305004a192c00b83c71661005e012864b0b361f8437c86d30e72143c0008407034e4b54a1b809d0b5a10ba004c0250c9618a4182809f00320024008859b002e006c05880b90fc217a437c8021048a543c8e6401b80320024008859b060a3a2c04f4017800216a42e785ad00320c1404f8513004a005c189944b09ca13e405e801b058200a406281b102be051c26e81888053009400c8305013e144c00085a90b9e16b400d80090022166c19886290c9e24c40078b5903e62fd200dc1930476030200bc0010b52173c2d6801900120044a1b884b00320024008859b004a101c07e81bd07ae0722004c001004a005c0c3944b0626006c00b818728960ccc19885a703de0004041800880374a643c280a704be06c2000c025060a0a8c000802b002e061c425809f00320ae4a258513062634240d080a703460cec22d861f2c021cb2000c025060a006c0008029246200b404b80370096013606a8981185626a2025d25d03960b04586403796ba1d5c4fc402d806e07ec0168b1103962662016c2c1262a1c4c381802d15be49744c2402da7da00b44ff403783f6166c325802d0f760352016c1cb00920df4a854029800200da010c18d01960302000c01b004a192c1828001013e012c008859b03f601ea000c629242a0ae4425824d0036009419883050c9e04440148a2f163234242e381b300420afc016814102b6036470b8173009a20dc4448a65088a480c14480990002031c06a4001823600040b09276809b034c0e5804528e60122016c2b90c5216a40148d092896139400d83310c9e0c140888b1900420b1c15f813b0b5a06cc2e38a2f242a1324007884b01ae01340168175242a13241da84a1004a018406a807f010a025ca1e89f913ee29444e4408583f6395429a407f8cd201fc73180970aea276203fc07f045a089c181902a80ff3bcc11083611d7e32a4749406187b201840a881451cea088473b4061877e08b4623404d8b520c14132820b0d56065c67d402da972017c23c84ba8053006c31483310c9e0c14088924111721034014401b8c520c140268061003600b409e8085039e0e3c206812880c301fc314804d1096193c6c483051632171c0939215039e00341d8881900c211fca5c805f09760b7c2bd8e5701a9049e04f8011003215d40fd943a80ff01fc01bc03700220c1404f80250c96049a03fc629060a48c490a863d039e17bc00684f900fd00a600d8029025e001493e8422827b001405380191cae0042093c1bf00f503661f583b081af188401583050c9e049c79d942b19f5033e06783f4819707f498a87130e1a1ca496c82c103b5030e8448f7304a2426205dc40700490246224800c80e30124035c1c500dd004e038884b09ee06ec035830b056e16a400980b30742003404784cf097e01e47944013861601ac2d485b90026252203dc5750a5d01c6aff8071056e16a42ea924d089e) (ReplayFast.packedGroup 6 0x24002807700e6000c0358017052200ac022c0f50436156c91484c507f900ae0008009004215140018005002e189403582d70522018c039802b247a34a4a158f9d11ae17342d486a90046033412190a92182043c85e4017801244d403b8073045a4274694883505d2161c2d5801725c633ea002c22300ba0014022405581ee174a022c22f045242fa002c003054601dc117800521fe005e00481df1a5220d42d5853706fe005c311813901d60c3c0b28bc6802f00240ef805908ba18940754005801201ac03b807307fa43fc1fb86391a5220d42d582d525c60392001c0092046000c01580051cd608b400b400580120084001902300fe400c2f7802b000a03a49d38ffd0442005e1038fec8007408c0b4800100aa017c1878003004a4b5492981b9203a3fa426a9020800716a42e685d50002011481180031ffa08841138fed002e39aa001c8d709ee000a02ac0210012011402a806b010211545639215094211ac3b5879129850116811807f001200ac0008021008a072c4f189eb03f6019a03fc225045e08ac7fe8e6b04fa3fb202ac009039e408c046901701c201fc02a901f1c2e4052046d353202a013497e8e6a8113128403e4081804201240388081011215c44e9408986320352040c0210396012203ed215001101c6a23800880df0084022406d80da43fc116822b1d8e4d441bb406d8442087c10e8f2726a244d2035c1310011017e01086e680bb073c0044057816a05fa01fc05700ba003401f405d9e2e3c4426a8e9880b7002481d80e706bd014e793814b20a1010e64580cb009a01547554041809a0154789403ba31a0274793403986a613bc02f8588803b00741a94027804e00b401c803b009a00fe05d8e9a807745dc26a906c8073021402f8134805b00b4042805f1e1900b6792804d22f9009e02b8f71012e03f2010d2310011007e275958680334dec004401785f633ba008c66f0011003e015800980120044020801680130024007817d0012003c0a68017034200442d28001028600b400c8024801f00940d2800e803300240e4801f000202e404f94d70031007e0088053002d003e0078011002e007c000819f01ba02e4016845b0fd6025200fc0010241003e0088017001e064c30e84f10f9606b4afc8026801f192c008801706320aac0d1800f005a0222008c0430021004e2d0803a80230024000814302fa0644008864700d9003e32987230d86484417940098002017400981bf00d6016c01f8009054600640d4802119d246fc11c80a48013004c007800900d601740df82070c5600fc0378039003e009405c84f7218a42841178eb2803f477c00f8025049202e427b8f7921420944848403980ba005c009800f001204f403581bf040e18ac037805b017e0c8422780ef048e198403e80ff090a00e46d6406f811e4b3c0578f6127ca00941fb80bd0486106c2e980b90ab2040c06f406b80ba016c0108017002601740df801109c200640ba805b007e0cdc0d4801700d6064c09081cd0c3a0a54aab87a9277202b42da955c80d756ac16082390e264e1c0898729084a34ea004c01300ba0044030808d00ba004403080090221017600780170026014a02dc013034900fe00b8013001e052401f8053abf2214a01fc0130022191c0c68bff0e2e06fc98a80b080770024959400f802600ec00785a7092e146c9cd803e8077003c00b8001035200ec0298389266600fe0078001035200ec00b85a72af200fc0124053802e169cabc9505004a02dc01fc01924ce02e427b919d007e448a01dc09f002e0014016803b00ba54149ca802503e618140298487082e0694047805b2771017600b838300f500ee00b8005005a2f9c3b8863500f5003e00081a9002606d404f8011001e15d404f4017802e034c009803b00ba02aa01dc03b023a023a01dc0010352005c00980d3038500e60d48710802f00ec037806b002e034c32687e125b248cc39782c100022d6403880db0072055a038c0d316b21934369873f0fc24b64919872f0582000418a80dd0072024a037c0170002034c055812105fa01ba035c0d3002e01ac17e808e80d700ec055806b00e100ee00081430c8e012400b80d3008a11543cd40178002005c01d814d0286191c02480d302fa1f8437c80808077000400b81430c8e034c9df8190802f000400b803b0156036c160831900d624f40ab406b8002036c18c80d307ad00ee00080170352034c03585a9061e1f8437c803b010316a41b4800106e600447fd8543013e2cfc00c81b7048a009201dc1a9026e00ec060406b81a600040d4954306d201ac9638b59013601be054819280d707cca8281be802f0004069806f00d6005c0408b410c8e178c06b809509461c7a040c00101a602043239543038a0224054809481af191c06e406f8002034c0d480d701b602ac0b3806e81af00040d480d30d861db408a80d71b9a064a08ac0d3284600040d485a901a6020408f83190362054a069c025022a034c0604115822a034c0c7411585824974047405d80ba2d62089d5ab03ee08f2040c08101b504460088749003103f683991a309aa4662070ce6b2046020c80b40bb9e3a1354792405b8032016c05d949a81b3000488740d7814a047c05540d38b3a0062010c0c100422d6201fc407007d032e754814b205d030e1d994f0815b114c31380248103))) (q (ReplayFast.packedGroup 6 0x2e001806f0012000402483730176128c942876b263a0232003c00300de002400080490162001c1b980bb0946006a003d4c50006012417e800680130204001800500ee0254024809d01120474099808e800b000c005804900120014007809f0002020402c85a9011209640018049030a01ba005c1cb001e000400289fd13f2009410489c8801300140048001001e27f40e580588013003c00580050012003418c80d50396002a006c0130c3603e433a82a70fe61fd44c092350ebe047416682d10bce08aca0a400b801e001403980130056042c04a4009800a00240018005001e0aca004c0030092004c30d9225001e2cf2002c003000a00242cd85a11819002600485750c8e3322004c005000615d40fd800100123042002c0050002047400589d103f615d4004400b800a04740fd85750c8e329ca1d89cc801316840174005801200040fd83a30aea07ec7b1850d0ca23cfc00282d106d60dd438687150e7e002c6e689ea80171fcc3d3861b002619cc2aa800b001a11546e5400b858a11643464009813e000404480090aea07ec7b182810a1a002c298836b06ea176c16887150e7e4c742358459182e00363f987a7002619cc2aa8557088201a410980a1014d002e3d187a50e7e1c5ca3b40098aea143405a8844800f019c0fe8342800b018402b40038002017400c84a1004a13dc00180050012001c00780ad00c207ec8c190c5012e3f4c796400989ce13ac172806e800f02ac02f845b018a0194abd8585015d001600c80250006001427b84a108fe1a1c23d8007088e0dec70480150156017c2738571018a01947e08f2d23264674061828d0886109c1cb80630f41001e00c847b0d0e11fc0128003000a12841bd84f70156017c30e84e70012056492992812a9638740618d55006a066c14684910146001c0064005882a19b40028027122a48fa002c3ff0942111ca6f80aa80074b540018019002e05d401284f708ca002c9298005003a00541ec801f1e5a415c814807502de03cc5d8401d9b461b5c0e3400582460012005c0030dae138400180250032005c27b877900420c3c331801d001605cca9e804f1b46181429d82070046010c00f90c51d660134858400b89c2000c0128019002e13dc3bc802108fe11d409287bd0316002a010c05b0165002e00c8017003a009427b87790006111c27084a1013e0654187800f11ca043405b80ed0046379400580430b5a014200ec0030032005c270802509ee33ac8f280330062117c1b18dbb000a00a43bc8cff008200ec10c80b710b1001636b92428007006400b84e1004a13dc01e801d006e045c23f84750246000c01c80050122490c0c180c9017a02cc1d880a5004200ec0169138806f00742708dbb23c900760078019002e009c239847f003a138427b809f019e244c01b80d11cd21384013819906aa198c06080c7071d00f600c80170cda10540134035806a00344174035807a20ba009c09f00fa128400780550b5e191c035807b006a01e44fc8013139900d62d685af00aa151404f807d094201ac036807b07623c6401a804b007e3c0c18c8b4c80db021c40c83a501b101ae007805d00d615d40e589f880d7072c4fc89db139a0d6c4f340558b5e01fc02a806f009601ec2a285ad00f200641d88f19116a20642e940558b5e027c007805d00fa012403784a100aa4c743b7876b0e064a142cc8e4b012901560078647010202342ba8e78807700ec035403f85ae01aa01bc2d500d5009e1fb8128804313ac5fc401b8c8e506c08e80a91389003600d800d010a399a00dce710132406a004c03f0012468c041918a8017006c00540178df6385c04392eb017a2882004c03f013202148c2919309aa41c2002c0270049000e0108011004a01ac002801700064bac2c480b9004211fc23a8009020211f40718607020e00eca65837b0082000497580090cda162427b80272486060c06480bd0166029401b404181160fd201bc06b0b12002401d8412802f001426480368013005c004403b85aa03ea01bc011004301ac05c807d000600141d892eb002e4ef40044017808200ea004cf0922fe020c8b8400580ba000c0029351025621fc202810520761752002c00900060014007839300da3aba004c00300121f249a880bf0042017443f92290212041c02a821a8013000c002805d001e005c03580371a523abc2c482d5042e04ac01180092be603dc2ad83f6801352a42c480088047032c0114037852248a410d4021804200da065c0210c01030601093008177008413840b980422b1a05bc02115e902c60108cf8815f0084a5c40ad804212ea004c395001102ae010886c814b0084354409f8c4a002204ec6230011026e0108b8c812b00845da404980420122049c021170d023e0108b84811b00844d04081804226a203fc021135901de0108bb280e700845584067804225d202cc0211771014e0108bc2808b00845df402b80422c3200bc00f1a523abc773822b1e4d0016001807300ee001400b8021001201ac563800f072603c4262855b07f9005e036907f044e42fa002c00500d6005c01582db029640fa015c00900ee01cc001806b0c4a0b5401580450ab603446fa80fb1f390116004806b000601cc03b80170056189416d83fd07ee157407580090006131470c807300a608b40a59030805700241488044802f) (q (ReplayFast.packedGroup 2 0x2742001c003000e003c0548599030a285c3b5839c800f003c4f189e703f637e44e24003801e001c00181fb16b20352001c0031c8d002600189de800f000c4eb4005800601bc00480010092001400385a9004a002c0068093008e0112006c00300de012400884a124021da43b5877d250a46a404d840700a5) (ReplayFast.packedGroup 0 0xe2003c00281cb001e000400189fd13d600240fd8a07093e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36751 : (runProg 6 (evenMask 217) (s36751,get4 s36751 0) p36751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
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
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h93 h102 h103 h107 h109 h112 h116 h117 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36751 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3966,Z7114,(R u1 Z4 1)⟩,⟨Z897,(R Z4896 u76 76),Z897,Z897⟩,⟨Z1873,Z5700,Z1873,Z1873⟩,⟨(R u121 Z2959 121),Z6602,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z189 u76 76),Z4251,Z7497,(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),(R Z5035 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R (R Z5834 u109 109) u117 117),Z2180,Z2180⟩,⟨(R Z3260 u128 128),Z6756,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4551 u102 102),Z7627,(R u1 Z405 1)⟩,⟨Z1464,Z5312,Z1464,Z1464⟩,⟨(R u48 Z2459 48),Z6136,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3530,Z6849,Z3530,Z3530⟩⟩,⟨⟨Z683,(R Z4778 u76 76),(R Z7813 u116 116),Z683⟩,⟨Z1746,(R (R Z5599 u102 102) u107 107),Z1746,Z1746⟩,⟨(R u20 Z2682 20),Z6398,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3737,Z6965,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4008 u76 76) u102 102),Z7164,(R u65 Z23 65)⟩,⟨(R u20 Z974 20),(R (R Z4970 u93 93) u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1928,(R (R Z5731 u102 102) u109 109),Z1928,Z1928⟩,⟨(R u121 Z3045 121),(R Z6668 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z268,(R Z4400 u93 93),Z7519,Z268⟩,⟨(R u71 Z1175 71),(R Z5230 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3355,Z6794,Z3355,Z3355⟩⟩,⟨⟨Z462,(R Z4630 u109 109),(R Z7683 u116 116),Z462⟩,⟨Z1577,(R Z5527 u93 93),Z1577,Z1577⟩,⟨(R Z2556 u117 117),(R Z6194 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3595,(R Z6872 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4827 u76 76) u102 102),(R Z7844 u116 116),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1788,(R Z5620 u107 107),Z1788,Z1788⟩,⟨(R u62 Z2789 62),Z6434,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3780,(R Z6998 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4044 u76 76),(R Z7246 u116 116),(R u1 Z40 1)⟩,⟨Z1047,(R Z4991 u102 102),Z1047,Z1047⟩,⟨(R u7 Z1995 7),(R Z5762 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u116 116),Z6715,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4429,Z7560,(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5250 u109 109),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u48 Z2261 48),Z6030,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3415,Z6810,Z3415,Z3415⟩⟩,⟨⟨(R u91 Z531 91),Z4691,(R Z7738 u28 28),(R u91 Z531 91)⟩,⟨(R Z1654 u128 128),(R (R Z5547 u93 93) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2611,Z6252,Z2611,Z2611⟩,⟨Z3642,Z6893,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z770 16),(R Z4847 u76 76),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1824,(R Z5648 u117 117),Z1824,Z1824⟩,⟨(R u120 Z2860 120),(R Z6486 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3833,(R Z7034 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z88,Z4115,(R Z7333 u28 28),Z88⟩,⟨Z1108,(R Z5013 u109 109),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z5802 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z6737,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4466,(R Z7589 u28 28),(R u7 Z344 7)⟩,⟨(R u91 Z1378 91),Z5275,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u126 Z2393 126),Z6080,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,Z6830,Z3471,Z3471⟩⟩,⟨⟨Z618,(R (R Z4740 u76 76) u102 102),(R Z7763 u28 28),Z618⟩,⟨(R u65 Z1700 65),(R Z5576 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3689,Z6924,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,(R (R Z5672 u107 107) u109 109),Z1845,Z1845⟩,⟨(R u57 Z2943 57),(R Z6552 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3873,Z7059,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u76 76),(R Z7128 u28 28),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),(R Z4903 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R (R Z5708 u102 102) u107 107),Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z6622 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4376 u93 93),Z7505,(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R Z5047 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z5859 u117 117),Z2187,Z2187⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4567,Z7634,(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5512 u93 93) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6150,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3547,Z6858,Z3547,Z3547⟩⟩,⟨⟨Z687,(R Z4783 u76 76),Z7823,Z687⟩,⟨Z1758,(R (R Z5604 u102 102) u117 117),Z1758,Z1758⟩,⟨Z2731,Z6408,Z2731,Z2731⟩,⟨Z3753,Z6973,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4016 u76 76) u107 107),(R Z7170 u116 116),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R Z4975 u93 93) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1936,(R Z5742 u102 102),Z1936,Z1936⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6684 u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z294,(R (R Z4405 u93 93) u117 117),Z7534,Z294⟩,⟨(R u20 Z1194 20),(R Z5236 u102 102),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u48 Z2247 48),Z5996,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3375,Z6798,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4635 u109 109) u117 117),(R Z7703 u116 116),(R Z488 u76 76)⟩,⟨(R u91 Z1585 91),(R (R Z5532 u93 93) u102 102),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2576,Z6208,Z2576,Z2576⟩,⟨Z3611,Z6878,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z720 7),(R Z4832 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R Z5626 u109 109),Z1794,Z1794⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6444 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3787,Z7010,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,Z7266,(R u1 Z44 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z4997,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u48 Z2041 48),(R Z5775 u117 117),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6720,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4435 u107 107),Z7567,(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5256,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6046,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3424,Z6814,Z3424,Z3424⟩⟩,⟨⟨Z550,Z4704,(R (R Z7746 u28 28) u116 116),Z550⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5553 u93 93) u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2619,Z6264,Z2619,Z2619⟩,⟨Z3649,Z6897,Z3649,Z3649⟩⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R (R Z4853 u76 76) u102 102),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨Z1828,(R (R Z5654 u102 102) u107 107),Z1828,Z1828⟩,⟨(R u120 Z2914 120),Z6500,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3840,Z7041,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4200 u93 93),(R Z7359 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z5019,Z1115,Z1115⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5809 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3211,Z6742,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),(R Z4484 u109 109),(R Z7593 u28 28),(R u71 Z366 71)⟩,⟨(R u91 Z1386 91),(R Z5284 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u48 Z2403 48),(R Z6094 u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3503,Z6835,Z3503,Z3503⟩⟩,⟨⟨Z625,(R Z4745 u76 76),(R (R Z7768 u28 28) u116 116),Z625⟩,⟨Z1712,(R (R Z5582 u93 93) u117 117),Z1712,Z1712⟩,⟨(R Z2662 u116 116),Z6366,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,Z6928,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4874 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1851,(R Z5678 u107 107),Z1851,Z1851⟩,⟨(R u57 Z2947 57),(R Z6558 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3877,Z7063,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3995 u76 76) u93 93),(R Z7136 u28 28),(R u1 Z15 1)⟩,⟨Z917,Z4927,Z917,Z917⟩,⟨Z1895,(R Z5716 u102 102),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6644,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4384 u93 93),Z7509,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5053 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2198,(R Z5871 u117 117),Z2198,Z2198⟩,⟨Z3326,Z6765,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4590 u107 107) u109 109),(R Z7641 u116 116),(R u65 Z430 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5517 u93 93) u117 117),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2516 57),(R Z6162 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3566,Z6863,Z3566,Z3566⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z4817 u76 76) u93 93) u107 107),(R Z7828 u116 116),(R Z700 u80 80)⟩,⟨Z1762,(R Z5609 u109 109),Z1762,Z1762⟩,⟨Z2741,Z6416,Z2741,Z2741⟩,⟨Z3759,Z6979,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4030 u76 76),Z7210,(R u65 Z32 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z4980 u102 102),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z1950 u46 46),(R (R Z5748 u102 102) u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6700,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4415 u93 93),Z7543,(R Z298 u102 102)⟩,⟨(R u120 Z1212 120),Z5241,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2252,Z6008,Z2252,Z2252⟩,⟨Z3382,Z6802,Z3382,Z3382⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4646 u109 109),Z7713,(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1597 91),(R (R Z5537 u93 93) u102 102),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2584 u58 58),Z6224,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3616,Z6884,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R Z4837 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5631 u109 109),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2837,(R Z6456 u28 28),Z2837,Z2837⟩,⟨Z3805,Z7017,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4084,(R Z7285 u116 116),(R u65 Z65 65)⟩,⟨Z1079,(R Z5002 u102 102),Z1079,Z1079⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R Z5784 u117 117),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u62 Z3181 62),Z6725,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4446,Z7579,(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5260 u102 102) u109 109),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6056,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3430,Z6818,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z557 16),(R Z4714 u117 117),(R (R Z7752 u28 28) u116 116),(R u16 Z557 16)⟩,⟨(R u1 Z1672 1),(R (R Z5560 u93 93) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2629,Z6284,Z2629,Z2629⟩,⟨Z3661,Z6905,Z3661,Z3661⟩⟩,⟨⟨Z811,(R (R Z4858 u76 76) u102 102),Z811,Z811⟩,⟨Z1832,(R Z5661 u102 102),Z1832,Z1832⟩,⟨(R (R u120 Z2928 120) u128 128),Z6522,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3859,Z7048,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4212 u102 102),(R Z7381 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1125,(R Z5024 u107 107),Z1125,Z1125⟩,⟨Z2163,(R Z5823 u109 109),Z2163,Z2163⟩,⟨Z3231,(R Z6746 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z387,(R (R Z4523 u102 102) u109 109),(R Z7603 u116 116),Z387⟩,⟨(R u91 Z1391 91),(R Z5290 u109 109),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,Z6108,Z2413,Z2413⟩,⟨Z3517,(R Z6841 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4750 u76 76),Z7798,(R (R Z650 u93 93) u109 109)⟩,⟨Z1726,(R Z5589 u107 107),Z1726,Z1726⟩,⟨Z2668,Z6376,Z2668,Z2668⟩,⟨Z3713,Z6948,Z3713,Z3713⟩⟩,⟨⟨Z859,(R (R (R Z4879 u76 76) u109 109) u117 117),Z859,Z859⟩,⟨Z1859,(R (R Z5683 u109 109) u117 117),Z1859,Z1859⟩,⟨(R u121 Z2951 121),(R Z6568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3881,(R Z7093 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4000 u76 76),Z7155,(R u65 Z19 65)⟩,⟨(R u91 Z961 91),(R Z4933 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5726 u102 102) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3021 57),Z6656,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4390 u93 93) u109 109),Z7515,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5224 u93 93) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2207,Z5968,Z2207,Z2207⟩,⟨Z3341,Z6772,Z3341,Z3341⟩⟩,⟨⟨(R u26 Z452 26),(R Z4616 u107 107),(R Z7671 u116 116),(R u26 Z452 26)⟩,⟨Z1557,(R Z5522 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,(R Z6867 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7835 u116 116),(R Z704 u80 80)⟩,⟨Z1773,Z5615,Z1773,Z1773⟩,⟨Z2772,Z6424,Z2772,Z2772⟩,⟨Z3769,Z6986,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4035 u76 76) u117 117),(R Z7217 u28 28),(R u1 Z36 1)⟩,⟨Z1032,Z4986,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z5755 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3107,(R Z6710 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z318 71),(R Z4420 u93 93),Z7552,(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),Z5246,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2256,Z6020,Z2256,Z2256⟩,⟨Z3388,Z6806,Z3388,Z3388⟩⟩,⟨⟨(R Z514 u27 27),Z4676,(R Z7730 u116 116),(R Z514 u27 27)⟩,⟨(R u16 Z1614 16),(R (R Z5542 u93 93) u107 107),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2605,Z6238,Z2605,Z2605⟩,⟨Z3633,Z6889,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4841 u76 76) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z5642,Z1820,Z1820⟩,⟨(R Z2849 u56 56),Z6472,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3823,(R Z7025 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,Z7309,(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),(R Z5007 u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2093 57),(R (R Z5791 u107 107) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3199 126),Z6732,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4455 u117 117),Z7584,(R u7 Z340 7)⟩,⟨(R u91 Z1373 91),(R Z5266 u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2316 u46 46),Z6068,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3446,Z6823,Z3446,Z3446⟩⟩,⟨⟨Z599,Z4731,(R Z7756 u28 28),Z599⟩,⟨(R u65 Z1692 65),(R (R Z5565 u93 93) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6350,Z2651,Z2651⟩,⟨Z3668,Z6919,Z3668,Z3668⟩⟩,⟨⟨(R u1 Z827 1),(R Z4863 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,Z5666,Z1836,Z1836⟩,⟨(R u57 Z2939 57),(R Z6544 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,Z7054,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4239 u117 117),Z7490,(R u20 Z161 20)⟩,⟨Z1129,(R Z5030 u109 109),Z1129,Z1129⟩,⟨Z2171,(R (R Z5828 u109 109) u117 117),Z2171,Z2171⟩,⟨(R Z3235 u64 64),Z6752,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4539 u102 102) u117 117),(R Z7616 u116 116),(R u1 Z396 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5302,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R (R Z2449 u103 103) u107 107) u109 109) u112 112),Z6124,(R (R (R (R Z2449 u103 103) u107 107) u109 109) u112 112),(R (R (R (R Z2449 u103 103) u107 107) u109 109) u112 112)⟩,⟨Z3524,(R Z6845 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4773 u76 76) u102 102),(R Z7806 u116 116),(R u16 Z654 16)⟩,⟨Z1735,(R Z5594 u117 117),Z1735,Z1735⟩,⟨(R u20 Z2675 20),Z6386,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3719,Z6956,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4890 u76 76) u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1868 u116 116),(R Z5694 u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,Z7098,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3974 u76 76),Z7123,(R u1 Z5 1)⟩,⟨Z909,(R Z4897 u76 76),Z909,Z909⟩,⟨Z1874,Z5701,Z1874,Z1874⟩,⟨(R u121 Z2960 121),Z6610,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4370 u93 93),Z7498,(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R Z5043 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,(R Z5837 u109 109),Z2183,Z2183⟩,⟨(R Z3261 u128 128),Z6757,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4554 u107 107),(R Z7628 u116 116),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R Z5509 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 (R u16 Z2461 16) 48),Z6138,(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3531,(R Z6854 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z684,(R Z4779 u76 76),(R Z7815 u116 116),Z684⟩,⟨Z1752,(R (R Z5600 u102 102) u109 109),Z1752,Z1752⟩,⟨(R u20 Z2686 20),Z6400,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3738,(R Z6969 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4010 u76 76),(R Z7165 u116 116),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),(R (R Z4971 u93 93) u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1930,(R Z5738 u102 102),Z1930,Z1930⟩,⟨(R u121 Z3046 121),Z6672,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z269,(R Z4402 u93 93),(R Z7520 u116 116),Z269⟩,⟨Z1182,(R (R Z5231 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u48 Z2243 48),Z5988,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z4632 u109 109),(R Z7685 u116 116),Z473⟩,⟨(R Z1578 u27 27),(R (R Z5528 u93 93) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2560,(R Z6196 u28 28),Z2560,Z2560⟩,⟨Z3596,Z6874,Z3596,Z3596⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4828 u76 76),(R Z7846 u116 116),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1789,(R (R Z5621 u107 107) u117 117),Z1789,Z1789⟩,⟨(R u62 Z2790 62),Z6436,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3782,(R (R Z6999 u28 28) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4046 u76 76),(R Z7253 u28 28),(R u1 Z41 1)⟩,⟨Z1049,(R Z4993 u107 107),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R (R Z5764 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6717,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4430,(R Z7562 u116 116),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5252,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2262,Z6032,Z2262,Z2262⟩,⟨Z3417,Z6811,Z3417,Z3417⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4692,(R (R Z7739 u28 28) u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5549 u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2612 u116 116),(R Z6254 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3644,Z6894,Z3644,Z3644⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4848 u76 76),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1825,(R Z5649 u117 117),Z1825,Z1825⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z6488 u116 116),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩,⟨Z3835,Z7037,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4116,Z7337,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z5015,Z1112,Z1112⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5805 u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3208 126),(R Z6738 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4473,(R Z7590 u28 28),(R u71 Z361 71)⟩,⟨(R u91 Z1379 91),(R (R Z5277 u107 107) u109 109),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2396 u102 102) u109 109) u112 112),Z6082,(R (R (R Z2396 u102 102) u109 109) u112 112),(R (R (R Z2396 u102 102) u109 109) u112 112)⟩,⟨Z3472,Z6832,Z3472,Z3472⟩⟩,⟨⟨Z620,(R Z4741 u76 76),(R (R Z7764 u28 28) u116 116),Z620⟩,⟨(R u65 Z1701 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,Z6360,Z2659,Z2659⟩,⟨Z3690,Z6925,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4870 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,(R Z5674 u107 107),Z1846,Z1846⟩,⟨(R u57 Z2944 57),(R Z6554 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3874,Z7060,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),(R Z7133 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4924,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,(R Z5711 u102 102),Z1888,Z1888⟩,⟨(R u121 Z2964 121),Z6632,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z194,(R (R Z4379 u93 93) u102 102),Z7506,Z194⟩,⟨(R u7 Z1148 7),Z5049,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,Z5862,Z2188,Z2188⟩,⟨Z3320,Z6761,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),Z4583,Z7636,(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),(R (R Z5513 u93 93) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6154,Z2507,Z2507⟩,⟨Z3550,Z6859,Z3550,Z3550⟩⟩,⟨⟨Z695,(R (R Z4814 u76 76) u93 93),Z7824,Z695⟩,⟨(R Z1759 u102 102),(R Z5606 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2735,(R Z6410 u28 28),Z2735,Z2735⟩,⟨Z3754,Z6975,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4018 u76 76) u109 109),Z7202,(R u65 Z29 65)⟩,⟨(R u20 Z983 20),(R Z4977 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1937,(R (R Z5743 u102 102) u117 117),Z1937,Z1937⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6688,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4407 u93 93) u117 117),(R Z7537 u116 116),(R Z295 u102 102)⟩,⟨(R u20 Z1199 20),Z5237,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u48 Z2248 48),Z5998,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3376,Z6799,Z3376,Z3376⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4636 u109 109) u117 117),Z7705,(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1586 91),(R (R (R Z5533 u93 93) u102 102) u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2579,Z6212,Z2579,Z2579⟩,⟨Z3613,(R Z6879 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z4833 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5627 u109 109),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u126 Z2816 126),Z6446,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3789,Z7011,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,Z7267,(R u65 Z62 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4998 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u48 Z2048 48),Z5777,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6722,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4436 u107 107),(R Z7568 u28 28),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5257,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6048,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3425,Z6815,Z3425,Z3425⟩⟩,⟨⟨(R u16 Z551 16),Z4706,(R Z7749 u28 28),(R u16 Z551 16)⟩,⟨Z1659,(R (R Z5554 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2620,Z6268,Z2620,Z2620⟩,⟨Z3651,Z6898,Z3651,Z3651⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R Z4854 u76 76) u102 102),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1829,(R Z5657 u102 102),Z1829,Z1829⟩,⟨(R u120 Z2920 120),Z6508,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3841,Z7042,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R (R Z7360 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,Z5020,Z1118,Z1118⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5810 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3228,Z6743,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z367 71),Z4508,(R Z7594 u28 28),(R u71 Z367 71)⟩,⟨(R u91 Z1388 91),(R Z5286 u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u48 Z2404 48),(R Z6096 u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3505,Z6836,Z3505,Z3505⟩⟩,⟨⟨Z626,(R Z4746 u76 76),Z7769,Z626⟩,⟨Z1720,(R (R Z5583 u93 93) u117 117),Z1720,Z1720⟩,⟨(R Z2663 u116 116),Z6368,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z6929,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4875 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,(R Z5679 u107 107),Z1853,Z1853⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6560 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3878,Z7064,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3996 u76 76) u93 93),Z7146,(R u1 Z16 1)⟩,⟨(R u20 Z921 20),(R Z4929 u109 109),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1897,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1897,Z1897⟩,⟨Z3018,(R Z6646 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4386 u93 93) u107 107),(R Z7510 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),Z5056,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z5956,Z2200,Z2200⟩,⟨Z3328,Z6766,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4592 u107 107) u109 109),(R Z7648 u28 28),(R u65 Z431 65)⟩,⟨Z1553,(R Z5519 u93 93),Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6164 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,Z6864,Z3568,Z3568⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z4818 u76 76) u93 93) u109 109),(R Z7830 u116 116),(R Z701 u80 80)⟩,⟨(R Z1763 u102 102),Z5611,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2743,Z6418,Z2743,Z2743⟩,⟨Z3760,(R Z6980 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4032 u76 76),Z7212,(R u65 Z33 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4982 u107 107),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1981 7),(R (R Z5749 u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6702 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4416 u93 93),(R Z7544 u116 116),(R u7 Z305 7)⟩,⟨(R u120 Z1217 120),Z5242,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u48 Z2253 48),Z6012,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3384,Z6803,Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4647 u109 109),(R Z7716 u116 116),Z493⟩,⟨(R u91 Z1598 91),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2585 u58 58),(R Z6226 u116 116),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3619,Z6885,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4838 u76 76) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5638,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2839,Z6460,Z2839,Z2839⟩,⟨Z3806,(R Z7020 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4086 u107 107),Z7287,(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5003 u102 102) u107 107),Z1082,Z1082⟩,⟨Z2083,(R Z5785 u117 117),Z2083,Z2083⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6726,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4448,Z7581,(R u7 Z337 7)⟩,⟨(R u91 Z1368 91),(R Z5262 u102 102),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2306,Z6060,Z2306,Z2306⟩,⟨Z3441,(R Z6819 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u16 Z559 16),(R Z4716 u117 117),(R Z7753 u28 28),(R u16 Z559 16)⟩,⟨(R u1 Z1677 1),(R (R Z5561 u93 93) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,(R Z6286 u116 116),Z2632,Z2632⟩,⟨Z3663,Z6909,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4859 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5662 u102 102),Z1833,Z1833⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6524,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3860,Z7049,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4223 u109 109),(R Z7390 u116 116),Z141⟩,⟨Z1126,(R (R Z5025 u107 107) u117 117),Z1126,Z1126⟩,⟨Z2164,(R (R Z5824 u109 109) u117 117),Z2164,Z2164⟩,⟨(R Z3232 u64 64),Z6748,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4524 u102 102) u109 109),Z7612,(R u1 Z389 1)⟩,⟨(R u91 Z1392 91),Z5298,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,Z6114,Z2418,Z2418⟩,⟨Z3519,(R Z6842 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4770 u76 76) u93 93),Z7799,(R (R Z651 u93 93) u109 109)⟩,⟨Z1729,(R Z5590 u109 109),Z1729,Z1729⟩,⟨Z2669,Z6378,Z2669,Z2669⟩,⟨Z3715,Z6952,Z3715,Z3715⟩⟩,⟨⟨Z864,(R (R Z4881 u76 76) u109 109),Z864,Z864⟩,⟨Z1862,(R Z5685 u109 109),Z1862,Z1862⟩,⟨(R u121 Z2952 121),Z6572,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3882,Z7095,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u76 76),(R Z7156 u116 116),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4935,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5727 u102 102) u109 109),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z6660,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4391 u93 93) u109 109),Z7516,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5225 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨Z3351,Z6774,Z3351,Z3351⟩⟩,⟨⟨Z453,(R Z4618 u107 107),Z7673,Z453⟩,⟨Z1568,(R (R Z5523 u93 93) u107 107),Z1568,Z1568⟩,⟨(R u121 Z2542 121),Z6184,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z6868,Z3591,Z3591⟩⟩,⟨⟨Z705,(R (R Z4824 u76 76) u93 93),(R Z7838 u116 116),Z705⟩,⟨Z1779,Z5616,Z1779,Z1779⟩,⟨(R u62 Z2777 62),Z6426,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,Z6988,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4036 u76 76) u117 117),Z7224,(R u1 Z37 1)⟩,⟨Z1038,(R Z4987 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5756 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6712 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4422,Z7554,(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),(R Z5247 u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2258,(R Z6022 u116 116),Z2258,Z2258⟩,⟨Z3390,Z6807,Z3390,Z3390⟩⟩,⟨⟨Z515,(R Z4679 u117 117),(R Z7732 u116 116),Z515⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5543 u93 93) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6240,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3635,Z6890,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),(R Z4843 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,(R Z5643 u117 117),Z1821,Z1821⟩,⟨(R Z2850 u56 56),Z6476,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3824,Z7026,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,Z7320,(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R (R Z5008 u102 102) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6734,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4462,Z7585,(R u7 Z341 7)⟩,⟨(R u91 Z1375 91),(R Z5267 u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2318 u46 46),Z6070,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3447,Z6826,Z3447,Z3447⟩⟩,⟨⟨Z605,Z4732,(R (R Z7757 u28 28) u116 116),Z605⟩,⟨(R u65 Z1694 65),(R Z5572 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z6352,Z2652,Z2652⟩,⟨Z3672,Z6920,Z3672,Z3672⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4864 u76 76) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1837,Z5667,Z1837,Z1837⟩,⟨(R u57 Z2940 57),(R Z6546 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,Z7055,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z163,(R Z4240 u117 117),(R Z7491 u28 28),Z163⟩,⟨(R u7 Z1132 7),(R Z5031 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z5830 u109 109),Z2173,Z2173⟩,⟨Z3257,Z6753,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4540 u102 102) u117 117),(R Z7621 u116 116),(R u1 Z398 1)⟩,⟨Z1458,Z5305,Z1458,Z1458⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),Z6128,(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3525,(R (R Z6846 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z657,(R Z4774 u76 76),Z7808,Z657⟩,⟨Z1736,Z5596,Z1736,Z1736⟩,⟨(R u20 Z2676 20),Z6392,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3722,(R Z6957 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4892 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R Z1869 u116 116),Z5696,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2956 121),Z6592,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3886,Z7100,Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3975 u76 76),Z7124,(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4899 u76 76) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1876,(R Z5703 u117 117),Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z6614,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4371 u93 93),(R Z7499 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1143 7),Z5045,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R Z5853 u117 117),Z2185,Z2185⟩,⟨Z3317,Z6758,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4556 u107 107),(R Z7630 u116 116),(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5510 u93 93) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6144,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3534,Z6856,Z3534,Z3534⟩⟩,⟨⟨Z685,(R (R Z4780 u76 76) u117 117),(R Z7821 u116 116),Z685⟩,⟨Z1753,(R Z5602 u102 102),Z1753,Z1753⟩,⟨Z2722,Z6402,Z2722,Z2722⟩,⟨Z3739,Z6971,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4012 u76 76),Z7167,(R u65 Z26 65)⟩,⟨(R u20 Z977 20),(R Z4973 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R (R Z5739 u102 102) u117 117),Z1931,Z1931⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6674,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z270,(R Z4403 u93 93),Z7521,Z270⟩,⟨(R u20 Z1187 20),(R Z5233 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2245,(R Z5990 u28 28),Z2245,Z2245⟩,⟨Z3372,(R Z6796 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z484,(R (R Z4633 u109 109) u117 117),(R Z7693 u28 28),Z484⟩,⟨(R Z1579 u27 27),(R Z5530 u93 93),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2572,Z6200,Z2572,Z2572⟩,⟨Z3608,Z6875,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4829 u76 76) u107 107),(R Z7849 u116 116),(R u7 Z716 7)⟩,⟨Z1790,(R Z5623 u107 107),Z1790,Z1790⟩,⟨(R u62 Z2792 62),Z6440,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3783,Z7003,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4056,(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R Z1072 u117 117),(R Z4994 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5766 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3124,Z6718,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z327 71),Z4432,(R Z7564 u116 116),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5253,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2282,Z6036,Z2282,Z2282⟩,⟨Z3420,Z6812,Z3420,Z3420⟩⟩,⟨⟨(R u16 Z547 16),(R Z4695 u117 117),(R Z7744 u28 28),(R u16 Z547 16)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5550 u93 93),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,⟨Z3645,Z6895,Z3645,Z3645⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1826,Z5652,Z1826,Z1826⟩,⟨(R u120 Z2907 120),Z6492,(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3837,Z7039,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R Z7355 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,Z5016,Z1113,Z1113⟩,⟨Z2136,(R Z5806 u107 107),Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z6739,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4476,(R Z7591 u28 28),(R u71 Z363 71)⟩,⟨(R u91 Z1381 91),(R Z5280 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z6084,Z2401,Z2401⟩,⟨Z3498,Z6833,Z3498,Z3498⟩⟩,⟨⟨Z621,(R (R Z4742 u76 76) u107 107),(R Z7765 u28 28),Z621⟩,⟨(R u65 Z1703 65),(R Z5579 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),(R Z6362 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,Z6926,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4871 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,(R Z5675 u107 107),Z1848,Z1848⟩,⟨(R u57 Z2945 57),(R Z6555 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3875,Z7061,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3993 u76 76) u93 93),(R Z7134 u28 28),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),Z4925,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1893,(R (R Z5713 u102 102) u117 117),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6636,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4380 u93 93) u102 102),Z7507,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),Z5050,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z5864 u117 117),Z2194,Z2194⟩,⟨Z3321,(R Z6762 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),Z4584,Z7637,(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),(R Z5515 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6155,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6860,Z3563,Z3563⟩⟩,⟨⟨Z696,(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z7825 u116 116),Z696⟩,⟨(R Z1760 u102 102),(R Z5607 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2738,(R Z6411 u28 28),Z2738,Z2738⟩,⟨Z3756,Z6976,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4020 u76 76) u109 109),Z7204,(R u65 Z30 65)⟩,⟨(R u20 Z986 20),(R Z4978 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1945 u46 46),(R Z5745 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3071,Z6690,Z3071,Z3071⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4408 u93 93) u117 117),Z7539,(R Z296 u102 102)⟩,⟨(R Z1206 u56 56),(R Z5238 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u48 Z2249 48),Z6000,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3378,Z6800,Z3378,Z3378⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4643 u109 109),Z7707,(R (R Z490 u76 76) u90 90)⟩,⟨Z1588,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1588,Z1588⟩,⟨(R Z2581 u58 58),Z6216,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3614,(R Z6881 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4834 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1814 u103 103),(R (R Z5628 u109 109) u117 117),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2825,Z6448,Z2825,Z2825⟩,⟨Z3801,(R Z7014 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4076,Z7275,(R u65 Z63 65)⟩,⟨Z1076,Z5000,Z1076,Z1076⟩,⟨(R Z2053 u56 56),Z5781,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6723,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z334,(R Z4438 u109 109),(R Z7576 u116 116),Z334⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5258 u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6050,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3427,(R Z6816 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z553 16),Z4707,(R Z7750 u28 28),(R u16 Z553 16)⟩,⟨(R u1 Z1663 1),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6272,Z2623,Z2623⟩,⟨Z3656,(R Z6899 u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1830,(R Z5658 u102 102),Z1830,Z1830⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6512,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3854,(R Z7043 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4210 u102 102),Z7372,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1123,(R (R Z5021 u107 107) u109 109),Z1123,Z1123⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5812 u107 107) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3229,Z6744,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z370 71),Z4510,(R (R Z7595 u28 28) u116 116),(R u71 Z370 71)⟩,⟨(R u91 Z1389 91),(R Z5287 u109 109),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u48 Z2407 48),Z6100,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3509,(R Z6837 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4747 u76 76) u117 117),(R Z7774 u116 116),(R Z646 u93 93)⟩,⟨Z1723,(R Z5586 u93 93),Z1723,Z1723⟩,⟨(R Z2664 u116 116),Z6370,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,Z6931,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4877 u76 76) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1855,(R Z5681 u109 109),Z1855,Z1855⟩,⟨(R u121 Z2949 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3879,Z7090,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3998 u76 76),Z7147,(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z4931,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5723 u102 102) u107 107),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨(R u57 Z3019 57),Z6650,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4387 u93 93) u107 107),(R Z7512 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5222 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2204,Z5960,Z2204,Z2204⟩,⟨Z3333,Z6767,Z3333,Z3333⟩⟩,⟨⟨Z436,(R (R Z4607 u107 107) u117 117),(R Z7649 u28 28),Z436⟩,⟨Z1555,(R Z5520 u93 93),Z1555,Z1555⟩,⟨Z2530,Z6168,Z2530,Z2530⟩,⟨Z3569,Z6865,Z3569,Z3569⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4820 u76 76) u93 93),Z7831,(R Z702 u80 80)⟩,⟨(R Z1764 u102 102),Z5612,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2744,Z6420,Z2744,Z2744⟩,⟨Z3762,Z6981,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4033 u76 76) u117 117),(R Z7213 u116 116),(R u65 Z34 65)⟩,⟨Z1023,(R Z4983 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R Z5752 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6704 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4418 u93 93),Z7547,(R u7 Z315 7)⟩,⟨Z1222,(R Z5243 u117 117),Z1222,Z1222⟩,⟨(R u48 Z2254 48),Z6014,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3385,(R Z6804 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z497,(R Z4648 u109 109),(R Z7725 u116 116),Z497⟩,⟨(R Z1603 u93 93),(R (R Z5540 u93 93) u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2586 u58 58),(R Z6228 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3620,Z6887,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z4839 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z5639 u117 117),Z1818,Z1818⟩,⟨Z2840,Z6464,Z2840,Z2840⟩,⟨Z3808,Z7023,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4088 u107 107),(R Z7288 u116 116),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z5004 u102 102) u109 109),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z5788,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6729 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4450,Z7582,(R u7 Z338 7)⟩,⟨(R u91 Z1369 91),(R Z5263 u102 102),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2310,(R Z6062 u28 28),Z2310,Z2310⟩,⟨Z3443,Z6820,Z3443,Z3443⟩⟩,⟨⟨Z561,(R Z4719 u117 117),(R Z7754 u28 28),Z561⟩,⟨(R u1 Z1678 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2634,(R Z6288 u116 116),Z2634,Z2634⟩,⟨Z3665,Z6911,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4860 u76 76) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5663 u107 107),Z1834,Z1834⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6528 u116 116),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3861,Z7050,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4224 u109 109),(R Z7393 u116 116),(R u20 Z157 20)⟩,⟨Z1127,(R Z5027 u107 107),Z1127,Z1127⟩,⟨Z2166,(R Z5826 u109 109),Z2166,Z2166⟩,⟨(R Z3233 u64 64),Z6750,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4531 u102 102),Z7613,(R u1 Z392 1)⟩,⟨(R u91 Z1393 91),(R Z5299 u117 117),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2427,Z6116,Z2427,Z2427⟩,⟨Z3521,(R Z6843 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z4771 u76 76),(R Z7801 u116 116),Z652⟩,⟨Z1732,Z5592,Z1732,Z1732⟩,⟨(R u20 Z2670 20),Z6380,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3716,Z6953,Z3716,Z3716⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z4882 u76 76) u109 109),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R Z1865 u116 116),(R Z5686 u109 109),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2953 121),Z6576,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,Z7096,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u76 76),Z7158,(R u65 Z21 65)⟩,⟨(R u20 Z971 20),(R Z4966 u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1925,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1925,Z1925⟩,⟨(R u57 Z3030 57),Z6664,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z247,(R (R Z4392 u93 93) u109 109),Z7517,Z247⟩,⟨(R u71 Z1172 71),(R (R Z5226 u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z5976,Z2212,Z2212⟩,⟨Z3352,(R Z6777 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u26 Z456 26),(R Z4619 u107 107),Z7675,(R u26 Z456 26)⟩,⟨Z1569,(R (R Z5524 u93 93) u109 109),Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z6188,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z6869,Z3593,Z3593⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4825 u76 76) u93 93),(R Z7840 u116 116),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1782,(R (R Z5617 u107 107) u109 109),Z1782,Z1782⟩,⟨(R u62 Z2780 62),Z6428,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z6990 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4042 u76 76),(R Z7225 u116 116),(R u1 Z38 1)⟩,⟨Z1044,Z4989,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6713,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4424,Z7558,(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z5248,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2259 48),(R Z6024 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3412,(R Z6808 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z518 u27 27),Z4688,(R Z7734 u28 28),(R Z518 u27 27)⟩,⟨Z1637,(R Z5545 u93 93),Z1637,Z1637⟩,⟨(R Z2608 u116 116),Z6244,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3637,(R Z6891 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R Z754 u80 80),(R Z4844 u76 76),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨(R u120 Z2856 120),Z6480,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3825,(R Z7029 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R Z7322 u28 28),(R u65 Z71 65)⟩,⟨Z1103,(R Z5010 u102 102),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R (R Z5794 u107 107) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),Z6735,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4463,(R Z7586 u116 116),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u91 Z1376 91),Z5271,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2319 u46 46),Z6076,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3456,(R Z6827 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z606,(R Z4734 u76 76),(R Z7759 u28 28),Z606⟩,⟨(R u65 Z1695 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6354,Z2655,Z2655⟩,⟨Z3675,(R Z6922 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z830 1),(R Z4866 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,(R Z5668 u117 117),Z1838,Z1838⟩,⟨(R u57 Z2941 57),(R Z6548 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,Z7056,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z180,Z4248,Z7495,Z180⟩,⟨(R u7 Z1135 7),(R (R Z5032 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,(R Z5831 u109 109),Z2175,Z2175⟩,⟨(R Z3258 u128 128),(R Z6754 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4548 u102 102),Z7622,(R u1 Z402 1)⟩,⟨Z1459,(R Z5308 u117 117),Z1459,Z1459⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),(R Z6130 u28 28),(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3527,(R Z6847 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u16 Z663 16),(R (R Z4775 u76 76) u107 107),Z7809,(R u16 Z663 16)⟩,⟨Z1740,Z5597,Z1740,Z1740⟩,⟨Z2680,(R Z6394 u116 116),Z2680,Z2680⟩,⟨Z3733,Z6960,Z3733,Z3733⟩⟩,⟨⟨(R u26 Z882 26),(R Z4893 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1870 u116 116),Z5697,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2957 121),(R Z6596 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3898,Z7102,Z3898,Z3898⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u76 76),(R Z7126 u116 116),(R u1 Z7 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4900 u76 76) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1879,(R Z5704 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z6620,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4372 u93 93),Z7501,(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z5046,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R Z5858 u117 117),Z2186,Z2186⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4560 u109 109),Z7631,(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R Z5511 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6148,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3546,Z6857,Z3546,Z3546⟩⟩,⟨⟨Z686,(R Z4782 u76 76),Z7822,Z686⟩,⟨Z1754,(R Z5603 u102 102),Z1754,Z1754⟩,⟨Z2729,Z6404,Z2729,Z2729⟩,⟨Z3741,(R Z6972 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4014 u76 76) u107 107),(R Z7168 u116 116),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),(R Z4974 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1934,(R Z5741 u102 102),Z1934,Z1934⟩,⟨(R u121 Z3055 121),Z6680,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z287,(R Z4404 u93 93),(R (R Z7529 u28 28) u116 116),Z287⟩,⟨(R u20 Z1193 20),Z5235,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2246,(R Z5992 u28 28),Z2246,Z2246⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4634 u109 109) u117 117),(R (R Z7695 u28 28) u116 116),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1584 91),(R Z5531 u93 93),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2573,Z6204,Z2573,Z2573⟩,⟨Z3610,(R Z6876 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4830 u76 76) u109 109),(R Z7852 u116 116),(R u7 Z719 7)⟩,⟨Z1791,(R Z5624 u107 107),Z1791,Z1791⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6442 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3786,Z7009,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4068 u93 93),(R (R Z7255 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4996,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2030,(R Z5767 u109 109),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6719,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4434 u107 107),(R Z7566 u116 116),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5254 u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6040,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3422,Z6813,Z3422,Z3422⟩⟩,⟨⟨Z548,Z4702,(R Z7745 u28 28),Z548⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5551 u93 93) u107 107) u109 109),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2618,Z6260,Z2618,Z2618⟩,⟨Z3647,Z6896,Z3647,Z3647⟩⟩,⟨⟨(R u16 Z775 16),(R (R (R Z4851 u76 76) u102 102) u109 109),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1827,(R Z5653 u102 102),Z1827,Z1827⟩,⟨(R u120 Z2908 120),(R Z6496 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3839,Z7040,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4199 u93 93),(R Z7358 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5017 u117 117),Z1114,Z1114⟩,⟨Z2151,(R (R Z5807 u107 107) u117 117),Z2151,Z2151⟩,⟨(R (R u126 Z3210 126) u128 128),Z6741,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),(R Z7592 u28 28),(R u71 Z364 71)⟩,⟨(R u91 Z1384 91),(R Z5283 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2402 48),Z6092,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3501,Z6834,Z3501,Z3501⟩⟩,⟨⟨Z623,(R (R Z4743 u76 76) u109 109),(R Z7767 u28 28),Z623⟩,⟨(R u65 Z1704 65),(R Z5580 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z6364 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z6927,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,(R (R Z5676 u107 107) u117 117),Z1849,Z1849⟩,⟨(R u57 Z2946 57),(R Z6556 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3876,Z7062,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3994 u76 76) u93 93),(R (R Z7135 u28 28) u116 116),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4926 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1894,(R Z5715 u102 102),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6638,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4383 u93 93),Z7508,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5052 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,Z5868,Z2196,Z2196⟩,⟨Z3322,Z6763,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),Z4587,Z7639,(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R Z5516 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,(R Z6861 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4816 u76 76) u93 93),Z7827,(R Z699 u80 80)⟩,⟨(R Z1761 u102 102),(R Z5608 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2740,(R Z6412 u28 28),Z2740,Z2740⟩,⟨Z3758,Z6978,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4026 u76 76),Z7207,(R u65 Z31 65)⟩,⟨(R u20 Z989 20),Z4979,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1948 u46 46),(R Z5746 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3079,(R Z6694 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R Z297 u102 102),(R Z4414 u93 93),Z7541,(R Z297 u102 102)⟩,⟨Z1210,(R Z5239 u109 109),Z1210,Z1210⟩,⟨Z2250,Z6004,Z2250,Z2250⟩,⟨Z3380,Z6801,Z3380,Z3380⟩⟩,⟨⟨(R Z491 u90 90),(R Z4644 u109 109),(R Z7710 u116 116),(R Z491 u90 90)⟩,⟨Z1589,(R (R Z5536 u93 93) u102 102),Z1589,Z1589⟩,⟨(R Z2582 u58 58),Z6220,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3615,(R Z6883 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R Z4836 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1815 u107 107),(R Z5630 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2836,Z6452,Z2836,Z2836⟩,⟨Z3803,Z7016,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4080 u102 102),Z7278,(R u65 Z64 65)⟩,⟨Z1077,Z5001,Z1077,Z1077⟩,⟨(R u120 Z2075 120),Z5782,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6724,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4439 u109 109),(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5259 u102 102) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6052,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3428,Z6817,Z3428,Z3428⟩⟩,⟨⟨Z555,Z4708,(R Z7751 u28 28),Z555⟩,⟨(R u1 Z1666 1),(R (R Z5557 u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,Z6276,Z2625,Z2625⟩,⟨Z3658,Z6900,Z3658,Z3658⟩⟩,⟨⟨(R u16 Z779 16),(R (R Z4857 u76 76) u102 102),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1831,(R (R Z5659 u102 102) u117 117),Z1831,Z1831⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6518,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3858,Z7044,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4211 u102 102),(R Z7375 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1124,(R Z5023 u107 107),Z1124,Z1124⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5816 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3230,Z6745,Z3230,Z3230⟩⟩,⟨⟨(R Z386 u80 80),(R Z4515 u102 102),(R Z7596 u28 28),(R Z386 u80 80)⟩,⟨(R u91 Z1390 91),(R (R Z5288 u109 109) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2412,Z6104,Z2412,Z2412⟩,⟨Z3512,Z6838,Z3512,Z3512⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4749 u76 76),(R Z7780 u116 116),(R (R Z649 u93 93) u109 109)⟩,⟨Z1724,(R Z5587 u102 102),Z1724,Z1724⟩,⟨Z2665,Z6372,Z2665,Z2665⟩,⟨Z3712,Z6947,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4878 u76 76) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5682 u109 109),Z1857,Z1857⟩,⟨(R u121 Z2950 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3880,Z7091,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3999 u76 76),Z7153,(R u1 Z18 1)⟩,⟨(R u91 Z958 91),Z4932,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117),(R (R Z5724 u102 102) u107 107),(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u102 102) u103 103) u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z6652,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4388 u93 93) u107 107),Z7513,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5223 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2206,Z5964,Z2206,Z2206⟩,⟨Z3337,Z6771,Z3337,Z3337⟩⟩,⟨⟨Z440,(R Z4614 u107 107),(R (R Z7650 u28 28) u116 116),Z440⟩,⟨Z1556,(R (R Z5521 u93 93) u102 102),Z1556,Z1556⟩,⟨(R u121 Z2535 121),Z6172,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z6866,Z3570,Z3570⟩⟩,⟨⟨Z703,(R (R Z4821 u76 76) u93 93),Z7834,Z703⟩,⟨Z1765,(R Z5613 u117 117),Z1765,Z1765⟩,⟨Z2745,Z6422,Z2745,Z2745⟩,⟨Z3763,Z6985,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4034 u76 76) u117 117),Z7216,Z35⟩,⟨Z1030,Z4985,Z1030,Z1030⟩,⟨(R u7 Z1986 7),(R (R Z5753 u107 107) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6708,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4419 u93 93),(R Z7550 u116 116),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),Z5245,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u48 Z2255 48),Z6016,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3386,Z6805,Z3386,Z3386⟩⟩,⟨⟨Z500,Z4674,(R Z7728 u116 116),Z500⟩,⟨Z1606,(R (R Z5541 u93 93) u102 102),Z1606,Z1606⟩,⟨Z2596,Z6232,Z2596,Z2596⟩,⟨Z3632,Z6888,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4840 u76 76) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨(R Z2848 u56 56),Z6468,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3821,Z7024,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4092 u109 109),(R Z7290 u116 116),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z5006 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R (R Z5790 u107 107) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6731,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4452,Z7583,(R u16 (R u7 Z339 7) 16)⟩,⟨(R u91 Z1372 91),(R (R Z5264 u102 102) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2313,(R Z6064 u28 28),Z2313,Z2313⟩,⟨Z3445,Z6822,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z564 16),Z4730,(R Z7755 u28 28),(R u16 Z564 16)⟩,⟨(R u65 Z1689 65),(R (R Z5564 u93 93) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6292,Z2635,Z2635⟩,⟨Z3666,Z6912,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z825 1),(R Z4862 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,(R Z5664 u109 109),Z1835,Z1835⟩,⟨(R u57 Z2938 57),Z6532,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3862,(R Z7051 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4231,(R Z7395 u116 116),(R u20 Z158 20)⟩,⟨Z1128,(R Z5028 u107 107),Z1128,Z1128⟩,⟨Z2167,(R Z5827 u109 109),Z2167,Z2167⟩,⟨(R Z3234 u64 64),Z6751,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4535 u102 102),Z7615,(R u1 Z395 1)⟩,⟨(R u91 Z1427 91),Z5301,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112),Z6120,(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112),(R (R (R (R Z2448 u103 103) u107 107) u109 109) u112 112)⟩,⟨Z3522,(R Z6844 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u16 Z653 16),(R Z4772 u76 76),Z7803,(R u16 Z653 16)⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨Z2674,Z6384,Z2674,Z2674⟩,⟨Z3718,Z6955,Z3718,Z3718⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4889 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1867 u116 116),Z5693,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2954 121),Z6580,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3884,(R Z7097 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4006 u76 76) u102 102),Z7163,(R u65 Z22 65)⟩,⟨(R u20 Z973 20),(R (R Z4968 u93 93) u102 102),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1927,(R (R Z5730 u102 102) u109 109),Z1927,Z1927⟩,⟨(R u57 Z3032 57),(R Z6666 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z267,(R Z4399 u93 93),Z7518,Z267⟩,⟨(R u71 Z1174 71),(R (R Z5227 u93 93) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,Z5980,Z2213,Z2213⟩,⟨Z3353,Z6793,Z3353,Z3353⟩⟩,⟨⟨(R u26 Z459 26),(R Z4627 u109 109),(R Z7676 u116 116),(R u26 Z459 26)⟩,⟨(R Z1574 u27 27),(R Z5526 u93 93),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2548 121),Z6192,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z6871,Z3594,Z3594⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4826 u76 76),(R Z7842 u116 116),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1787,(R Z5619 u107 107),Z1787,Z1787⟩,⟨(R u62 Z2781 62),Z6432,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R Z6997 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4043 u76 76),Z7243,(R u1 Z39 1)⟩,⟨Z1046,Z4990,Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z5759 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3120 u128 128),Z6714,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4427 u102 102),(R Z7559 u116 116),(R u71 Z321 71)⟩,⟨Z1235,(R Z5249 u107 107),Z1235,Z1235⟩,⟨(R u48 Z2260 48),Z6028,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3413,Z6809,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u27 27),Z4690,(R Z7737 u28 28),(R Z519 u27 27)⟩,⟨Z1643,(R Z5546 u93 93),Z1643,Z1643⟩,⟨(R Z2610 u116 116),Z6248,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3641,Z6892,Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u16 Z765 16) 48),(R (R Z4845 u76 76) u117 117),(R u48 (R u16 Z765 16) 48),(R u48 (R u16 Z765 16) 48)⟩,⟨Z1823,Z5646,Z1823,Z1823⟩,⟨(R u120 Z2858 120),Z6484,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3830,(R Z7032 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z87,(R Z4108 u117 117),Z7332,Z87⟩,⟨Z1105,(R Z5011 u102 102),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R (R Z5795 u107 107) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z6736,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4464,(R Z7588 u28 28),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 Z1377 91),(R Z5273 u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2320 u46 46),Z6078,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3469,(R Z6829 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z609,(R Z4739 u76 76),(R (R Z7761 u28 28) u116 116),Z609⟩,⟨(R u65 Z1698 65),(R Z5575 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z6356,Z2657,Z2657⟩,⟨Z3677,Z6923,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),(R Z4867 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1839,Z5670,Z1839,Z1839⟩,⟨(R u57 Z2942 57),(R Z6550 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3868,(R Z7058 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4250,Z7496,(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5034 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R (R Z5833 u109 109) u117 117),Z2177,Z2177⟩,⟨(R Z3259 u128 128),Z6755,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4550 u102 102),(R Z7625 u116 116),(R u1 Z404 1)⟩,⟨Z1461,(R Z5309 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2453 u103 103) u107 107) u109 109),(R Z6132 u28 28),(R (R (R Z2453 u103 103) u107 107) u109 109),(R (R (R Z2453 u103 103) u107 107) u109 109)⟩,⟨Z3528,Z6848,Z3528,Z3528⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4776 u76 76) u109 109),(R Z7810 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1741,(R Z5598 u102 102),Z1741,Z1741⟩,⟨(R u20 Z2681 20),(R Z6396 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3735,(R Z6961 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4894 u76 76) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1871,(R Z5698 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3939 u107 107),(R Z7105 u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36751 ok36751)
